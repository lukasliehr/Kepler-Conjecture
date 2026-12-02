/* ia.h -- rigorous interval arithmetic with outward rounding (IEEE double).
 *
 * Every primitive operation is evaluated in round-to-nearest and then widened by one
 * unit in the last place in each direction (nextafter).  Since IEEE 754 guarantees that
 * +, -, *, / and sqrt are correctly rounded, the exact result lies in the widened
 * interval.  No libm transcendental function is trusted: atan is computed from the
 * alternating Taylor series with an explicit remainder bound (ia_atan_pt).
 * Compile with -ffp-contract=off (no fused multiply-add) and without -ffast-math.
 */
#ifndef IA_H
#define IA_H
#include <math.h>
#include <float.h>

typedef struct { double lo, hi; } I;

static inline double dn(double x) { return nextafter(x, -INFINITY); }
static inline double up(double x) { return nextafter(x, INFINITY); }

static inline I ia(double lo, double hi) { I r = {lo, hi}; return r; }
static inline I ipt(double x) { I r = {x, x}; return r; }
static inline int ia_isnan(I a) { return isnan(a.lo) || isnan(a.hi); }

static inline I ia_add(I a, I b) { return ia(dn(a.lo + b.lo), up(a.hi + b.hi)); }
static inline I ia_sub(I a, I b) { return ia(dn(a.lo - b.hi), up(a.hi - b.lo)); }
static inline I ia_neg(I a) { return ia(-a.hi, -a.lo); }

static inline double min4(double a, double b, double c, double d) {
  double m = a; if (b < m) m = b; if (c < m) m = c; if (d < m) m = d; return m; }
static inline double max4(double a, double b, double c, double d) {
  double m = a; if (b > m) m = b; if (c > m) m = c; if (d > m) m = d; return m; }

static inline I ia_mul(I a, I b) {
  /* exact zero handling avoids 0*inf = nan when an operand is exactly zero */
  if ((a.lo == 0 && a.hi == 0) || (b.lo == 0 && b.hi == 0)) return ia(0, 0);
  double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
  if (isnan(p1) || isnan(p2) || isnan(p3) || isnan(p4)) {
    if (isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi)) return ia(NAN, NAN);
    return ia(-INFINITY, INFINITY);
  }
  return ia(dn(min4(p1, p2, p3, p4)), up(max4(p1, p2, p3, p4)));
}
static inline I ia_sqr(I a) {
  if (a.lo >= 0) return ia(dn(a.lo * a.lo), up(a.hi * a.hi));
  if (a.hi <= 0) return ia(dn(a.hi * a.hi), up(a.lo * a.lo));
  double m = (-a.lo > a.hi) ? -a.lo : a.hi;
  return ia(0, up(m * m));
}
static inline I ia_recip(I a) {
  if (a.lo > 0 || a.hi < 0) {
    double r1 = 1.0 / a.hi, r2 = 1.0 / a.lo;   /* 1/x decreasing on each side */
    return ia(dn(r1), up(r2));
  }
  return ia(-INFINITY, INFINITY);
}
static inline I ia_div(I a, I b) {
  if (b.lo > 0 || b.hi < 0) {
    if (a.lo == 0 && a.hi == 0) return ia(0, 0);
    double p1 = a.lo / b.lo, p2 = a.lo / b.hi, p3 = a.hi / b.lo, p4 = a.hi / b.hi;
    if (isnan(p1) || isnan(p2) || isnan(p3) || isnan(p4)) {
      if (isnan(a.lo) || isnan(a.hi) || isnan(b.lo) || isnan(b.hi)) return ia(NAN, NAN);
      return ia(-INFINITY, INFINITY);
    }
    return ia(dn(min4(p1, p2, p3, p4)), up(max4(p1, p2, p3, p4)));
  }
  return ia(-INFINITY, INFINITY);
}
/* sqrt on [lo,hi]; requires lo >= 0 (else returns nan-marked interval) */
static inline I ia_sqrt(I a) {
  if (a.lo < 0) return ia(NAN, NAN);
  double l = sqrt(a.lo), h = sqrt(a.hi);
  l = dn(l); if (l < 0) l = 0;
  return ia(l, up(h));
}
static inline I ia_scale(I a, double c) { return ia_mul(a, ipt(c)); }
static inline I ia_hull(I a, I b) { return ia(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi); }
static inline double ia_mag(I a) { double x = fabs(a.lo), y = fabs(a.hi); return x > y ? x : y; }
static inline double ia_mid(I a) { return 0.5 * a.lo + 0.5 * a.hi; }
/* x^k for x >= 0 interval s (monotone) */
static inline I ia_pow_nonneg(I s, int k) { I r = ipt(1.0); for (int t = 0; t < k; t++) r = ia_mul(r, s); return r; }
static inline I ia_pown(I a, int n) {
  if (n == 0) return ipt(1.0);
  if (n == 1) return a;
  if (n % 2 == 0) return ia_pow_nonneg(ia_sqr(a), n / 2);
  /* odd n: x^n is increasing; enclose each endpoint separately */
  I l = ipt(1.0), h = ipt(1.0);
  for (int t = 0; t < n; t++) { l = ia_mul(l, ipt(a.lo)); h = ia_mul(h, ipt(a.hi)); }
  return ia(l.lo, h.hi);
}

/* pi enclosure: the two doubles adjacent to pi */
static const double PI_LO = 0x1.921fb54442d18p+1, PI_HI = 0x1.921fb54442d19p+1;
static inline I ia_pi(void) { return ia(PI_LO, PI_HI); }

/* rigorous atan of a point x (returns enclosure) */
static I ia_atan_small(I t) {
  /* |t| <= 0.21: alternating series sum_{n>=0} (-1)^n t^(2n+1)/(2n+1), 16 terms,
     remainder bounded by |t|^35/35 */
  I t2 = ia_sqr(t), term = t, s = t;
  for (int n = 1; n <= 16; n++) {
    term = ia_mul(term, t2);
    I q = ia_div(term, ipt((double)(2 * n + 1)));
    s = (n & 1) ? ia_sub(s, q) : ia_add(s, q);
  }
  double m = ia_mag(t), r = 1.0;
  for (int k = 0; k < 35; k++) r = up(r * m);
  r = up(r / 35.0);
  return ia(dn(s.lo - r), up(s.hi + r));
}
static I ia_atan_pt(double x) {
  if (x == 0) return ipt(0);
  if (x < 0) return ia_neg(ia_atan_pt(-x));
  if (isinf(x)) return ia(dn(PI_LO / 2), up(PI_HI / 2));
  I t = ipt(x); int flip = 0;
  if (x > 1) { t = ia_recip(t); flip = 1; }
  /* two half-angle reductions: atan(t) = 2 atan(t/(1+sqrt(1+t^2))) */
  I one = ipt(1.0);
  for (int k = 0; k < 2; k++) {
    I d = ia_add(one, ia_sqrt(ia_add(one, ia_sqr(t))));
    t = ia_div(t, d);
  }
  I a = ia_scale(ia_atan_small(t), 4.0);
  if (flip) a = ia_sub(ia_scale(ia_pi(), 0.5), a);
  return a;
}
static inline I ia_atan(I a) {
  I l = ia_atan_pt(a.lo), h = ia_atan_pt(a.hi);
  return ia(l.lo, h.hi);
}

/* sin and cos of a point: Taylor series with Lagrange remainder (valid for |x| <= 4) */
static I ia_sin_pt(double x) {
  I X = ipt(x), X2 = ia_sqr(X), term = X, s = X;
  for (int n = 1; n <= 14; n++) {
    term = ia_div(ia_mul(term, X2), ipt((double)((2 * n) * (2 * n + 1))));
    s = (n & 1) ? ia_sub(s, term) : ia_add(s, term);
  }
  /* remainder |x|^31/31! */
  double m = fabs(x), r = 1.0;
  for (int k = 1; k <= 31; k++) r = up(up(r * m) / (double)k);
  return ia(dn(s.lo - r), up(s.hi + r));
}
static I ia_cos_pt(double x) {
  I X = ipt(x), X2 = ia_sqr(X), term = ipt(1.0), s = ipt(1.0);
  for (int n = 1; n <= 14; n++) {
    term = ia_div(ia_mul(term, X2), ipt((double)((2 * n - 1) * (2 * n))));
    s = (n & 1) ? ia_sub(s, term) : ia_add(s, term);
  }
  double m = fabs(x), r = 1.0;
  for (int k = 1; k <= 30; k++) r = up(up(r * m) / (double)k);
  return ia(dn(s.lo - r), up(s.hi + r));
}
static inline I ia_clip11(I a) { if (a.lo < -1) a.lo = -1; if (a.hi > 1) a.hi = 1; return a; }
static I ia_sin(I a) {
  if (ia_isnan(a)) return a;
  if (a.lo >= -1.5707963267948966 && a.hi <= 1.5707963267948966) {
    I l = ia_sin_pt(a.lo), h = ia_sin_pt(a.hi); return ia_clip11(ia(l.lo, h.hi)); }
  return ia(-1, 1);
}
static I ia_cos(I a) {
  if (ia_isnan(a)) return a;
  if (a.lo >= 0 && a.hi <= 3.1415926535897931) { I l = ia_cos_pt(a.hi), h = ia_cos_pt(a.lo); return ia_clip11(ia(l.lo, h.hi)); }
  if (a.lo >= -3.1415926535897931 && a.hi <= 0) { I l = ia_cos_pt(a.lo), h = ia_cos_pt(a.hi); return ia_clip11(ia(l.lo, h.hi)); }
  return ia(-1, 1);
}
#endif
