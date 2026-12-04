#!/usr/bin/env python3
"""Generates Lean/Kepler/Analytic/Tame/NodeLP.lean (the generated part: face bounds, node types, case split)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze as A
from fractions import Fraction as Fr
import math

N = A.N
Q, PI = N.Q, N.PI
SC = 10 ** 6


def rdown(x):
    """round a rational down to 6 decimals (exact if it already has at most 6)"""
    return Fr(math.floor(x * SC), SC)


def cround(c):
    c = N.q(c)
    return Q(rdown(c.a), rdown(c.b))


def dec(x):
    """decimal literal of a rational with denominator dividing 10^6"""
    assert (x * SC).denominator == 1, x
    n = int(x * SC)
    s = '-' if n < 0 else ''
    n = abs(n)
    ip, fp = divmod(n, SC)
    if fp == 0:
        return s + str(ip)
    return s + str(ip) + '.' + ('%06d' % fp).rstrip('0')


def lean_q(c):
    """Lean expression of a + b pi"""
    c = N.q(c)
    if c.b == 0:
        return dec(c.a)
    if c.a == 0:
        return dec(c.b) + ' * π'
    if c.b > 0:
        return '%s + %s * π' % (dec(c.a), dec(c.b))
    return '%s - %s * π' % (dec(c.a), dec(-c.b))


def lam_tag(lam):
    if lam == 0: return 'zero'
    return ('n' if lam < 0 else 'p') + dec(abs(lam))[2:]


def lam_lean(lam):
    return '(' + dec(lam) + ')' if lam < 0 else dec(lam)


def c(kind, lam):
    return cround(A.cval(kind, lam))


def value(p, q, r, mL, lam, st):
    if st == 2:
        return c('L', lam) * mL + c('S', lam) * (p - mL) + c('O', lam) * (q + r) + 2 * PI * lam
    return c('L', lam) * mL + c('S', lam) * (p - mL) + c('Q', lam) * q + c('B', lam) * r + 2 * PI * lam


def proves(v, b, strict):
    d = v - b
    s = A.sign6(d)
    if strict:
        return s == 1
    return s == 1 or (d.b == 0 and d.a >= 0)


BSTR = {(0, 3): '0.618', (0, 4): '0.97', (1, 2): '0.656', (1, 3): '0.618', (2, 1): '0.797', (2, 2): '0.412',
        (2, 3): '1.2851', (3, 1): '0.311', (3, 2): '0.817', (4, 0): '0.347', (4, 1): '0.366', (5, 0): '0.04',
        (5, 1): '1.136', (6, 0): '0.686', (7, 0): '1.450'}


def bstr(p, q):
    return BSTR.get((p, q), '1.541')


def bound(st, p, q):
    if st == 1: return N.B.get((p, q), N.TGT)
    if st == 2: return Q(Fr('0.63'))
    return N.TGT


def plan(st, p, q, r):
    """('uniform', lam) or ('split', [lam_m for m in 0..p])"""
    b = bound(st, p, q)
    strict = st == 3
    best = None
    for lam in A.SLOPES:
        if c('L', lam).b != 0 or c('S', lam).b != 0:
            continue
        vals = [value(p, q, r, m, lam, st) for m in range(p + 1)]
        if all(proves(v, b, strict) for v in vals):
            marg = min(float(v - b) for v in vals)
            if best is None or marg > best[0]:
                best = (marg, lam)
    if best is not None:
        return ('uniform', best[1])
    lams = []
    for m in range(p + 1):
        ok = [(float(value(p, q, r, m, lam, st) - b), lam) for lam in A.SLOPES
              if proves(value(p, q, r, m, lam, st), b, strict)]
        assert ok, (st, p, q, r, m)
        lams.append(max(ok)[1])
    return ('split', lams)


USED = set()      # (kind, lam)


def face_lemmas():
    out = []
    lams = sorted({lam for _, lam in USED})
    for lam in lams:
        tag, ll = lam_tag(lam), lam_lean(lam)
        out.append('/-! Multiplier `%s`. -/' % dec(lam))
        out.append('')
        if ('L', lam) in USED or ('S', lam) in USED:
            out.append('theorem triL_%s (t z : ℝ) (h : TriC t z) (_hL : 0.04 ≤ t) : (%s : ℝ) ≤ t - %s * z := by' % (tag, lean_q(c('L', lam)), ll))
            out.append('  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h')
            out.append('  linarith')
            out.append('')
            out.append('theorem triS_%s (t z : ℝ) (h : TriC t z) (hS : ¬ 0.04 ≤ t) : (%s : ℝ) ≤ t - %s * z := by' % (tag, lean_q(c('S', lam)), ll))
            out.append('  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h')
            out.append('  have h8 := h7.resolve_left hS')
            out.append('  linarith')
            out.append('')
        if ('Q', lam) in USED:
            out.append('theorem quad_%s (t z : ℝ) (h : QuadC t z) : (%s : ℝ) ≤ t - %s * z := by' % (tag, lean_q(c('Q', lam)), ll))
            out.append('  obtain ⟨h1, h2, h3, h4, h5⟩ := h')
            out.append('  linarith')
            out.append('')
            out.append('theorem big_%s (t z : ℝ) (h : BigC t z) : (%s : ℝ) ≤ t - %s * z := by' % (tag, lean_q(c('B', lam)), ll))
            out.append('  obtain ⟨h1, h2, h3⟩ := h')
            out.append('  linarith')
            out.append('')
        if ('O', lam) in USED:
            n1 = 'h1' if lam < 0 else '_h1'
            n2 = 'h2' if lam > 0 else '_h2'
            out.append('theorem oth_%s (z : ℝ) (%s : 1.15 ≤ z) (%s : z ≤ π) : (%s : ℝ) ≤ -(%s * z) := by' % (tag, n1, n2, lean_q(c('O', lam)), ll))
            out.append('  linarith')
            out.append('')
    return out


def apply_line(lam, st):
    tag, ll = lam_tag(lam), lam_lean(lam)
    if st == 2:
        USED.update({('L', lam), ('S', lam), ('O', lam)})
        return 'have h := D %s _ _ _ (triL_%s) (triS_%s) (oth_%s)' % (ll, tag, tag, tag)
    USED.update({('L', lam), ('S', lam), ('Q', lam), ('B', lam)})
    return 'have h := D %s _ _ _ _ (triL_%s) (triS_%s) (quad_%s) (big_%s)' % (ll, tag, tag, tag, tag)


def type_name(st, p, q, r):
    return 'type_%d%d%d' % (p, q, r)


def type_lemma(st, p, q, r):
    b = bound(st, p, q)
    pl = plan(st, p, q, r)
    nm = type_name(st, p, q, r)
    out = []
    if st == 1:
        assert Q(Fr(bstr(p, q))) == b
        desc = 'Type `(%d,%d,0)`: `∑ t ≥ %s`' % (p, q, bstr(p, q))
        concl = 'bTab %d %d ≤ T' % (p, q)
        dual = 'NodeDual mL mS %d %d T' % (q, r)
    elif st == 2:
        desc = 'Type `(5,0,1)`: the five triangles have `∑ t ≥ 0.63`'
        concl = '(0.63 : ℝ) ≤ T'
        dual = 'NodeDualTri mL mS %d T' % (q + r)
    else:
        desc = 'Type `(%d,%d,%d)`: `∑ t > 1.541`' % (p, q, r)
        concl = '(1.541 : ℝ) < T'
        dual = 'NodeDual mL mS %d %d T' % (q, r)
    if pl[0] == 'uniform':
        desc += ', multiplier `%s`' % dec(pl[1])
    else:
        if len(set(pl[1])) == 1:
            desc += ', multiplier `%s` (`cS` contains `π`, so each `mL` separately)' % dec(pl[1][0])
        else:
            desc += ', multipliers ' + ', '.join('`%s`' % dec(l) for l in pl[1]) + ' for `mL = 0, ..., %d`' % p
    out.append('/-- %s. -/' % desc)
    out.append('theorem %s {mL mS : ℕ} {T : ℝ} (hm : mL + mS = %d) (D : %s) : %s := by' % (nm, p, dual, concl))
    if st == 1:
        out.append('  rw [show bTab %d %d = (%s : ℝ) from rfl]' % (p, q, bstr(p, q)))
    if pl[0] == 'uniform':
        out.append('  ' + apply_line(pl[1], st))
        out.append('  push_cast at h')
        out.append('  have hm\' : (mL : ℝ) + mS = %d := by exact_mod_cast hm' % p)
        out.append('  have h0 : (0 : ℝ) ≤ mL := Nat.cast_nonneg mL')
        out.append('  have h1 : (0 : ℝ) ≤ mS := Nat.cast_nonneg mS')
        out.append('  linarith [Real.pi_gt_d6, Real.pi_lt_d6]')
    else:
        out.append('  have hL : mL ≤ %d := by omega' % p)
        out.append('  interval_cases mL')
        for m, lam in enumerate(pl[1]):
            out.append('  · obtain rfl : mS = %d := by omega' % (p - m))
            out.append('    ' + apply_line(lam, st))
            out.append('    push_cast at h')
            out.append('    linarith [Real.pi_gt_d6, Real.pi_lt_d6]')
    out.append('')
    return out


def main():
    tl = A.types()
    lemmas = []
    for st, p, q, r in tl:
        lemmas += type_lemma(st, p, q, r)
    faces = face_lemmas()
    t1 = [(p, q) for st, p, q, r in tl if st == 1]
    t3 = [(p, q, r) for st, p, q, r in tl if st == 3]
    def wrap(items, sep, first_prefix, cont_prefix, width=110):
        lines, cur = [], first_prefix
        for j, it in enumerate(items):
            piece = it + (sep if j < len(items) - 1 else '')
            if len(cur) + len(piece) > width and cur.strip():
                lines.append(cur.rstrip())
                cur = cont_prefix
            cur += piece
        lines.append(cur.rstrip())
        return lines

    cls = []
    cls.append('/-- The angle feasible types `(p, q, 0)` with `p + q ≥ 3`. -/')
    cls.append('theorem types_r0 (p q : ℕ) (hs : 3 ≤ p + q) (hlo : 852 * p + 1150 * q < 6284)')
    cls.append('    (hhi : 628318 < 189300 * p + 314160 * q) :')
    cls += wrap(['p = %d ∧ q = %d' % pq for pq in t1], ' ∨ ', '    ', '      ')
    cls[-1] += ' := by'
    cls.append('  have hp : p ≤ 7 := by omega')
    cls.append('  have hq : q ≤ 5 := by omega')
    cls.append('  interval_cases p <;> interval_cases q <;> first | decide | (exfalso; omega)')
    cls.append('')
    cls.append('/-- The angle feasible types with `p + q + r ≥ 6` and `r ≥ 1`, other than `(5, 0, 1)`. -/')
    cls.append('theorem types_big (p q r : ℕ) (h6 : 6 ≤ p + q + r) (hr : 1 ≤ r) (hne : ¬ (p = 5 ∧ q = 0 ∧ r = 1))')
    cls.append('    (hlo : 852 * p + 1150 * (q + r) < 6284) (hhi : 628318 < 189300 * p + 314160 * (q + r)) :')
    cls += wrap(['p = %d ∧ q = %d ∧ r = %d' % t for t in t3], ' ∨ ', '    ', '      ')
    cls[-1] += ' := by'
    cls.append('  have hp : p ≤ 7 := by omega')
    cls.append('  have hq : q ≤ 3 := by omega')
    cls.append('  have hr3 : r ≤ 3 := by omega')
    cls.append('  interval_cases p <;> interval_cases q <;> interval_cases r <;>')
    cls.append('    first | decide | (exfalso; omega)')
    cls.append('')
    cases = []
    cases.append('  · subst hr0')
    cases.append('    rcases types_r0 p q (by omega) (by omega) (by omega) with')
    cases += wrap(['⟨rfl, rfl⟩' for _ in t1], ' | ', '      ', '      ')
    cases += wrap(['%s hm D' % type_name(1, p, q, 0) for p, q in t1], ', ', '    exacts [', '      ')
    cases[-1] += ']'
    cases.append('  · subst hp5 hq0 hr1')
    cases.append('    exact type_501 hm DT')
    cases.append('  · subst hn')
    cases.append('    rcases types_big p q r h6 hr1 hne hlo hhi with')
    cases += wrap(['⟨rfl, rfl, rfl⟩' for _ in t3], ' | ', '      ', '      ')
    cases += wrap(['%s hm D' % type_name(3, *t) for t in t3], ', ', '    exacts [', '      ')
    cases[-1] += ']'
    tmpl = open(sys.argv[1]).read()
    out = tmpl.replace('%%FACES%%', '\n'.join(faces).rstrip() + '\n')
    out = out.replace('%%TYPES%%', '\n'.join(lemmas).rstrip() + '\n\n' + '\n'.join(cls).rstrip() + '\n')
    out = out.replace('%%CASES%%', '\n'.join(cases))
    open(sys.argv[2], 'w').write(out)
    # report
    for st, p, q, r in tl:
        print(st, (p, q, r), plan(st, p, q, r))


if __name__ == '__main__':
    main()
