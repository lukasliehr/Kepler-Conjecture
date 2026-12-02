#!/usr/bin/env python3
"""lpfamcheck.py body.mod prep_table.txt

Compares every active inequality family of the linear programming model (Flyspeck's body.mod,
used by lpmodel.py) with the entry of the inequality list that carries the same identifier
(as tabulated by Certificates/NonlinearInequalities/src/prepcheck.py).

A family states  L >= 0  for a linear form L in the per-dart quantities azim, azim2, azim3
(dihedral angles of the simplex of the dart along its edges 1, 2, 3), rhazim, rhazim2, rhazim3
(the same multiplied by rho of the length of that edge), y1..y6 (edge lengths) and tau[j]
(= rhazim + rhazim2 + rhazim3 - (pi + sol0) for a triangle).  The list entry states  f < 0  on its
box, f a linear form in dihatn_x, dih2atn_x, dih3atn_x, rhazimatn_x, rhazim2atn_x, rhazim3atn_x,
sqrt_x1..sqrt_x6 and unit6 (the constant 1), with constant coefficients built from rationals,
pi, sol0 = 3 arccos(1/3) - pi (const1 = sol0/pi) and sqrt8.  The program checks f = -L exactly
(f < 0 then gives L > 0) and prints, for each family, the index set of the model next to the box
of the entry, for the domain comparison made in the text (Section 9).
"""
import re, sys
from fractions import Fraction as Fr

# ---------------- scalars: polynomials in pi^{+-1}, sol0, sqrt8 with rational coefficients
def S(d): return {k: v for k, v in d.items() if v != 0}
def sc(q): return S({(0, 0, 0): Fr(q)})
def sadd(a, b):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + v
    return S(r)
def smul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2])
            r[k] = r.get(k, 0) + v1 * v2
    return S(r)
def sneg(a): return {k: -v for k, v in a.items()}
def sinv(a):
    if len(a) != 1: raise ValueError('division by a sum')
    (k, v), = a.items(); return {(-k[0], -k[1], -k[2]): 1 / v}
PI = {(1, 0, 0): Fr(1)}; SOL0 = {(0, 1, 0): Fr(1)}; SQRT8 = {(0, 0, 1): Fr(1)}

def norm8(a):
    """reduce sqrt8^2 = 8"""
    r = {}
    for (p, s, q), v in a.items():
        while q >= 2: q -= 2; v *= 8
        while q < 0: q += 2; v /= 8
        r[(p, s, q)] = r.get((p, s, q), 0) + v
    return S(r)

# ---------------- linear forms: basis name -> scalar
def ladd(a, b):
    r = {k: dict(v) for k, v in a.items()}
    for k, v in b.items(): r[k] = sadd(r.get(k, {}), v)
    return {k: v for k, v in r.items() if v}
def lscale(a, s): return {k: smul(v, s) for k, v in a.items() if smul(v, s)}

BASIS_LIST = {'unit6': '1', 'sqrt_x1': 'y1', 'sqrt_x2': 'y2', 'sqrt_x3': 'y3', 'sqrt_x4': 'y4',
              'sqrt_x5': 'y5', 'sqrt_x6': 'y6', 'dihatn_x': 'azim', 'dih2atn_x': 'azim2',
              'dih3atn_x': 'azim3', 'rhazimatn_x': 'rhazim', 'rhazim2atn_x': 'rhazim2',
              'rhazim3atn_x': 'rhazim3'}

def tokenize(s):
    toks = []
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace(): i += 1; continue
        if s.startswith('--', i): toks.append(('neg',)); i += 2; continue
        if c in '()+*/<': toks.append((c,)); i += 1; continue
        if c in '#&':
            m = re.match(r'[#&]([0-9]+(\.[0-9]+)?)', s[i:]); toks.append(('num', Fr(m.group(1)))); i += m.end(); continue
        m = re.match(r'([A-Za-z_][A-Za-z_0-9]*)( x1 x2 x3 x4 x5 x6)?', s[i:])
        if m:
            name = m.group(1); toks.append(('id', name)); i += m.end(); continue
        raise SyntaxError(s[i:i + 30])
    return toks

def parse_list_body(body):
    """f < 0 with f linear in the basis -> dict basis -> scalar (constants under '1')"""
    b = body.strip()
    assert b.startswith('(') and b.endswith(')'); b = b[1:-1]
    if '\\/' in b: raise ValueError('disjunction')
    lhs, rhs = b.split('<')
    assert rhs.strip() == '&0'
    toks = tokenize(lhs); pos = [0]
    def peek(): return toks[pos[0]] if pos[0] < len(toks) else ('eof',)
    def eat(): t = peek(); pos[0] += 1; return t
    def pure(v): return set(v) <= {'1'}
    def expr():
        v = term()
        while peek()[0] == '+':
            eat(); v = ladd(v, term())
        return v
    def term():
        v = factor()
        while peek()[0] in ('*', '/'):
            op = eat()[0]; w = factor()
            if op == '*':
                if pure(v): v = lscale(w, v.get('1', {}))
                elif pure(w): v = lscale(v, w.get('1', {}))
                else: raise ValueError('product of basis functions')
            else:
                if not pure(w): raise ValueError('division by basis function')
                v = lscale(v, sinv(w.get('1', {})))
        return v
    def factor():
        t = eat()
        if t[0] == 'neg': return lscale(factor(), sc(-1))
        if t[0] == '(':
            v = expr(); assert eat()[0] == ')'; return v
        if t[0] == 'num': return {'1': sc(t[1])}
        if t[0] == 'id':
            n = t[1]
            if n in BASIS_LIST: return {BASIS_LIST[n]: sc(1)}
            if n == 'pi': return {'1': PI}
            if n == 'sol0': return {'1': SOL0}
            if n == 'const1': return {'1': smul(SOL0, sinv(PI))}
            if n == 'sqrt8': return {'1': SQRT8}
            raise ValueError('unknown ' + n)
        raise SyntaxError(str(t))
    v = expr()
    if peek()[0] != 'eof': raise SyntaxError('trailing')
    return {k: norm8(s) for k, s in v.items() if norm8(s)}

def parse_lp(ex):
    """LP expression (>= 0) -> linear form; tau[j] = rhazim + rhazim2 + rhazim3 - pi - sol0"""
    ex = re.sub(r'\b(azim|azim2|azim3|rhazim|rhazim2|rhazim3|y[1-6])\[i,j\]', r' \1 ', ex)
    ex = re.sub(r'\btau\[j\]', ' (rhazim + rhazim2 + rhazim3 - PI - SOL0) ', ex)
    ex = re.sub(r'\bsol\[j\]', ' (azim + azim2 + azim3 - PI) ', ex)
    toks = re.findall(r'[0-9]+\.?[0-9]*|[A-Za-z_][A-Za-z_0-9]*|[()+\-*/]', ex)
    pos = [0]
    def peek(): return toks[pos[0]] if pos[0] < len(toks) else None
    def eat(): t = peek(); pos[0] += 1; return t
    def expr():
        v = term()
        while peek() in ('+', '-'):
            op = eat(); w = term()
            v = ladd(v, w if op == '+' else lscale(w, sc(-1)))
        return v
    def term():
        v = factor()
        while peek() in ('*', '/'):
            op = eat(); w = factor()
            if op == '/':
                if not set(w) <= {'1'}: raise ValueError('division by a variable')
                v = lscale(v, sinv(w.get('1', {}))); continue
            if set(v) <= {'1'}: v = lscale(w, v.get('1', {}))
            elif set(w) <= {'1'}: v = lscale(v, w.get('1', {}))
            else: raise ValueError('nonlinear')
        return v
    def factor():
        t = eat()
        if t == '-': return lscale(factor(), sc(-1))
        if t == '(':
            v = expr(); assert eat() == ')'; return v
        if re.match(r'[0-9]', t): return {'1': sc(Fr(t))}
        if t == 'PI': return {'1': PI}
        if t == 'SOL0': return {'1': SOL0}
        if t == 'sqrt8': return {'1': SQRT8}
        if t not in ('azim', 'azim2', 'azim3', 'rhazim', 'rhazim2', 'rhazim3', 'y1', 'y2', 'y3', 'y4', 'y5', 'y6'):
            raise ValueError('unknown LP symbol ' + t)
        return {t: sc(1)}
    v = expr()
    assert peek() is None
    return {k: s for k, s in v.items() if s}

SIGMA = {'azim2': 'azim3', 'azim3': 'azim2', 'rhazim2': 'rhazim3', 'rhazim3': 'rhazim2',
         'y2': 'y3', 'y3': 'y2', 'y5': 'y6', 'y6': 'y5'}
def reflect(L): return {SIGMA.get(k, k): v for k, v in L.items()}

def split_disj(body):
    b = body.strip()[1:-1]
    parts = [p.strip() for p in b.split('\\/')]
    return ['(' + p + ')' for p in parts]

def box_symmetric(base):
    """the base box [lo,hi; ...] is invariant under x2<->x3, x5<->x6 (compared as texts)"""
    items = [''.join(t.split()) for t in base.strip()[1:-1].split(';')]
    return len(items) == 6 and items[1] == items[2] and items[4] == items[5]

def main():
    body = open(sys.argv[1]).read()
    body_active = re.sub(r'#[^\n]*', '', body)
    fams = re.findall(r"(ineq\d+) 'ID\[([^\]]*)\]'\s*\{ *\(i,j\) in (\w+) *\} *:\s*(.*?)>=\s*0\.0\s*;", body_active, re.S)
    table = {}
    for line in open(sys.argv[2]):
        pid, n, base, bd = [u.strip() for u in line.split(' | ', 3)]
        table[' '.join(pid.split())] = (base, bd)
    derived = {'3862621143 revised': 'Lemma quadtab (not used by the model)',
               '4240815464 a': 'Lemma quadtab', '9563139965D': 'Theorem main-local(5)'}
    count = {'direct': 0, 'reflected': 0, 'derived': 0, 'disjunction': 0, 'FAIL': 0}
    for name, ident, st, ex in fams:
        ident = ' '.join(ident.split())
        if ident in derived:
            print('%-8s %-24s %-24s derived: %s' % (name, ident, st, derived[ident])); count['derived'] += 1; continue
        keys = [k for k in table if k == ident or k.startswith(ident + ' split(')]
        if not keys:
            print('%-8s %-24s MISSING in list' % (name, ident)); count['FAIL'] += 1; continue
        try:
            L = parse_lp(' '.join(ex.split()))
        except Exception as e:
            print('%-8s %-24s %-24s LP-UNPARSED %r' % (name, ident, st, e)); count['FAIL'] += 1; continue
        negL = {b: sneg(v) for b, v in L.items()}
        verdicts = []
        for k in keys:
            base, bd = table[k]
            parts = split_disj(bd)
            found = None; others = []
            for part in parts:
                try: f = parse_list_body(part)
                except Exception as e: others.append(part); continue
                if found is None and f == negL: found = 'direct'
                elif found is None and f == reflect(negL) and box_symmetric(base): found = 'reflected'
                else: others.append(part)
            if found is None: verdicts.append((k, 'FAIL', base, []))
            else: verdicts.append((k, found, base, others))
        kinds = {v[1] for v in verdicts}
        if 'FAIL' in kinds: c = 'FAIL'
        elif any(v[3] for v in verdicts): c = 'disjunction'
        else: c = 'reflected' if 'reflected' in kinds else 'direct'
        count[c] += 1
        for k, verdict, base, others in verdicts:
            print('%-8s %-24s %-24s %-9s %s' % (name, ident, st, verdict, ' '.join(base.split())))
            for o in others: print('           other disjunct: %s' % ' '.join(o.split())[:220])
    print('SUMMARY families=%d direct=%d reflected=%d with_other_disjuncts=%d derived=%d FAIL=%d' % (
        len(fams), count['direct'], count['reflected'], count['disjunction'], count['derived'], count['FAIL']))

if __name__ == '__main__':
    main()
