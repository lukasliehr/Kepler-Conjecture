#!/usr/bin/env python3
"""validate.py WORK INDEX [NBOX NPOINT] -- numerical test of the enclosures of the Lean code (not a proof).

For random boxes inside the box of an entry, the models of the disjuncts are computed by the Lean code
(`#eval` of `leafModel`), their coefficients are read from the packed numbers, and at random points the value of
the program (50 digits, mpmath) is compared with the polynomial: |f(x) - P(t)| <= e must hold whenever the model
is valid.  Prints the largest ratio |f - P| / e."""
import sys, os, random, subprocess, re
from decimal import Decimal, getcontext
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get('KEPLER_REPO', os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(REPO, 'Certificates', 'NonlinearInequalities', 'src'))
import ineqfront as F
getcontext().prec = 60
sys.set_int_max_str_digits(0)
def mpf(x): return Decimal(x)
def sqrt(x): return x.sqrt()
def atan(x):
    getcontext().prec = 60
    r = F._atan_dec(abs(x), 60) if x != 0 else Decimal(0)
    getcontext().prec = 60
    return r if x >= 0 else -r
PI = F._pi_dec(60); getcontext().prec = 60
S = 44; W = 160; SID = [0, 1, 4, 10, 12, 17]; M = 35; NSLOT = 209
work, index = sys.argv[1], int(sys.argv[2])
nbox = int(sys.argv[3]) if len(sys.argv) > 3 else 6
npt = int(sys.argv[4]) if len(sys.argv) > 4 else 40
random.seed(index)

def read_prob(path):
    lines = open(path).read().split('\n'); i = 0
    box = [int(x) for x in lines[1].split()[1:]]
    nk = int(lines[2].split()[1]); i = 3 + nk
    nd = int(lines[i].split()[1]); i += 1
    progs = []
    for d in range(nd):
        _, dd, strict, n = lines[i].split(); i += 1
        ins = [lines[i + j].split() for j in range(int(n))]; i += int(n)
        progs.append(ins)
    return box, progs
box, progs = read_prob(os.path.join(work, 'probs', 'P%04d.prob' % index))

def evalp(ins, x):
    reg = list(x)
    for t in ins:
        op = t[0]
        if op == 'cst': v = None
        k = lambda j: reg[int(t[j])]
        if op == 'cst': v = ('K', int(t[4]))
        elif op == 'addK': v = ('A', int(t[4]), k(5))
        elif op == 'mulK': v = ('M', int(t[4]), k(5))
        elif op == 'add': v = k(1) + k(2)
        elif op == 'sub': v = k(1) - k(2)
        elif op == 'mul': v = k(1) * k(2)
        elif op == 'div': v = k(1) / k(2) if k(2) != 0 else mpf(0)
        elif op == 'neg': v = -k(1)
        elif op == 'sq': v = k(1) * k(1)
        elif op == 'inv': v = 1 / k(1) if k(1) != 0 else mpf(0)
        elif op == 'sqrt': v = sqrt(k(1)) if k(1) > 0 else mpf(0)
        elif op == 'atan': v = atan(k(1))
        if isinstance(v, tuple):          # constants: their exact values come from the closed expressions
            kv = CONST[v[1]]
            v = kv if v[0] == 'K' else (v[2] + kv if v[0] == 'A' else v[2] * kv)
        reg.append(v)
    return reg[-1]

# exact values of the constants from the Lean module (closed expressions)
def cexpr_val(s):
    toks = re.findall(r'\(|\)|\.[a-z]+|true|false|\d+', s); pos = [0]
    def parse():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            v = parse(); assert toks[pos[0]] == ')'; pos[0] += 1; return v
        if t == '.pi': return PI
        if t == '.rat':
            ng = toks[pos[0]] == 'true'; n = int(toks[pos[0] + 1]); d = int(toks[pos[0] + 2]); pos[0] += 3
            return (-1 if ng else 1) * mpf(n) / d
        if t == '.atom':
            ng = toks[pos[0]] == 'true'; mag = int(toks[pos[0] + 1]); pos[0] += 4
            return (-1 if ng else 1) * mpf('1.23175442209030439035')          # hminus
        if t in ('.neg', '.sqrt', '.atan'):
            a = parse(); return -a if t == '.neg' else (sqrt(a) if t == '.sqrt' else atan(a))
        a = parse(); b = parse()
        return {'.add': a + b, '.sub': a - b, '.mul': a * b, '.div': a / b}[t]
    return parse()
CONST = []
lean = open(os.path.join('Kepler/Nonlinear/Gen', 'P%04d.lean' % index)).read()
body = lean[lean.index('def consts'):lean.index(']', lean.index('def consts'))]
for line in body.split('\n')[1:]:
    line = line.strip().rstrip(',')
    if not line: continue
    inner = line[1:line.rindex(')')]          # (cexpr, ng, mag, dq)
    ce = inner.rsplit(',', 3)[0]
    CONST.append(cexpr_val(ce))

def pack(b):
    return '⟨' + ', '.join(str(x) for x in b) + '⟩'
boxes = []
for _ in range(nbox):
    b = []
    for i in range(6):
        lo, hi = box[2 * i], box[2 * i + 1]
        w = hi - lo
        if w <= 1: b += [lo, hi]; continue
        sw = max(1, int(w * random.choice([1, 0.5, 0.25, 0.1, 0.03, 0.01, 0.003])))
        a = lo + random.randint(0, w - sw); b += [a, a + sw]
    boxes.append(b)
src = 'import Kepler.Nonlinear.Diag\nimport Kepler.Nonlinear.Gen.P%04d\nopen CAP.TaylorModel Kepler.Nonlinear Kepler.Nonlinear.Gen.P%04d\n' % (index, index)
for b in boxes:
    for d in range(len(progs)):
        src += '#eval (fun (T : TM) => (T.v, T.e, T.ok)) (leafModel c6 par6 ev%d %s)\n' % (d, pack(b))
os.makedirs(os.path.join(work, 'diag'), exist_ok=True)
fn = os.path.join(work, 'diag', 'V%04d.lean' % index)
open(fn, 'w').write(src)
env = dict(os.environ, LEAN_PATH=os.path.abspath('build') + ':' + os.path.expanduser('~/Lean4CAP/.lake/build/lib/lean'))
out = subprocess.run(['lean', fn], capture_output=True, text=True, env=env).stdout
res = re.findall(r'\((\d+),\s*(\d+),\s*(true|false)\)', out)
assert len(res) == len(boxes) * len(progs), out[:2000]

kept = {0: ()}
for i in range(6): kept[M + SID[i]] = (i,)
for i in range(6):
    for j in range(i, 6): kept[2 * M + SID[i] + SID[j]] = (i, j)
hb = sum(1 << (W * k + W - 1) for k in kept)
K = W * NSLOT
worst = mpf(0); nvalid = 0; ntot = 0; bad = 0
it = iter(res)
for b in boxes:
    for d in range(len(progs)):
        v, e, ok = next(it); v = int(v); e = int(e); ntot += 1
        if ok != 'true': continue
        nvalid += 1
        X = (v + hb) % (1 << K)
        coef = {}
        for k, mon in kept.items():
            coef[mon] = ((X >> (W * k)) & ((1 << W) - 1)) - (1 << (W - 1))
        for _ in range(npt):
            t = [mpf(random.choice([-1, 1])) if random.random() < 0.3 else mpf(repr(random.uniform(-1, 1))) for _ in range(6)]
            x = [(mpf(b[2 * i]) + (mpf(b[2 * i + 1]) - b[2 * i]) * (t[i] + 1) / 2) / 2**S for i in range(6)]
            f = evalp(progs[d], x)
            p = mpf(0)
            for mon, c in coef.items():
                term = mpf(c)
                for i in mon: term *= t[i]
                p += term
            err = abs(f * 2**S - p)
            ratio = err / e if e > 0 else (mpf(0) if err == 0 else mpf(10)**9)
            if ratio > worst: worst = ratio
            if ratio > 1: bad += 1
print('entry %d: %d models, %d valid, worst |f - P| / e = %s, violations %d' % (index, ntot, nvalid, '%.5g' % float(worst), bad))
