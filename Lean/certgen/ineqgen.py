#!/usr/bin/env python3
"""ineqgen.py -- (C1) the nonlinear inequalities as programs of the Lean checker.

The source is the table of the 807 entries of the prepared list of inequalities
(`Certificates/NonlinearInequalities/prep/prep_table.txt.xz`: identifier | cases | base box | body).  The
expression of every disjunct is built with the function library of `ineqfront.py` (the front end of the
certificates of the proof) and written as a program of `Kepler/Nonlinear/Kernel.lean`: one list of instructions
for each disjunct, with the constants of the entry as closed expressions.

  ineqgen.py probs WORK [FIRST LAST]     the problem files WORK/probs/P<index>.prob for `nlsearch`, and
                                         WORK/manifest.tsv (index, disjuncts, instructions, state, identifier)
  ineqgen.py lean WORK INDEX[,INDEX..]|all OUTDIR [MAXLEAVES [FILEMS]]
                                         the Lean modules of entries: OUTDIR/P<index>.lean (constants, programs,
                                         tests), B<index>.lean (the two forms of the programs agree), and from
                                         WORK/certs/P<index>.cert the files C<index>_<k>.lean (the tests of the
                                         parts of the tree), T<index>.lean (the tree) and S<index>.lean (the
                                         inequality of the entry, from the theorem of the checker)

A problem file:   P index identifier / B lo hi (six pairs, units 2^-44) / K n, then n lines of the constants
(ng mag dq, for the search only) / D nd / for every disjunct: F d strict n, then n instructions with absolute
register numbers (0..5 are the variables, instruction j defines the register 6 + j) / E.
"""
import sys, os, lzma, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get('KEPLER_REPO', os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(REPO, 'Certificates', 'NonlinearInequalities', 'src'))
import ineqfront as F

S = 44
ONE = 1 << S
TABLE = os.path.join(REPO, 'Certificates', 'NonlinearInequalities', 'prep', 'prep_table.txt.xz')

class Unsupported(Exception):
    pass

XOPS = ('sin', 'cos', 'matan')

EXTRA = os.path.join(HERE, 'extra_table.txt')

def load_table():
    """the 807 entries of the prepared list, then the further statements of `extra_table.txt` (`mkextra.py`)"""
    rows = []
    with lzma.open(TABLE, 'rt') as f:
        for line in f:
            if not line.strip(): continue
            pid, n, base, body = line.rstrip('\n').split(' | ', 3)
            rows.append((pid, int(n), base, body))
    if os.path.exists(EXTRA):
        for line in open(EXTRA):
            if not line.strip(): continue
            pid, n, base, body = line.rstrip('\n').split(' | ', 3)
            rows.append((pid, int(n), base, body))
    return rows

# ------------------------------------------------------------------------------------------------ programs
class Entry:
    """The programs of one entry: constants (closed expressions with balls) and one program per disjunct."""
    def __init__(self, pid, base, body):
        self.pid = pid
        F._cache.clear()
        dom = F.parse_domain(base)
        self.box = [(math.floor(d[0] * ONE), math.ceil(d[1] * ONE)) for d in dom]
        assert len(self.box) == 6 and all(0 <= lo <= hi < 2**64 for lo, hi in self.box)
        p = F.Parser(F.tokenize(body), F.VARS)
        items = F.flatten_disj(p.disj())
        if p.i != len(p.t): raise SyntaxError('trailing tokens in body')
        self.consts = []          # (cexpr, ng, mag, dq)
        self.cindex = {}
        self.isc = {}
        self.progs = []           # (strict, instructions)
        for kind, e in items:
            self.progs.append((kind == '<', self.program(e)))
        # an entry with a sine, a cosine or `matan` has extended programs (`Kepler/Nonlinear/Ext.lean`)
        self.ext = any(t[0] in XOPS for _, ins in self.progs for t in ins)

    @classmethod
    def build(cls, pid, box, builder):
        """an entry from the expressions `builder()` returns (a list of (strict, expression)), on the box `box`"""
        self = cls.__new__(cls)
        self.pid = pid
        F._cache.clear()
        self.box = box
        self.consts = []; self.cindex = {}; self.isc = {}; self.progs = []
        for strict, e in builder():
            self.progs.append((strict, self.program(e)))
        self.ext = any(t[0] in XOPS for _, ins in self.progs for t in ins)
        return self

    # -- constants
    def isconst(self, e):
        k = id(e)
        if k not in self.isc:
            # a sine, a cosine or `matan` is an operation on a register, also for a constant argument
            self.isc[k] = (e.op not in ('v', 'm', 'S', 'C')) and all(self.isconst(a) for a in e.args)
        return self.isc[k]

    def cexpr(self, e):
        """closed expression of a constant node, as a nested tuple"""
        op = e.op
        if op == 'c':
            lo, hi = e.val
            if lo == hi:
                return ('rat', lo < 0, abs(lo).numerator, abs(lo).denominator)
            mid = (lo + hi) / 2                           # hminus is the only one; its ball in units 2^-64
            mag = round(abs(mid) * 2**64)
            dq = math.ceil((hi - lo) / 2 * 2**64) + 1
            return ('atom', mid < 0, mag, dq, 0)
        if op == 'pi': return ('pi',)
        a = [self.cexpr(x) for x in e.args]
        if op in ('+', '-', '*', '/'):
            return ({'+': 'add', '-': 'sub', '*': 'mul', '/': 'div'}[op], a[0], a[1])
        if op == 'n': return ('neg', a[0])
        if op == 'q': return ('mul', a[0], a[0])
        if op == 'p':
            r = a[0]
            for _ in range(e.val - 1): r = ('mul', r, a[0])
            return r
        if op == 's': return ('sqrt', a[0])
        if op == 't': return ('atan', a[0])
        raise Unsupported('constant with ' + op)

    def cval(self, e):
        lo, hi = F.eval_const_interval(e)
        return (lo + hi) / 2, (hi - lo) / 2

    def const(self, e, neg=False, recip=False):
        """index, ng, mag, dq of the constant of the node e (or of its negative, or of its reciprocal)"""
        ce = self.cexpr(e)
        mid, rad = self.cval(e)
        if recip:
            ce = ('div', ('rat', False, 1, 1), ce)
            lo, hi = mid - rad, mid + rad
            assert lo > 0 or hi < 0
            mid, rad = (1 / lo + 1 / hi) / 2, abs(1 / lo - 1 / hi) / 2
        if neg:
            ce = ('neg', ce) if ce[0] != 'rat' else ('rat', not ce[1], ce[2], ce[3])
            mid = -mid
        # the ball: the nearest multiple of 2^-44, with a radius of one unit (`constsOK` tests it at the scale 2^-64)
        ng = ce[1] if ce[0] == 'rat' else mid < 0
        mag = round(abs(mid) * ONE)
        dq = 1
        assert rad * ONE < Fr(1, 4)
        key = (ce, ng, mag, dq)
        if key not in self.cindex:
            self.cindex[key] = len(self.consts); self.consts.append(key)
        return self.cindex[key], ng, mag, dq

    # -- one program
    def program(self, root):
        ins = []; reg = {}
        def emit(*t):
            ins.append(t); return 5 + len(ins)
        def visit(e):
            k = id(e)
            if k in reg: return reg[k]
            op = e.op
            if self.isconst(e):
                r = emit('cst', *self.const(e))
            elif op == 'v': r = e.val
            elif op in ('+', '-', '*', '/'):
                a, b = e.args
                ca, cb = self.isconst(a), self.isconst(b)
                if op == '+':
                    if ca: r = emit('addK', *self.const(a), visit(b))
                    elif cb: r = emit('addK', *self.const(b), visit(a))
                    else: r = emit('add', visit(a), visit(b))
                elif op == '-':
                    if cb: r = emit('addK', *self.const(b, neg=True), visit(a))
                    elif ca:
                        nb = emit('neg', visit(b)); r = emit('addK', *self.const(a), nb)
                    else: r = emit('sub', visit(a), visit(b))
                elif op == '*':
                    if ca: r = emit('mulK', *self.const(a), visit(b))
                    elif cb: r = emit('mulK', *self.const(b), visit(a))
                    elif a is b: r = emit('sq', visit(a))
                    else: r = emit('mul', visit(a), visit(b))
                else:
                    if cb: r = emit('mulK', *self.const(b, recip=True), visit(a))
                    elif ca:
                        ib = emit('inv', visit(b))
                        if F.is_c(a) and F.cval(a) == 1: r = ib
                        else: r = emit('mulK', *self.const(a), ib)
                    else: r = emit('div', visit(a), visit(b))
            elif op == 'n': r = emit('neg', visit(e.args[0]))
            elif op == 'q': r = emit('sq', visit(e.args[0]))
            elif op == 'p':
                x = visit(e.args[0]); r = emit('sq', x)
                for _ in range(e.val - 2): r = emit('mul', r, x)
            elif op == 's': r = emit('sqrt', visit(e.args[0]))
            elif op == 't': r = emit('atan', visit(e.args[0]))
            elif op == 'm': r = emit('matan', visit(e.args[0]))
            elif op == 'S': r = emit('sin', visit(e.args[0]))
            elif op == 'C': r = emit('cos', visit(e.args[0]))
            else: raise Unsupported('operation ' + op)
            reg[k] = r
            return r
        sys.setrecursionlimit(100000)
        r = visit(root)
        if r != 5 + len(ins):                    # the result is a variable or an earlier register
            emit('mulK', *self.const(F.const(1)), r)
        return ins

    # -- text for the search
    def write_prob(self, f, index):
        f.write('P %d %s\nB %s\n' % (index, self.pid, ' '.join('%d %d' % b for b in self.box)))
        f.write('K %d\n' % len(self.consts))
        for ce, ng, mag, dq in self.consts: f.write('%d %d %d\n' % (ng, mag, dq))
        f.write('D %d\n' % len(self.progs))
        for d, (strict, ins) in enumerate(self.progs):
            f.write('F %d %d %d\n' % (d, strict, len(ins)))
            for t in ins:
                if t[0] == 'cst': f.write('cst %d %d %d %d\n' % (t[2], t[3], t[4], t[1]))
                elif t[0] in ('addK', 'mulK'): f.write('%s %d %d %d %d %d\n' % (t[0], t[2], t[3], t[4], t[1], t[5]))
                else: f.write(' '.join(str(x) for x in t) + '\n')
        f.write('E\n')

# ------------------------------------------------------------------------------------------------ Lean text
def lean_bool(b): return 'true' if b else 'false'

def lean_cexpr(ce):
    k = ce[0]
    if k == 'rat': return '(.rat %s %d %d)' % (lean_bool(ce[1]), ce[2], ce[3])
    if k == 'pi': return '.pi'
    if k == 'atom': return '(.atom %s %d %d %d)' % (lean_bool(ce[1]), ce[2], ce[3], ce[4])
    if k in ('neg', 'sqrt', 'atan'): return '(.%s %s)' % (k, lean_cexpr(ce[1]))
    return '(.%s %s %s)' % (k, lean_cexpr(ce[1]), lean_cexpr(ce[2]))

def lean_instr(t, i, ext=False):
    """instruction number i (it defines the register 6 + i) with distances from the newest register 5 + i;
    in an extended program the instructions of `Kernel.lean` are wrapped by `.base`"""
    dist = lambda r: 5 + i - r
    op = t[0]
    if op in XOPS: return '.%s %d' % (op, dist(t[1]))
    if op == 'cst': txt = '.cst %s %d %d %d' % (lean_bool(t[2]), t[3], t[4], t[1])
    elif op in ('addK', 'mulK'): txt = '.%s %s %d %d %d %d' % (op, lean_bool(t[2]), t[3], t[4], t[1], dist(t[5]))
    else: txt = '.%s %s' % (op, ' '.join(str(dist(r)) for r in t[1:]))
    return '.base (%s)' % txt if ext else txt

def lean_line(t, i):
    """the same instruction as an operation on bound variables"""
    nm = lambda r: ('x%d' % r) if r < 6 else ('r%d' % r)
    op = t[0]
    if op == 'cst': return 'constTM c %s %d %d' % (lean_bool(t[2]), t[3], t[4])
    if op == 'addK': return 'opAddK c %s %d %d %s' % (lean_bool(t[2]), t[3], t[4], nm(t[5]))
    if op == 'mulK': return 'opMulK c %s %d %d %s' % (lean_bool(t[2]), t[3], t[4], nm(t[5]))
    if op == 'add': return 'opAdd c %s %s' % (nm(t[1]), nm(t[2]))
    if op == 'sub': return 'opSub c %s %s' % (nm(t[1]), nm(t[2]))
    if op == 'mul': return 'opMul c %s %s' % (nm(t[1]), nm(t[2]))
    if op == 'div': return 'opDiv c %s %s' % (nm(t[1]), nm(t[2]))
    if op == 'neg': return 'opNeg c %s' % nm(t[1])
    if op == 'sq': return 'opMul c %s %s' % (nm(t[1]), nm(t[1]))
    if op == 'inv': return 'opInv c %s' % nm(t[1])
    if op == 'sqrt': return 'opSqrt c %s' % nm(t[1])
    if op == 'atan': return 'opAtan c p %s' % nm(t[1])
    if op == 'sin': return 'opSin c %s' % nm(t[1])
    if op == 'cos': return 'opCos c %s' % nm(t[1])
    if op == 'matan': return 'opMatan c p %s' % nm(t[1])
    raise ValueError(op)

def lean_box(box):
    return '⟨' + ', '.join('%d, %d' % b for b in box) + '⟩'

def write_program_module(ent, index, outdir, modprefix):
    """P<index>: constants, programs and tests (kernel code only); B<index>: the two forms of every program agree"""
    import io
    f = io.StringIO()
    if True:
        f.write('import Kepler.Nonlinear.%s\n\n' % ('Ext' if ent.ext else 'Kernel'))
        f.write('/-! The programs of the entry `%s` of the list of nonlinear inequalities (written by\n`certgen/ineqgen.py`): '
                '%d constants, %d disjuncts with %s instructions. -/\n\n' % (
                    ent.pid, len(ent.consts), len(ent.progs), ', '.join(str(len(p[1])) for p in ent.progs)))
        f.write('set_option maxRecDepth 1000000\nset_option linter.unusedVariables false\n\n')
        f.write('namespace %s.P%04d\n\nopen CAP.TaylorModel Kepler.Nonlinear\n\n' % (modprefix, index))
        f.write('/-- The constants with their balls. -/\ndef consts : List (CExpr × Bool × Nat × Nat) := [\n')
        f.write(',\n'.join('  (%s, %s, %d, %d)' % (lean_cexpr(ce), lean_bool(ng), mag, dq) for ce, ng, mag, dq in ent.consts))
        f.write(']\n\ntheorem consts_ok : constsOK consts = true := by decide +kernel\n\n')
        for d, (strict, ins) in enumerate(ent.progs):
            f.write('/-- The instructions of the disjunct %d. -/\ndef prog%d : List %s := [\n' % (d, d, 'XInstr' if ent.ext else 'Instr'))
            f.write(',\n'.join('  ' + lean_instr(t, i, ent.ext) for i, t in enumerate(ins)))
            f.write(']\n\n/-- The disjunct %d with one bound variable for each register. -/\n' % d)
            f.write('def ev%d : Ev := fun c p x0 x1 x2 x3 x4 x5 =>\n' % d)
            for i, t in enumerate(ins):
                f.write('  withT (%s) fun r%d =>\n' % (lean_line(t, i), 6 + i))
            f.write('  r%d\n\n' % (5 + len(ins)))
        f.write('/-- The tests of the disjuncts. -/\ndef fs : List (Box → Bool) := [%s]\n\n' % ', '.join(
            'leafK c6 par6 %s ev%d' % (lean_bool(strict), d) for d, (strict, _) in enumerate(ent.progs)))
        f.write('/-- The box of the entry. -/\ndef box : Box := %s\n\n' % lean_box(ent.box))
        f.write('end %s.P%04d\n' % (modprefix, index))
    write_if_changed(os.path.join(outdir, 'P%04d.lean' % index), f.getvalue())
    f = io.StringIO()
    if True:
        f.write('import Kepler.Nonlinear.KernelRfl\nimport %s.P%04d\n\n' % (modprefix, index))
        f.write('/-! The two forms of the programs of the entry `%s` are equal by reduction (written by\n`certgen/ineqgen.py`). -/\n\n' % ent.pid)
        f.write('namespace %s.P%04d\n\nopen Kepler.Nonlinear\n\n' % (modprefix, index))
        for d in range(len(ent.progs)):
            f.write('theorem ev%d_eq : ev%d = %s prog%d := by kernel_rfl\n\n' % (d, d, 'xrunEv' if ent.ext else 'runEv', d))
        f.write('end %s.P%04d\n' % (modprefix, index))
    write_if_changed(os.path.join(outdir, 'B%04d.lean' % index), f.getvalue())

# ------------------------------------------------------------------------------------------------ trees
def parse_tree(tokens, pos=0):
    """prefix notation: S<i> left right | L<d>; returns (tree, next position); iterative"""
    stack = []; out = None
    while True:
        t = tokens[pos]; pos += 1
        if t[0] == 'L':
            node = ('L', int(t[1:]))
            while True:
                if not stack: return node, pos
                top = stack[-1]
                if len(top) == 2: top.append(node); break
                node = ('S', top[1], top[2], node); stack.pop()
        else:
            stack.append(['S', int(t[1:])])

def leaves(t): return 1 if t[0] == 'L' else leaves(t[2]) + leaves(t[3])

# the kernel time of an instruction in ms (measured; the same table as in nlsearch.c)
INS_MS = {'cst': 0.08, 'addK': 0.13, 'mulK': 0.14, 'add': 0.17, 'sub': 0.17, 'mul': 0.24, 'sq': 0.24, 'div': 1.1,
          'inv': 0.85, 'neg': 0.06, 'sqrt': 0.95, 'atan': 0.9, 'sin': 5.0, 'cos': 4.7, 'matan': 6.5}
def prog_ms(ins): return 0.6 + sum(INS_MS[t[0]] for t in ins)
def cost(t, ms): return ms[t[1]] if t[0] == 'L' else cost(t[2], ms) + cost(t[3], ms)

def lean_tree(t):
    if t[0] == 'L': return '(.leaf %d)' % t[1]
    if t[0] == 'R': return t[1]
    return '(.split %d %s %s)' % (t[1], lean_tree(t[2]), lean_tree(t[3]))

def box_half(box, i, right):
    lo, hi = box[i]; mid = (lo + hi) >> 1
    b = list(box); b[i] = (mid, hi) if right else (lo, mid)
    return b

def cut(t, box, maxleaves, maxms, ms, parts):
    """replace the subtrees with at most maxleaves leaves and maxms ms of kernel time by references;
    parts collects (tree, box, ms)"""
    c = cost(t, ms)
    if t[0] == 'L' or (leaves(t) <= maxleaves and c <= maxms):
        parts.append((t, box, c)); return ('R', len(parts) - 1)
    return ('S', t[1], cut(t[2], box_half(box, t[1], False), maxleaves, maxms, ms, parts),
            cut(t[3], box_half(box, t[1], True), maxleaves, maxms, ms, parts))

def proof_term(t):
    if t[0] == 'R': return 'c%d' % t[1]
    return '(check_split %s %s)' % (proof_term(t[2]), proof_term(t[3]))

def lean_tree_refs(t):
    if t[0] == 'R': return 't%d' % t[1]
    if t[0] == 'L': return '(.leaf %d)' % t[1]
    return '(.split %d %s %s)' % (t[1], lean_tree_refs(t[2]), lean_tree_refs(t[3]))

# ------------------------------------------------------------------------------------------------ main
def main():
    cmd = sys.argv[1]
    rows = load_table()
    if cmd == 'probs':
        work = sys.argv[2]
        first = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        last = int(sys.argv[4]) if len(sys.argv) > 4 else len(rows) - 1
        os.makedirs(os.path.join(work, 'probs'), exist_ok=True)
        with open(os.path.join(work, 'manifest.tsv'), 'a' if first else 'w') as man:
            for index in range(first, last + 1):
                pid, n, base, body = rows[index]
                try:
                    ent = Entry(pid, base, body)
                    with open(os.path.join(work, 'probs', 'P%04d.prob' % index), 'w') as f: ent.write_prob(f, index)
                    man.write('%d\t%d\t%s\tok\t%s\n' % (index, len(ent.progs), ','.join(str(len(p[1])) for p in ent.progs), pid))
                except Unsupported as ex:
                    man.write('%d\t0\t-\tunsupported: %s\t%s\n' % (index, ex, pid))
    elif cmd == 'lean':
        work, which, outdir = sys.argv[2], sys.argv[3], sys.argv[4]
        maxleaves = int(sys.argv[5]) if len(sys.argv) > 5 else 32
        filems = float(sys.argv[6]) if len(sys.argv) > 6 else 4000.0
        modprefix = os.environ.get('MODPREFIX', 'Kepler.Nonlinear.Gen')
        os.makedirs(outdir, exist_ok=True)
        todo = range(len(rows)) if which == 'all' else [int(x) for x in which.split(',')]
        tot = [0, 0, 0, 0.0]
        for index in todo:
            pid, n, base, body = rows[index]
            try: ent = Entry(pid, base, body)
            except Unsupported: continue
            write_program_module(ent, index, outdir, modprefix)
            cert = os.path.join(work, 'certs', 'P%04d.cert' % index)
            toks = None
            if os.path.exists(cert):
                for line in open(cert):
                    if line.startswith('T '): toks = line.split()[1:]
            if toks is None: continue
            tree, pos = parse_tree(toks)
            assert pos == len(toks)
            nparts, names, tms = write_cert_modules(ent, index, tree, outdir, modprefix, maxleaves, filems)
            tot[0] += leaves(tree); tot[1] += nparts; tot[2] += len(names); tot[3] += tms
            if which != 'all': print('entry %d: %d leaves, %d parts, %d files' % (index, leaves(tree), nparts, len(names)))
        print('total: %d leaves, %d parts, %d files, estimated kernel time %.2f CPU-h' % (tot[0], tot[1], tot[2], tot[3] / 3.6e6))
    else:
        raise SystemExit(__doc__)

PARTS_SMALL = 256        # trees with more parts are joined by evaluation in the kernel (`Parts.lean`)
GROUP_PARTS = 512        # parts in a group of certificate files

def lean_ptree(t):
    if t[0] == 'R': return '(.ref t%d)' % t[1]
    return '(.split %d %s %s)' % (t[1], lean_ptree(t[2]), lean_ptree(t[3]))

def write_large_tree(ent, index, tree, top, parts, files, names, outdir, modprefix):
    """D<index>_<g>: the parts of a group of certificate files as a list, all of which pass; T<index>: the kernel
    compares the segments of the list of the parts of the tree with these lists"""
    groups = []; ks0 = []; fn0 = []
    for fi, ks in enumerate(files):
        if ks0 and len(ks0) + len(ks) > GROUP_PARTS:
            groups.append((ks0, fn0)); ks0 = []; fn0 = []
        ks0 = ks0 + ks; fn0 = fn0 + [names[fi]]
    groups.append((ks0, fn0))
    ns = '%s.P%04d' % (modprefix, index)
    for g, (ks, fns) in enumerate(groups):
        out = ['import Kepler.Nonlinear.Parts\n'] + ['import %s.%s\n' % (modprefix, n) for n in fns]
        out.append('\n/-! The parts %d to %d of the tree of the entry `%s` with their boxes (written by\n`certgen/ineqgen.py`). -/\n\n' % (ks[0], ks[-1], ent.pid))
        out.append('set_option maxRecDepth 1000000\n\nnamespace %s\n\nopen Kepler.Nonlinear\n\n' % ns)
        out.append('def ps%d : List (Tree × Box) := [\n%s]\n\n' % (g, ',\n'.join(
            '  (t%d, %s)' % (k, lean_box(parts[k][1])) for k in ks)))
        term = '(AllOK.nil fs)'
        for k in reversed(ks): term = '(AllOK.cons c%d %s)' % (k, term)
        out.append('theorem ok%d : AllOK fs ps%d :=\n  %s\n\n' % (g, g, term))
        out.append('end %s\n' % ns)
        write_if_changed(os.path.join(outdir, 'D%04d_%03d.lean' % (index, g)), ''.join(out))
    G = len(groups)
    out = ['import Kepler.Nonlinear.KernelRfl\n'] + ['import %s.D%04d_%03d\n' % (modprefix, index, g) for g in range(G)]
    out.append('\n/-! The tree of the entry `%s`: %d leaves in %d parts and %d groups (written by `certgen/ineqgen.py`).\n'
               'The kernel compares the parts of the tree, with the boxes that the bisections give, with the lists of the\n'
               'groups. -/\n\n' % (ent.pid, leaves(tree), len(parts), G))
    out.append('set_option maxRecDepth 1000000\n\nnamespace %s\n\nopen Kepler.Nonlinear\n\n' % ns)
    # no code is generated for the tree (the compiler runs out of its limit on a tree of a megabyte)
    out.append('/-- The tree of bisections down to the parts. -/\nnoncomputable def ptree : PTree := %s\n\n' % lean_ptree(top))
    out.append('/-- The tree of bisections of the box of the entry. -/\nnoncomputable def tree : Tree := ptree.expand\n\n')
    out.append('/-- The parts of the tree with their boxes. -/\nnoncomputable def lv0 : List (Tree × Box) := ptree.leaves box []\n')
    for g in range(1, G):
        out.append('noncomputable def lv%d : List (Tree × Box) := lv%d.drop %d\n' % (g, g - 1, len(groups[g - 1][0])))
    out.append('\n')
    for g in range(G - 1):
        out.append('theorem e%d : lv%d.take %d = ps%d := by kernel_rfl\n' % (g, g, len(groups[g][0]), g))
    out.append('theorem e%d : lv%d = ps%d := by kernel_rfl\n\n' % (G - 1, G - 1, G - 1))
    term = '(AllOK.of_eq e%d ok%d)' % (G - 1, G - 1)
    for g in reversed(range(G - 1)):
        term = '(AllOK.split %d (AllOK.of_eq e%d ok%d) %s)' % (len(groups[g][0]), g, g, term)
    out.append('theorem checked : check fs tree box = true :=\n  check_of_leaves %s\n\n' % term)
    out.append('end %s\n' % ns)
    write_if_changed(os.path.join(outdir, 'T%04d.lean' % index), ''.join(out))

def write_if_changed(path, text):
    if os.path.exists(path) and open(path).read() == text: return
    with open(path, 'w') as f: f.write(text)

def write_cert_modules(ent, index, tree, outdir, modprefix, maxleaves, filems):
    """the parts of the tree: at most maxleaves leaves and filems / 3 ms a part, about filems ms a file"""
    ms = [prog_ms(ins) for _, ins in ent.progs]
    parts = []
    top = cut(tree, ent.box, maxleaves, filems / 3.0, ms, parts)
    files = [[]]; acc = 0.0
    for k, (t, box, c) in enumerate(parts):
        if files[-1] and acc + c > filems:
            files.append([]); acc = 0.0
        files[-1].append(k); acc += c
    names = []
    for fi, ks in enumerate(files):
        name = 'C%04d_%03d' % (index, fi); names.append(name)
        out = ['import %s.P%04d\n\n/-! Tests of parts of the tree of the entry `%s` (written by `certgen/ineqgen.py`). -/\n\n' % (modprefix, index, ent.pid)]
        out.append('namespace %s.P%04d\n\nopen Kepler.Nonlinear\n\n' % (modprefix, index))
        for k in ks:
            t, box, c = parts[k]
            out.append('def t%d : Tree := %s\n' % (k, lean_tree(t)))
            out.append('theorem c%d : check fs t%d %s = true := by decide +kernel\n\n' % (k, k, lean_box(box)))
        out.append('end %s.P%04d\n' % (modprefix, index))
        write_if_changed(os.path.join(outdir, name + '.lean'), ''.join(out))
    if len(parts) <= PARTS_SMALL:
        # a small tree: the theorems of the parts are joined by `check_split` (the elaborator computes the boxes)
        out = ['import %s.%s\n' % (modprefix, n) for n in names]
        out.append('import Kepler.Nonlinear.Tree\n')
        out.append('\n/-! The tree of the entry `%s`: %d leaves in %d parts (written by `certgen/ineqgen.py`). -/\n\n' % (ent.pid, leaves(tree), len(parts)))
        out.append('set_option maxRecDepth 1000000\n\nnamespace %s.P%04d\n\nopen Kepler.Nonlinear\n\n' % (modprefix, index))
        out.append('/-- The tree of bisections of the box of the entry. -/\ndef tree : Tree := %s\n\n' % lean_tree_refs(top))
        out.append('theorem checked : check fs tree box = true := %s\n\n' % proof_term(top))
        out.append('end %s.P%04d\n' % (modprefix, index))
        write_if_changed(os.path.join(outdir, 'T%04d.lean' % index), ''.join(out))
    else:
        write_large_tree(ent, index, tree, top, parts, files, names, outdir, modprefix)
    # the statement of the entry, from the theorem of the checker
    nd = len(ent.progs)
    X = 'x' if ent.ext else ''
    out = ['import Kepler.Nonlinear.%s\nimport %s.B%04d\nimport %s.T%04d\n' % (
        'ExtSound' if ent.ext else 'Entry', modprefix, index, modprefix, index)]
    out.append('\n/-! The inequality of the entry `%s` for its programs (written by `certgen/ineqgen.py`). -/\n\n' % ent.pid)
    out.append('namespace %s.P%04d\n\nopen Kepler.Nonlinear\n\n' % (modprefix, index))
    out.append('/-- The disjuncts of the entry: whether the inequality is strict, and the instructions. -/\n')
    out.append('def progs : List (Bool × List %s) := [%s]\n\n' % ('XInstr' if ent.ext else 'Instr', ', '.join(
        '(%s, prog%d)' % (lean_bool(strict), d) for d, (strict, _) in enumerate(ent.progs))))
    out.append('theorem progs_consts : (progs.all fun sp => %sprogConstOK consts sp.2) = true := by decide +kernel\n\n' % X)
    # the parts of the tree have the names c0, c1, ... in this namespace, so the context is named in full
    C6 = '_root_.Kepler.Nonlinear.c6 _root_.Kepler.Nonlinear.par6'
    out.append('theorem fs_eq : fs = progs.map fun sp => leafK %s sp.1 (%srunEv sp.2) := by\n' % (C6, X))
    out.append('  show [%s] = _\n' % ', '.join('leafK %s %s ev%d' % (C6, lean_bool(strict), d) for d, (strict, _) in enumerate(ent.progs)))
    out.append('  rw [%s]\n  rfl\n\n' % ', '.join('ev%d_eq' % d for d in range(nd)))
    out.append('/-- **The inequality of the entry**: at every point of the box the value of some disjunct is negative (not\n'
               'positive, if the disjunct is not strict), for every assignment `η` of the named numbers within their balls. -/\n')
    out.append(('theorem sound (η : ℕ → ℝ) (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) :\n'
               '    ∀ x : ℕ → ℝ, box.mem x → ∃ (d : ℕ) (sp : Bool × List @I@), progs[d]? = some sp ∧\n'
               '      (if sp.1 = true then @X@progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0\n'
               '        else @X@progVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0) :=\n'
               '  @X@entry_sound consts_ok hη progs_consts (by rw [← fs_eq]; exact checked)\n\n').replace(
                   '@I@', 'XInstr' if ent.ext else 'Instr').replace('@X@', X))
    out.append('end %s.P%04d\n' % (modprefix, index))
    write_if_changed(os.path.join(outdir, 'S%04d.lean' % index), ''.join(out))
    return len(parts), names, sum(p[2] for p in parts)

if __name__ == '__main__':
    main()
