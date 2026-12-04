#!/usr/bin/env python3
"""selftest.py [FIRST LAST] -- numerical test of the generator (not a proof): for every entry and every disjunct
the value of the program written by `ineqgen.py` is compared, at random points of the box, with the value of the
expression that `ineqfront.py` builds from the text of the entry (40 digits).  A difference means that the
instructions do not compute the expression of the list."""
import sys, os, random
from decimal import Decimal as D, getcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ineqgen as G
F = G.F
PREC = 45
getcontext().prec = PREC
HM = D('1.23175442209030439035')
def atan(x):
    getcontext().prec = PREC
    r = F._atan_dec(abs(x), PREC) if x != 0 else D(0)
    getcontext().prec = PREC
    return r if x >= 0 else -r
PI = F._pi_dec(PREC); getcontext().prec = PREC

def eval_e(e, x, memo):
    k = id(e)
    if k in memo: return memo[k]
    op = e.op
    if op == 'c':
        lo, hi = e.val
        v = D(lo.numerator) / D(lo.denominator) if lo == hi else HM
    elif op == 'pi': v = PI
    elif op == 'v': v = x[e.val]
    else:
        a = [eval_e(t, x, memo) for t in e.args]
        if op == '+': v = a[0] + a[1]
        elif op == '-': v = a[0] - a[1]
        elif op == '*': v = a[0] * a[1]
        elif op == '/': v = a[0] / a[1]
        elif op == 'n': v = -a[0]
        elif op == 'q': v = a[0] * a[0]
        elif op == 'p': v = a[0] ** e.val
        elif op == 's': v = a[0].sqrt()
        elif op == 't': v = atan(a[0])
        else: raise G.Unsupported(op)
    memo[k] = v
    return v

def eval_c(ce):
    k = ce[0]
    if k == 'rat': return (-1 if ce[1] else 1) * D(ce[2]) / D(ce[3])
    if k == 'pi': return PI
    if k == 'atom': return (-1 if ce[1] else 1) * HM
    if k == 'neg': return -eval_c(ce[1])
    if k == 'sqrt': return eval_c(ce[1]).sqrt()
    if k == 'atan': return atan(eval_c(ce[1]))
    a, b = eval_c(ce[1]), eval_c(ce[2])
    return {'add': a + b, 'sub': a - b, 'mul': a * b, 'div': a / b}[k]

def eval_prog(ins, consts, x):
    reg = list(x)
    for t in ins:
        op = t[0]
        if op == 'cst': v = consts[t[1]]
        elif op == 'addK': v = reg[t[5]] + consts[t[1]]
        elif op == 'mulK': v = reg[t[5]] * consts[t[1]]
        elif op == 'add': v = reg[t[1]] + reg[t[2]]
        elif op == 'sub': v = reg[t[1]] - reg[t[2]]
        elif op == 'mul': v = reg[t[1]] * reg[t[2]]
        elif op == 'div': v = reg[t[1]] / reg[t[2]]
        elif op == 'neg': v = -reg[t[1]]
        elif op == 'sq': v = reg[t[1]] * reg[t[1]]
        elif op == 'inv': v = 1 / reg[t[1]]
        elif op == 'sqrt': v = reg[t[1]].sqrt()
        elif op == 'atan': v = atan(reg[t[1]])
        reg.append(v)
    return reg[-1]

class Entry2(G.Entry):
    """keeps the expressions of the disjuncts"""
    def program(self, root):
        if not hasattr(self, 'roots'): self.roots = []
        self.roots.append(root)
        return G.Entry.program(self, root)

def main():
    rows = G.load_table()
    first = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    last = int(sys.argv[2]) if len(sys.argv) > 2 else len(rows) - 1
    random.seed(1)
    worst = D(0); n = 0; bad = 0; skipped = 0; undefined = 0
    for index in range(first, last + 1):
        pid, _, base, body = rows[index]
        try: ent = Entry2(pid, base, body)
        except G.Unsupported: skipped += 1; continue
        consts = [eval_c(c[0]) for c in ent.consts]
        # the ball of every constant contains the value of its closed expression
        for (ce, ng, mag, dq), v in zip(ent.consts, consts):
            centre = (-1 if ng else 1) * D(mag) / D(2 ** 44)
            if abs(v - centre) > D(dq) / D(2 ** 44): bad += 1; print('constant outside its ball', index, ce)
        for d, (strict, ins) in enumerate(ent.progs):
            for _ in range(3):
                x = [D(random.randint(lo, hi)) / D(2 ** 44) for lo, hi in ent.box]
                try:
                    a = eval_e(ent.roots[d], x, {}); b = eval_prog(ins, consts, x)
                except Exception:
                    undefined += 1; continue
                n += 1
                err = abs(a - b) / (1 + abs(a))
                if err > worst: worst = err
                if err > D('1e-30'): bad += 1; print('difference', index, d, a, b)
    print('entries %d..%d: %d comparisons, %d skipped entries (matan, sin, cos), %d points where an expression is undefined, largest relative difference %.3g, failures %d' % (
        first, last, n, skipped, undefined, float(worst), bad))

if __name__ == '__main__':
    main()
