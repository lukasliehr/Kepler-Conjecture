#!/usr/bin/env python3
"""lpdriver.py -- search for the certificate of one tame graph: a tree of case splits
(lpbranch.apply_split) whose leaves are either contradictory by propagation ('X') or have
infeasible linear programs, with Farkas multipliers ('L').  The multipliers are found by the
floating point simplex lpsolve and kept only if lpbranch.check_leaf accepts them exactly.

Certificate of a graph, in preorder:
    G <hash>
    S <rule>                 split; followed by the certificates of the children, in order
    L <i>:<y> <i>:<y> ...    leaf: integer multipliers y of the rows i of lpmodel.build
    X                        leaf: propagate() finds a contradiction
"""
import os, subprocess, math
import lpmodel as M, lpbranch as B

SOLVER = os.environ.get('LPSOLVE', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'work', 'lpsolve'))

def solve(bounds, rows):
    """('INF', y) with y aligned with rows, or ('FEAS', x) with x a dict of variable values"""
    order = sorted(range(len(rows)), key=lambda k: 0 if rows[k][2] == 'main' else 1)
    vars_ = sorted(bounds); idx = {v: k for k, v in enumerate(vars_)}
    lines = ['%d %d' % (len(rows), len(vars_))]
    for v in vars_:
        lo, hi = bounds[v]; lines.append('%.17g %.17g' % (float(lo), float(hi)))
    for k in order:
        coef, rhs, name = rows[k]
        items = [(idx[v], a) for v, a in coef.items()]
        lines.append('%.17g %d %s' % (float(rhs), len(items), ' '.join('%d %.17g' % (j, float(a)) for j, a in items)))
    out = subprocess.run([SOLVER], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split('\n')
    if out and out[0].startswith('INF'):
        ys = [float(t) for t in out[1:1 + len(rows)]]
        y = [0.0] * len(rows)
        for pos, k in enumerate(order): y[k] = ys[pos]
        return 'INF', y
    if out and out[0].startswith('FEAS'):
        return 'FEAS', dict(zip(vars_, [float(t) for t in out[1:1 + len(vars_)]]))
    return 'ERR', None

def certify(bounds, rows, y):
    """integer multipliers accepted by check_leaf, trying few digits first; or None"""
    mx = max(y)
    if not mx > 0: return None
    for digits in (6, 9, 12):
        yi = {i: round(v / mx * 10 ** digits) for i, v in enumerate(y)}
        yi = {i: v for i, v in yi.items() if v > 0}
        if B.check_leaf(bounds, rows, yi): return yi
    return None

def dih_y(y1, y2, y3, y4, y5, y6):
    """dihedral angle along edge 1 (float; used only to choose splits)"""
    x1, x2, x3, x4, x5, x6 = [t * t for t in (y1, y2, y3, y4, y5, y6)]
    d = (x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
         - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6)
    d4 = -x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)
    return math.pi / 2 - math.atan2(d4, math.sqrt(max(4 * x1 * d, 0.0)))

def undecided_rule(br, f):
    """a split rule refining the data of the standard triangle f, or None"""
    t = M.rot_norm(f)
    if t not in br.std3_big and t not in br.std3_small: return 'T %d,%d,%d' % t
    for v in f:
        if v not in br.node['200_218'] and v not in br.node['218_252']: return 'N %d' % v
    for v in f:
        if v in br.node['218_252'] and v not in br.node['218_236'] and v not in br.node['236_252']: return 'M %d' % v
    for q in range(3):
        e = (min(f[q], f[(q + 1) % 3]), max(f[q], f[(q + 1) % 3]))
        if e not in br.edge['200_225'] and e not in br.edge['225_252']: return 'E %d,%d' % e
    return None

def choose_rule(br, x):
    """F while faces with more than 3 vertices are unsplit; then refine the triangle whose LP angle
    deviates most from the dihedral angle computed from the LP edge lengths; then anything left"""
    if any(k == 'std' and len(f) > 3 for f, k in br.faces): return 'F'
    best = None
    if x is not None:
        for j, (f, k) in enumerate(br.faces):
            if k != 'std' or len(f) != 3: continue
            r = undecided_rule(br, f)
            if r is None: continue
            w = {'T': 1.0, 'N': 0.7, 'M': 0.49, 'E': 0.3}[r[0]]
            for q in range(3):
                i, i2, i3 = f[q], f[(q + 1) % 3], f[(q + 2) % 3]
                e = lambda a, b: x.get('ye_%d_%d' % (min(a, b), max(a, b)), 2.0)
                try: d = dih_y(x['yn_%d' % i], x['yn_%d' % i2], x['yn_%d' % i3], e(i2, i3), e(i3, i), e(i, i2))
                except (KeyError, ValueError): d = 0.0
                score = w * abs(x.get('az_%d_%d' % (i, j), 0.0) - d)
                if best is None or score > best[0]: best = (score, r)
    if best is not None: return best[1]
    for f, k in br.faces:
        if k == 'std' and len(f) == 3:
            r = undecided_rule(br, f)
            if r is not None: return r
    for v in B.nodes_of(br):
        if v not in br.node['200_218'] and v not in br.node['218_252']: return 'N %d' % v
    for f, k in br.faces:
        if k in ('std', 'flat_free', 'diag3'):
            for q in range(len(f)):
                e = (min(f[q], f[(q + 1) % len(f)]), max(f[q], f[(q + 1) % len(f)]))
                if e not in br.edge['200_225'] and e not in br.edge['225_252']: return 'E %d,%d' % e
    for v in B.nodes_of(br):
        if v in br.node['218_252'] and v not in br.node['218_236'] and v not in br.node['236_252']: return 'M %d' % v
    return None

def run_graph(h, faces, body, maxlps=100000, crossdiag=False):
    """returns (certificate lines or None, number of LPs)"""
    lines = ['G ' + h + (' crossdiag' if crossdiag else '')]; count = [0]
    def node(br):
        br = B.propagate(br)
        if br is None: lines.append('X'); return True
        bounds, rows = M.build(br, body, crossdiag)
        count[0] += 1
        status, data = solve(bounds, rows)
        if status == 'INF':
            y = certify(bounds, rows, data)
            if y is not None:
                lines.append('L ' + ' '.join('%d:%d' % (i, v) for i, v in sorted(y.items()))); return True
            data = None
        if count[0] > maxlps: return False
        rule = choose_rule(br, data if status == 'FEAS' else None)
        kids = B.apply_split(br, rule) if rule else None
        if kids is None: return False
        lines.append('S ' + rule)
        return all(node(k) for k in kids)
    ok = node(B.initial_branch(h, faces))
    return (lines if ok else None), count[0]
