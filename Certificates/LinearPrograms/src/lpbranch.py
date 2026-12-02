"""lpbranch.py -- the part of the LP verification that the checker relies on, besides lpmodel.py:
reading the archive, the initial branch of a graph, the case splits, the propagation of
deductions, and the exact check of a Farkas certificate.

A branch (lpmodel.Branch) records, for one tame graph, the kinds of its faces and the ranges known
for some node heights |v| (= y), edge lengths and triangle perimeters.  Each split rule replaces a
branch by children whose union covers it:
  F        the first face with more than 3 vertices of kind 'std' is replaced by the cases of
           Section 9 (quadrilateral: 5 cases, pentagon: 11, hexagon: 7);
  T a,b,c  the standard triangle (a,b,c): perimeter >= 6.25 ('big') or <= 6.25 ('small');
  N v      y_v <= 2.18 or y_v >= 2.18;
  M v      for y_v >= 2.18:  y_v <= 2.36 or y_v >= 2.36;
  E a,b    the edge ab has length <= 2.25 or >= 2.25.
"""
from fractions import Fraction as Fr
import lpmodel as M

def read_archive(path):
    """Flyspeck string archive: lines '"hash nf k v1 .. vk ..."'; returns [(hash, faces)]"""
    out = []
    for line in open(path):
        if not line.startswith('"'): continue
        t = line.strip().strip('",').split()
        h = t[0]; nf = int(t[1]); k = 2; faces = []
        for _ in range(nf):
            n = int(t[k]); faces.append(tuple(int(x) for x in t[k + 1:k + 1 + n])); k += 1 + n
        out.append((h, faces))
    return out

def initial_branch(h, faces):
    """faces ordered as in Flyspeck's lpproc: hexagons, quadrilaterals, pentagons, triangles"""
    fl = [v for f in faces for v in f]
    cnt = {v: fl.count(v) for v in set(fl)}
    def key(f): return -max(cnt[v] for v in f)
    out = []
    for size in (6, 4, 5, 3):
        out += sorted([f for f in faces if len(f) == size], key=key)
    return M.Branch(h, out)

# ---------------------------------------------------------------- face cases (lpproc.ml)
def rotl(xs, i): return list(xs[i:]) + list(xs[:i])
def split_flatq(xs, i):
    """cut off the triangle (x_{i+1}, x_{i+2}, x_i) along the diagonal x_i x_{i+2}"""
    y = rotl(xs, i); y1, y2, y3 = y[0], y[1], y[2]; ys = y[3:]
    flat = (y2, y3, y1)
    rest = [y1, y3] + ys
    rest = [rest[-1]] + rest[:-1]
    return flat, tuple(rest)
def asplit_pent(xs, i):
    y1, y2, y3, y4, y5 = rotl(xs, i)
    return (y2, y3, y1), (y3, y5, y1), (y4, y5, y3)

def face_children(br, idx):
    f, k = br.faces[idx]
    n = len(f)
    def rep(pieces):
        b = br.copy(); b.faces = br.faces[:idx] + pieces + br.faces[idx + 1:]; return b
    if n == 4:
        out = [rep([(p, 'ff') for p in split_flatq(f, i)]) for i in (0, 1)]
        out += [rep([(p, 'sf') for p in split_flatq(f, i)]) for i in (0, 1)]
        out.append(rep([(f, 'diag3')]))
        return out
    if n == 5:
        out = [rep([(f, 'flat_free')])]
        for i in range(5):
            a, b = split_flatq(f, i); out.append(rep([(a, 'ff'), (b, 'apex4')]))
        for i in range(5):
            a, b, c = asplit_pent(f, i); out.append(rep([(a, 'ff'), (b, 'af'), (c, 'ff')]))
        return out
    if n == 6:
        out = [rep([(f, 'flat_free')])]
        for i in range(6):
            a, b = split_flatq(f, i); out.append(rep([(a, 'ff'), (b, 'apex5')]))
        return out
    return None

def std_triangles(br): return [M.rot_norm(f) for f, k in br.faces if k == 'std' and len(f) == 3]
def nodes_of(br): return sorted({v for f, k in br.faces for v in f})
def edges_of(br): return sorted({(min(f[t], f[(t + 1) % len(f)]), max(f[t], f[(t + 1) % len(f)]))
                                 for f, k in br.faces for t in range(len(f))})

def apply_split(br, rule):
    """the children of br under rule (a string), or None if the rule is not applicable"""
    t = rule.split()
    if t[0] == 'F' and len(t) == 1:
        for idx, (f, k) in enumerate(br.faces):
            if k == 'std' and len(f) > 3: return face_children(br, idx)
        return None
    if len(t) != 2: return None
    a = tuple(int(x) for x in t[1].split(','))
    if t[0] == 'T' and len(a) == 3 and a in std_triangles(br):
        b1 = br.copy(); b1.std3_big.add(a); b2 = br.copy(); b2.std3_small.add(a); return [b1, b2]
    if t[0] == 'N' and len(a) == 1 and a[0] in nodes_of(br):
        b1 = br.copy(); b1.node['200_218'].add(a[0]); b2 = br.copy(); b2.node['218_252'].add(a[0]); return [b1, b2]
    if t[0] == 'M' and len(a) == 1 and a[0] in br.node['218_252']:
        b1 = br.copy(); b1.node['218_236'].add(a[0]); b2 = br.copy(); b2.node['236_252'].add(a[0]); return [b1, b2]
    if t[0] == 'E' and len(a) == 2 and a in edges_of(br):
        b1 = br.copy(); b1.edge['200_225'].add(a); b2 = br.copy(); b2.edge['225_252'].add(a); return [b1, b2]
    return None

def propagate(br):
    """returns a copy of br with valid deductions added, or None if br is contradictory:
    a small triangle (perimeter <= 6.25, edges >= 2) has all edges <= 2.25; a triangle with an edge
    >= 2.25 is big; for 13 nodes, sum (y_v - 2) <= 0.52 (row 'main')."""
    br = br.copy()
    small_edges = set()
    for t in br.std3_small:
        for k in range(3): a, b = t[k], t[(k + 1) % 3]; small_edges.add((min(a, b), max(a, b)))
    long_e = set(br.edge['225_252'])
    if small_edges & long_e or set(br.edge['200_225']) & long_e: return None
    br.edge['200_225'] |= small_edges
    for f, k in br.faces:
        if k == 'std' and len(f) == 3:
            es = {(min(f[t], f[(t + 1) % 3]), max(f[t], f[(t + 1) % 3])) for t in range(3)}
            if es & long_e:
                t = M.rot_norm(f)
                if t in br.std3_small: return None
                br.std3_big.add(t)
    nodes = nodes_of(br)
    if len(nodes) == 13:
        high = br.node['236_252']; mid = br.node['218_236']
        highish = br.node['218_252'] - mid - high
        if 36 * len(high) + 18 * (len(mid) + len(highish)) > 52: return None
        if high or len(mid) + len(highish) >= 2:
            for v in nodes:
                if v not in br.node['218_252'] and v not in br.node['200_218']: br.node['200_218'].add(v)
            for v in highish: br.node['218_236'].add(v)
    return br

def check_leaf(bounds, rows, y):
    """y: {row index: positive integer}.  True iff  max over the box of (sum y_i a_i).x < sum y_i b_i,
    which shows that the rows  a_i.x >= b_i  have no common solution in the box."""
    z = {}; rhs = Fr(0)
    for i, yi in y.items():
        if yi <= 0 or not (0 <= i < len(rows)): return False
        coef, b, name = rows[i]
        rhs += yi * b
        for v, a in coef.items(): z[v] = z.get(v, 0) + yi * a
    box = Fr(0)
    for v, zv in z.items():
        if zv == 0: continue
        lo, hi = bounds[v]
        box += max(zv * lo, zv * hi)
    return box < rhs
