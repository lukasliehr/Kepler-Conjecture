#!/usr/bin/env python3
"""tamegen.py -- (C2) the classification of the tame plane graphs for the Lean checker.

  tamegen.py data OUTDIR                 Kepler/Tame/Archive.lean (the graphs of the list as numbers) and
                                         Kepler/Tame/Data.lean (the tables of gains and of candidates)
  tamegen.py count M [DEPTH]             the numbers of graphs of the search of the series M (3..6), and the
                                         numbers of the graphs at the depth DEPTH
  tamegen.py units M DEPTH OUT           the graphs at the depth DEPTH of the series M (the roots of the units)
  tamegen.py certs M DEPTH OUTDIR W N    the modules of the units with index = W mod N
  tamegen.py top M DEPTH OUTDIR          the module of the tree above the units
  tamegen.py all OUTDIR                  Gen/All.lean: the last modules of the four series
  tamegen.py link OUTDIR                 Gen/Link*.lean: the graphs of the linear programs are those of the list
  tamegen.py linkok OUTDIR               Gen/LinkOK*.lean: with Gen/Link*.lean, the graphs also pass
                                         `Kepler.Glue.listOK` (the bounds that `Kepler.realizes_of_final` needs)
  tamegen.py selftest                    tests of the canonical form and of the dual solutions

The search is the generation of Nipkow, Bauer and Schultz as in `Certificates/TameGraphs/src/tamegen.c`, with the
choice of the vertex and the bounds of `explore/lean_feasibility/tame/tame_ref.py` (without the normalization
of the seed): the first shortest nonfinal face is filled at its first vertex with the most faces; a graph is
dropped if a vertex has no admissible completion (tag K) or if a set of vertices has gains that reach the
target (tag B); a size is skipped if this holds with d(n) added (tag Z).  This script runs the search and writes
down what it finds; the kernel repeats the generation and checks every tag (`Kepler/Tame/Check.lean`).
"""
import sys, os, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get('KEPLER_REPO', os.path.dirname(os.path.dirname(HERE)))
LPDIR = os.path.join(REPO, 'Certificates', 'LinearPrograms')
ARCHIVE = os.path.join(REPO, 'Certificates', 'TameGraphs', 'data', 'string_archive_flyspeck.txt')

D4 = {3: 0, 4: 2058, 5: 4819, 6: 7120}
TGT = 15410
A501 = 6295
BT = [[TGT, TGT, TGT, 6177, 9696], [TGT, TGT, 6557, 6176, TGT], [TGT, 7967, 4116, 12846, TGT],
      [TGT, 3106, 8165, TGT, TGT], [3466, 3655, TGT, TGT, TGT], [395, 11354, TGT, TGT, TGT],
      [6854, TGT, TGT, TGT, TGT], [14493, TGT, TGT, TGT, TGT]]
BAD = 0xFFFF
MAXNV = 15

def tame_b(p, q):
    return BT[p][q] if 0 <= p <= 7 and 0 <= q <= 4 else TGT

def gain_value(M, p, q, r, nf):
    """the least weight of the admissible completions of a vertex above the weights d of its final faces"""
    best = -1
    for P in range(p, 8):
        for Q in range(q, 8 - P):
            for R in range(r, 8 - P - Q):
                deg = P + Q + R
                if deg < 3 or deg < p + q + r + nf: continue
                if nf == 0 and (P, Q, R) != (p, q, r): continue
                if M < 4 and Q > 0: continue
                if M < 5 and R > 0: continue
                if R == 0:
                    b = tame_b(P, Q)
                    if b >= TGT: continue
                    g = b - q * D4[4]
                elif deg >= 6:
                    if (P, Q, R) != (5, 0, 1): continue
                    g = A501 + (D4[5] if r == 0 else 0)
                else:
                    g = (Q - q) * D4[4] + (R - r) * D4[5]
                if g < 0: g = 0
                if best < 0 or g < best: best = g
    return BAD if best < 0 else best

def gain_table(M):
    """16 bits for the index p + 8 q + 64 r + 512 nf"""
    t = 0
    for idx in range(4096):
        p, q, r, nf = idx & 7, (idx >> 3) & 7, (idx >> 6) & 7, (idx >> 9) & 7
        t |= gain_value(M, p, q, r, nf) << (16 * idx)
    return t

def cand_table(L, n):
    """the candidates for a face of length n in a nonfinal face of length L: n - 2 items of 4 bits each;
    0 is a new vertex, o an old vertex at the offset o (1 <= o <= L - 2, increasing)"""
    out = []
    def rec(t, last, desc):
        if t == n - 2:
            out.append(desc); return
        rec(t + 1, last, desc)
        for o in range(last + 1, L - 1):
            rec(t + 1, o, desc | (o << (4 * t)))
    rec(0, 0, 0)
    return out

def unit(n):
    return 1 if n == 3 else (8 if n == 4 else 64)

# ---------------------------------------------------------------------------------------------- the search
# state = (nv, base, VS, GV, ADJ, VF, FF, nfin, NF) as in tame_ref.py:
#   VS  16 bits per vertex: p, q, r, nf (3 bits each) and the number of faces (4 bits)
#   GV  24 bits per vertex: the gain;  ADJ 16 bits per vertex: the neighbours
#   VF  32 bits per vertex: the final faces at the vertex
#   FF  32 bits per final face: its length (4 bits) and its vertices (4 bits each)
#   NF  the nonfinal faces: length (5 bits) and vertices (4 bits each)

class Search:
    def __init__(self, M):
        self.M = M
        self.GAIN = gain_table(M)
        self.TAB = {(L, n): cand_table(L, n) for L in range(3, MAXNV + 1) for n in range(3, M + 1)}

    def gain(self, slot):
        return (self.GAIN >> (16 * (slot & 0xFFF))) & 0xFFFF

    def seed(self):
        M = self.M
        slot = unit(M) + 512 + 2 * 4096
        g = self.gain(slot)
        assert g != BAD
        VS = GV = ADJ = VF = 0
        for i in range(M):
            VS |= slot << (16 * i); GV |= g << (24 * i); VF |= 1 << (32 * i)
            j = (i + 1) % M
            ADJ |= (1 << (16 * i + j)) | (1 << (16 * j + i))
        fin = M
        for i in range(M): fin |= i << (4 + 4 * i)
        nf = M
        for i in range(M): nf |= (M - 1 - i) << (5 + 4 * i)
        return (M, D4[M], VS, GV, ADJ, VF, fin, 1, (nf,))

    def pack(self, nv, GV, VS, VF, need, excl):
        """a set of vertices (as a set of bits) with gains of at least `need`, or None"""
        if need <= 0: return 0
        def go(v, acc, used, haveinc, S):
            if acc >= need: return S
            if v == nv: return None
            if acc + (GV >> (24 * v)) % 0xFFFFFF < need: return None
            g = (GV >> (24 * v)) & 0xFFFFFF
            if g == 0 or (excl >> v) & 1: return go(v + 1, acc, used, haveinc, S)
            inc = ((VS >> (16 * v + 9)) & 7) != 0
            m = (VF >> (32 * v)) & 0xFFFFFFFF
            if (m & used) == 0 and not (inc and haveinc):
                r = go(v + 1, acc + g, used | m, haveinc or inc, S | (1 << v))
                if r is not None: return r
            return go(v + 1, acc, used, haveinc, S)
        return go(0, 0, 0, False, 0)

    def cand(self, st, rest, F, L, n, desc):
        """('ok', child), ('K', v, child), ('B', S, child) or None (the candidate is not valid)"""
        nv, base, VS, GV, ADJ, VF, FF, nfin, _ = st
        y = lambda o: (F >> (4 * o)) & 15
        U = unit(n)
        v0 = y(0)
        dP = U << (16 * v0); dN = 512 << (16 * v0); dA = 0; dVF = 1 << (32 * v0 + nfin)
        fin = v0; flen = 1
        o = 0; kr = 0; runv = 0; K = 0; prev = v0
        newfaces = []
        for t in range(n - 1):
            item = (desc >> (4 * t)) & 15 if t < n - 2 else L - 1
            if item == 0:
                if nv + K + 1 > MAXNV: return None
                w = nv + K
                dP += (U + 512 + 8192) << (16 * w)
                dVF += 1 << (32 * w + nfin)
                dA += (1 << (16 * prev + w)) | (1 << (16 * w + prev))
                fin |= w << (4 * flen); flen += 1
                runv = w | (runv << 4); kr += 1; K += 1; prev = w
            else:
                o2 = item; x = y(o2)
                if not (kr == 0 and o2 == o + 1):
                    if kr == 0 and (ADJ >> (16 * prev + x)) & 1: return None
                    dA += (1 << (16 * prev + x)) | (1 << (16 * x + prev))
                    seg = (F >> (4 * o)) & ((1 << (4 * (o2 - o + 1))) - 1)
                    newfaces.append((kr + o2 - o + 1) | ((runv | (seg << (4 * kr))) << 5))
                    dP += (512 + 4096) << (16 * y(o)); dP += (512 + 4096) << (16 * x)
                dP += U << (16 * x); dN += 512 << (16 * x)
                dVF += 1 << (32 * x + nfin)
                fin |= x << (4 * flen); flen += 1
                o = o2; kr = 0; runv = 0; prev = x
        VS2 = VS + dP - dN
        GV2 = GV
        kill = None
        for i in range(n):
            x = (fin >> (4 * i)) & 15
            slot = (VS2 >> (16 * x)) & 0xFFFF
            g = BAD if (slot >> 12) > 7 else self.gain(slot)
            if g == BAD:
                if kill is None: kill = x
                g = 0
            GV2 = GV2 - (((GV >> (24 * x)) & 0xFFFFFF) << (24 * x)) + (g << (24 * x))
        base2 = base + D4[n]
        nv2 = nv + K
        VF2 = VF + dVF
        child = (nv2, base2, VS2, GV2, ADJ | dA, VF2, FF + ((n | (fin << 4)) << (32 * nfin)), nfin + 1, rest + tuple(newfaces))
        if kill is not None: return ('K', kill, child)
        S = self.pack(nv2, GV2, VS2, VF2, TGT - base2, 0)
        if S is not None: return ('B', S, child)
        return ('ok', child)

    def choose(self, st):
        """the face that is filled (rotated), its length, the other nonfinal faces, its set of vertices"""
        nv, base, VS, GV, ADJ, VF, FF, nfin, NF = st
        bi = 0
        for i in range(1, len(NF)):
            if (NF[i] & 31) < (NF[bi] & 31): bi = i
        f = NF[bi]; rest = NF[:bi] + NF[bi + 1:]
        L = f & 31; W = f >> 5
        pos = 0; bc = -1; ex = 0
        for i in range(L):
            x = (W >> (4 * i)) & 15
            ex |= 1 << x
            c = (VS >> (16 * x + 12)) & 15
            if c > bc: bc = c; pos = i
        F = (W >> (4 * pos)) | ((W & ((1 << (4 * pos)) - 1)) << (4 * (L - pos)))
        return F, L, rest, ex

    def kids(self, st):
        """the events of a graph that is not final, in the order of the certificate:
        ('Z', n, S) or (tag, ..., child) for every valid candidate; `self.size` is the size of the candidate"""
        nv, base, VS, GV, ADJ, VF, FF, nfin, NF = st
        F, L, rest, ex = self.choose(st)
        for n in range(3, self.M + 1):
            if n >= 4:
                S = self.pack(nv, GV, VS, VF, TGT - base - D4[n], ex)
                if S is not None:
                    yield ('Z', n, S); return
            for desc in self.TAB[(L, n)]:
                r = self.cand(st, rest, F, L, n, desc)
                if r is not None:
                    self.size = n
                    yield r

    # -- the tests of Lean (`Check.lean`) on a graph of the search
    def gain_at(self, st, v):
        slot = (st[2] >> (16 * v)) & 0xFFFF
        return BAD if (slot >> 12) > 7 else self.gain(slot)

    def set_gain(self, st, Sset):
        nv, VS, VF = st[0], st[2], st[5]
        acc = 0; used = 0; inc = False
        for v in range(15, -1, -1):
            if not (Sset >> v) & 1: continue
            if v >= nv: return None
            g = self.gain_at(st, v); m = (VF >> (32 * v)) & 0xFFFFFFFF
            if g == BAD or (m & used): return None
            if ((VS >> (16 * v + 9)) & 7) != 0:
                if inc: return None
                inc = True
            acc += g; used |= m
        return acc

    def kill_ok(self, st, v): return v < st[0] and self.gain_at(st, v) == BAD

    def bound_ok(self, st, Sset):
        acc = self.set_gain(st, Sset)
        return acc is not None and TGT <= st[1] + acc

    def skip_ok(self, st, n, Sset, ex):
        acc = self.set_gain(st, Sset)
        return (Sset & ex) == 0 and acc is not None and TGT <= st[1] + D4[n] + acc

    def replay(self, st, words, pos, ld):
        """the walk `explore` of Lean on a certificate: the position after the subtree of st; raises if a test
        fails (the tests of the leaves are those of the generator)"""
        w = words[pos] if pos < len(words) else 0
        kind = w & 15; pay = (w >> 4) & 0xFFFF; pos += 1
        if kind == 1:
            if not self.kill_ok(st, pay): raise ValueError('K fails')
            return pos
        if kind == 2:
            if not self.bound_ok(st, pay): raise ValueError('B fails')
            return pos
        if kind == 4: return pos
        if kind == 5:
            if st[8] or st[0] >= 13: raise ValueError('N fails')
            return pos
        if kind in (6, 7):
            if st[8] or len(ld) < 2: raise ValueError('leaf fails')
            del ld[:2]; return pos
        if kind != 0 or not st[8]: raise ValueError('bad tag %d' % kind)
        F, L, rest, ex = self.choose(st)
        for n in range(3, self.M + 1):
            w = words[pos] if pos < len(words) else 0
            if (w & 15) == 3 and ((w >> 20) & 15) == n:
                if not self.skip_ok(st, n, (w >> 4) & 0xFFFF, ex): raise ValueError('Z fails')
                return pos + 1
            for desc in self.TAB.get((L, n), ()):
                r = self.cand(st, rest, F, L, n, desc)
                if r is not None: pos = self.replay(r[-1], words, pos, ld)
        return pos

    def kids_from(self, st, n0):
        """the valid candidates of the sizes n0, ..., M with their tags (no skip)"""
        F, L, rest, ex = self.choose(st)
        for n in range(n0, self.M + 1):
            for desc in self.TAB[(L, n)]:
                r = self.cand(st, rest, F, L, n, desc)
                if r is not None: yield n, r

def nib(x, n): return [(x >> (4 * i)) & 15 for i in range(n)]

def final_faces(st):
    """the final faces in the order of their creation"""
    FF, nfin = st[6], st[7]
    out = []
    for i in range(nfin):
        w = (FF >> (32 * i)) & 0xFFFFFFFF
        out.append(nib(w >> 4, w & 15))
    return out

def nonfinal_faces(st):
    return [nib(f >> 5, f & 31) for f in st[8]]

def count(M, depth=None):
    """the numbers of the search of the series M; the numbers of graphs at every depth"""
    S = Search(M)
    ctr = {'nodes': 0, 'final': 0, 'K': 0, 'B': 0, 'Z': 0, 'maxdepth': 0}
    hist = {}
    sys.setrecursionlimit(10000)
    def rec(st, d):
        ctr['nodes'] += 1; ctr['maxdepth'] = max(ctr['maxdepth'], d)
        hist[d] = hist.get(d, 0) + 1
        if not st[8]:
            ctr['final'] += 1; return
        for ev in S.kids(st):
            if ev[0] == 'ok': rec(ev[1], d + 1)
            else: ctr[ev[0]] += 1
    rec(S.seed(), 0)
    print('series M=%d:' % M, ctr)
    print('graphs at the depths:', [hist[d] for d in sorted(hist)])

# ---------------------------------------------------------------------------------------------- Lean data
def face_code(vs): return sum(1 << v for v in vs) + 65536 * len(vs)

def lean_face(vs): return '⟨[%s], %d⟩' % (', '.join(map(str, vs)), face_code(vs))

def lean_state(st):
    """the Lean term of a graph (`Kepler.Tame.PG`): the final faces with the last one first"""
    nv, base, VS, GV, ADJ, VF, FF, nfin, NF = st
    cnt = sum(((VS >> (16 * v + 12)) & 15) << (16 * v) for v in range(16))
    return '⟨%d, [%s], [%s], %d, %d, %d⟩' % (
        nv, ', '.join(lean_face(f) for f in reversed(final_faces(st))), ', '.join(lean_face(f) for f in nonfinal_faces(st)),
        ADJ, cnt, base)

def face_key(vs):
    """the key of a face up to rotation: its length and its vertices from its least vertex on"""
    p = vs.index(min(vs))
    r = vs[p:] + vs[:p]
    return len(vs) + 16 * sum(v << (4 * i) for i, v in enumerate(r))

def bt(keys, leaf):
    """a table `BT` for the sorted keys"""
    if len(keys) == 1: return '(.leaf %s)' % leaf(keys[0])
    mid = len(keys) // 2
    return '(.node %d %s %s)' % (keys[mid], bt(keys[:mid], leaf), bt(keys[mid:], leaf))

def load_archive():
    """the graphs of the list in the order of `data/tame_hashes.txt`, with the faces in the order of the initial
    branch of the linear programs"""
    sys.path.insert(0, os.path.join(LPDIR, 'src'))
    import lpbranch as B
    hashes = [l.split()[0] for l in open(os.path.join(LPDIR, 'data', 'tame_hashes.txt')) if l.strip()]
    arch = dict(B.read_archive(ARCHIVE))
    out = []
    for h in hashes:
        br = B.initial_branch(h, arch[h])
        out.append([list(f) for f, k in br.faces])
    return hashes, out

def arch_number(faces):
    nv = 1 + max(v for f in faces for v in f)
    assert sorted({v for f in faces for v in f}) == list(range(nv))
    x = nv | (len(faces) << 8)
    for j, f in enumerate(faces): x |= face_key(f) << (16 + 28 * j)
    return x

def write_data(outdir):
    hashes, graphs = load_archive()
    N = len(graphs)
    w = ['import Kepler.Tame.Basic\n\n/-!\n# (C2) Tame plane graphs: the graphs of the list\n\n'
         'Written by `certgen/tamegen.py data`. The graph with the number `k` (the order of\n'
         '`Certificates/LinearPrograms/data/tame_hashes.txt`) is one number: the number of its vertices (8 bits), the\n'
         'number of its faces (8 bits), and for every face 28 bits: its length (4 bits) and its vertices from its\n'
         'least vertex on (4 bits each). The faces are in the order of the initial branch of the linear programs.\n-/\n\n'
         'set_option maxRecDepth 1000000\n\nnamespace Kepler.Tame\n\nopen Kepler.LP (sel BT)\n\n']
    CH = 128
    nch = (N + CH - 1) // CH
    for c in range(nch):
        ks = list(range(c * CH, min(N, (c + 1) * CH)))
        w.append('noncomputable def archC%d : BT Nat :=\n  %s\n' % (c, bt(ks, lambda k: '0x%x' % arch_number(graphs[k])).replace(
            '.node %d ' % ks[len(ks) // 2], '.node %d ' % ks[len(ks) // 2])[1:-1]))
    w.append('\n/-- The table of the %d graphs of the list: parts of %d graphs. -/\nnoncomputable def archTab : BT (BT Nat) :=\n  %s\n\n' % (
        N, CH, bt(list(range(nch)), lambda c: 'archC%d' % c)[1:-1]))
    w.append('/-- The graph `k` of the list (`0` for `k ≥ %d`). -/\nnoncomputable def arch (k : Nat) : Nat :=\n'
             '  sel (Nat.blt k %d) ((archTab.get (Nat.shiftRight k 7)).get k) 0\n\n'
             '/-- The number of the graphs of the list. -/\ndef archN : Nat := %d\n\nend Kepler.Tame\n' % (N, N, N))
    open(os.path.join(outdir, 'Archive.lean'), 'w').write(''.join(w))
    w = ['import Kepler.Tame.Archive\n\n/-!\n# (C2) Tame plane graphs: tables\n\nWritten by `certgen/tamegen.py data`.\n\n'
         '* `gainT M`: the gains of the vertices for the series with faces of at most `M` vertices: 16 bits for the\n'
         '  index `p + 8 q + 64 r + 512 nf` (the numbers of final triangles, quadrilaterals, larger faces and of\n'
         '  nonfinal faces at the vertex); `65535` marks a vertex without an admissible completion.\n'
         '* `bT`: the bounds `b(p, q)` in units of `10⁻⁴`: 16 bits for the index `8 p + q` (`p ≤ 7`, `q ≤ 4`).\n'
         '* `cands L n`: the candidates of `n` vertices for a nonfinal face of length `L`.\n-/\n\n'
         'set_option maxRecDepth 1000000\n\nnamespace Kepler.Tame\n\nopen Kepler.LP (sel band BT)\n\n']
    for M in (3, 4, 5, 6):
        w.append('def gainT%d : Nat := 0x%x\n' % (M, gain_table(M)))
    w.append('\n/-- The table of the gains of the series `M`. -/\nnoncomputable def gainT (M : Nat) : Nat :=\n'
             '  sel (Nat.ble M 3) gainT3 (sel (Nat.beq M 4) gainT4 (sel (Nat.beq M 5) gainT5 gainT6))\n\n')
    b = 0
    for p in range(8):
        for q in range(5): b |= BT[p][q] << (16 * (8 * p + q))
    w.append('/-- The bounds `b(p, q)`. -/\ndef bT : Nat := 0x%x\n\n' % b)
    keys = [8 * L + n for L in range(3, MAXNV + 1) for n in range(3, 7)]
    w.append('/-- The table of the candidates, with the key `8 L + n`. -/\nnoncomputable def candsTab : BT (List Nat) :=\n  %s\n\n' % bt(
        keys, lambda k: '[%s]' % ', '.join(map(str, cand_table(k // 8, k % 8))))[1:-1])
    w.append('/-- The candidates of `n` vertices for a nonfinal face of length `L`. -/\nnoncomputable def cands (L n : Nat) : List Nat :=\n'
             '  sel (band (Nat.ble 3 L) (band (Nat.ble L 15) (band (Nat.ble 3 n) (Nat.ble n 6))))\n'
             '    (candsTab.get (Nat.add (Nat.mul 8 L) n)) []\n\nend Kepler.Tame\n')
    open(os.path.join(outdir, 'Data.lean'), 'w').write(''.join(w))
    print('archive: %d graphs; candidates: %d' % (N, sum(len(cand_table(k // 8, k % 8)) for k in keys)))

# ---------------------------------------------------------------------------------------------- final graphs
def rotation(faces):
    """nxt[(a, b)] = c: the face with the edge a -> b goes on with b -> c; prv is the inverse at every vertex"""
    nxt = {}
    for f in faces:
        k = len(f)
        for i in range(k): nxt[(f[i], f[(i + 1) % k])] = f[(i + 2) % k]
    prv = {(c, b): a for (a, b), c in nxt.items()}
    return nxt, prv

def code_from(u, v, step):
    """the code of the breadth-first labelling that starts with the dart u -> v and follows the rotation `step`"""
    lab = {u: 0, v: 1}; order = [u, v]; ref = {u: v, v: u}
    code = []
    i = 0
    while i < len(order):
        x = order[i]; i += 1
        r = ref[x]; y = r
        while True:
            if y not in lab:
                lab[y] = len(order); order.append(y); ref[y] = x
            code.append(lab[y])
            y = step[(y, x)]
            if y == r: break
        code.append(99)
    return tuple(code), lab

def canon(faces):
    """the least code over all darts and both orientations, its labelling, and whether it uses the reversed
    orientation"""
    nxt, prv = rotation(faces)
    best = None
    for (a, b) in nxt:
        for flag, step in ((False, nxt), (True, prv)):
            c, lab = code_from(a, b, step)
            if best is None or c < best[0]: best = (c, lab, flag)
    return best

def invariant(faces):
    nv = 1 + max(v for f in faces for v in f)
    t = [[0, 0, 0] for _ in range(nv)]
    for f in faces:
        k = 0 if len(f) == 3 else (1 if len(f) == 4 else 2)
        for v in f: t[v][k] += 1
    return (nv, len(faces), tuple(sorted(tuple(x) for x in t)))

def vertex_types(faces, nv):
    t = [[0, 0, 0] for _ in range(nv)]
    for f in faces:
        k = 0 if len(f) == 3 else (1 if len(f) == 4 else 2)
        for v in f: t[v][k] += 1
    return t

def iso_ok(faces, nv, anum, ph):
    """the test `isoOK` of Lean"""
    if (anum & 255) != nv: return False
    img = 0
    for v in range(nv): img |= 1 << ((ph >> (4 * v)) & 15)
    if img != (1 << nv) - 1: return False
    na = (anum >> 8) & 255
    ks = [(anum >> (16 + 28 * j)) & 0xFFFFFFF for j in range(na)]
    refl = (ph >> 60) & 1
    ms = []
    for f in faces:
        g = [(ph >> (4 * v)) & 15 for v in f]
        if refl: g = g[::-1]
        ms.append(face_key(g))
    return len(ms) == len(ks) and all(m in ks for m in ms) and all(k in ms for k in ks)

def dual_ok(faces, nv, Y, ys):
    """the test `dualOK` of Lean"""
    if Y <= 0: return False
    t = vertex_types(faces, nv)
    ya = [0] * 16; yt = [0] * 16; b = 0
    for v in range(16):
        y = (ys >> (16 * v)) & 0xFFFF
        if y == 0: continue
        if v >= nv: return False
        p, q, r = t[v]
        if r == 0: ya[v] = y; b += y * tame_b(p, q)
        elif (p, q, r) == (5, 0, 1): yt[v] = y; b += y * A501
        else: return False
    tot = 0
    for f in faces:
        c = sum(ya[v] for v in f) + (sum(yt[v] for v in f) if len(f) <= 3 else 0)
        if c > Y: return False
        tot += (Y - c) * D4[len(f)]
    return Y * TGT <= tot + b

def simplex_max(A, c):
    """maximize c.y subject to A y <= 1, y >= 0, exactly (Bland's rule); returns (value, y)"""
    m = len(A); n = len(c)
    T = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(m)] + [Fr(1)] for i, row in enumerate(A)]
    z = [Fr(-x) for x in c] + [Fr(0)] * (m + 1)
    basis = [n + i for i in range(m)]
    while True:
        col = next((j for j in range(n + m) if z[j] < 0), None)
        if col is None: break
        row = None; best = None
        for i in range(m):
            if T[i][col] > 0:
                ratio = T[i][-1] / T[i][col]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[row]): best = ratio; row = i
        if row is None: raise ValueError('unbounded')
        pv = T[row][col]
        T[row] = [x / pv for x in T[row]]
        for i in range(m):
            if i != row and T[i][col] != 0:
                f = T[i][col]; T[i] = [x - f * w for x, w in zip(T[i], T[row])]
        f = z[col]; z = [x - f * w for x, w in zip(z, T[row])]
        basis[row] = col
    y = [Fr(0)] * n
    for i in range(m):
        if basis[i] < n: y[basis[i]] = T[i][-1]
    return z[-1], y

def dual_cert(faces, nv):
    """(Y, ys) for the test `dualOK`, or None if the weight program does not reach the target"""
    t = vertex_types(faces, nv)
    cols = []; e = []
    for v in range(nv):
        p, q, r = t[v]
        if r == 0: fs = [j for j, f in enumerate(faces) if v in f]; b = tame_b(p, q)
        elif (p, q, r) == (5, 0, 1): fs = [j for j, f in enumerate(faces) if v in f and len(f) == 3]; b = A501
        else: continue
        ex = b - sum(D4[len(faces[j])] for j in fs)
        if ex > 0: cols.append((v, fs)); e.append(ex)
    base = sum(D4[len(f)] for f in faces)
    if not cols: return None
    A = [[1 if j in fs else 0 for (v, fs) in cols] for j in range(len(faces))]
    val, y = simplex_max(A, e)
    if base + val < TGT: return None
    Y = 1
    for x in y: Y = Y * x.denominator // math.gcd(Y, x.denominator)
    ys = 0
    for (v, fs), x in zip(cols, y):
        k = int(x * Y); assert k < 65536
        ys |= k << (16 * v)
    assert dual_ok(faces, nv, Y, ys)
    return Y, ys

class Arch:
    """the graphs of the list with their canonical codes"""
    def __init__(self):
        import pickle
        cache = os.path.join(os.environ.get('TAME_CACHE', '/tmp'), 'tame_arch_canon.pickle')
        if os.path.exists(cache):
            self.num, self.byinv, self.bycode = pickle.load(open(cache, 'rb'))
            return
        hashes, graphs = load_archive()
        self.num = [arch_number(g) for g in graphs]
        self.byinv = set(); self.bycode = {}
        for k, g in enumerate(graphs):
            c, lab, flag = canon(g)
            assert c not in self.bycode
            self.bycode[c] = (k, {l: v for v, l in lab.items()}, flag)
            self.byinv.add(invariant(g))
        pickle.dump((self.num, self.byinv, self.bycode), open(cache + '.%d' % os.getpid(), 'wb'))
        os.replace(cache + '.%d' % os.getpid(), cache)
    def find(self, faces, nv):
        """(k, ph) for the test `isoOK`, or None"""
        if invariant(faces) not in self.byinv: return None
        c, lab, flag = canon(faces)
        hit = self.bycode.get(c)
        if hit is None: return None
        k, inv, aflag = hit
        ph = sum(inv[lab[v]] << (4 * v) for v in range(nv)) | (int(flag != aflag) << 60)
        assert iso_ok(faces, nv, self.num[k], ph)
        return k, ph

# ---------------------------------------------------------------------------------------------- certificates
E_, K_, B_, Z_, H_, N_, W_, I_ = range(8)
WSTATE, WTAG, WHOLE, WFEW, WDUAL, WISO = 10, 3, 2, 1, 20, 40      # the weights of the items of a part
BUDGET = int(os.environ.get('TAME_BUDGET', '3000'))               # the weight of a theorem
MODW = int(os.environ.get('TAME_MODW', '200000'))                 # the weight of a module
FUEL = 64

class Frag:
    """a piece of a certificate: the tags, the data of the leaves, the open graphs (name of the theorem, name
    of the graph), the weight, and `amb`: a tag Z of a size >= amb right after this piece would be read by
    the checker as a tag of the last graph of the piece (which looks at the next tag for every size after its
    last candidate), so it must not follow"""
    __slots__ = ('words', 'ld', 'holes', 'w', 'amb')
    def __init__(s, words, ld, holes, w, amb=99): s.words = words; s.ld = ld; s.holes = holes; s.w = w; s.amb = amb

def all_term(names): return ''.join('all_cons %s (' % n for n in names) + 'all_nil' + ')' * len(names)

class Gen:
    def __init__(s, M, out, arch, depth):
        s.M = M; s.S = Search(M); s.out = out; s.arch = arch; s.depth = depth
        s.npart = 0; s.stat = {'states': 0, 'final': 0, 'iso': 0, 'dual': 0, 'few': 0, 'K': 0, 'B': 0, 'Z': 0, 'parts': 0}
        sys.setrecursionlimit(10000)

    def leaf(s, st):
        faces = final_faces(st); nv = st[0]
        s.stat['final'] += 1
        if nv < 13:
            s.stat['few'] += 1; return Frag([N_], [], [], WFEW)
        hit = s.arch.find(faces, nv)
        if hit is not None:
            s.stat['iso'] += 1; return Frag([I_], [hit[0], hit[1]], [], WISO)
        d = dual_cert(faces, nv)
        assert d is not None, ('a final graph that is neither in the list nor excluded', faces)
        s.stat['dual'] += 1; return Frag([W_], [d[0], d[1]], [], WDUAL)

    def close(s, st, fr, name):
        """the theorem of the part `fr` of the graph `st`; returns the name of the theorem"""
        s.stat['parts'] += 1
        rest = list(fr.ld)
        end = s.S.replay(st, fr.words, 0, rest)
        assert end == len(fr.words) and not rest, (name, end, len(fr.words))
        cert = 0
        for i, wd in enumerate(fr.words): cert |= wd << (24 * i)
        txt = 'def b%s : PG :=\n  %s\ntheorem k%s : checkP %d %d b%s 0x%x [%s] [%s] = true := by decide +kernel\n' % (
            name, lean_state(st), name, s.M, FUEL, name, cert, ', '.join(map(str, fr.ld)), ', '.join('b' + h for h in reversed(fr.holes)))
        txt += 'theorem p%s : Explored %d b%s :=\n  explored_of_checkP k%s (%s)\n\n' % (
            name, s.M, name, name, all_term(['p' + h for h in reversed(fr.holes)]))
        s.out.add(txt, fr.w)
        return name

    def walk(s, st, d, unit):
        """the certificate of the subtree of the graph st; `unit`: the prefix of the names of its parts; at the
        depth s.depth of the top tree (unit None) the graphs are left to the units"""
        s.stat['states'] += 1
        if not st[8]: return s.leaf(st)
        subs = []          # (fragment, graph or None)
        last = 2           # the size of the last valid candidate
        endz = False
        extra = 0
        for ev in s.S.kids(st):
            if ev[0] == 'Z':
                n, Sset = ev[1], ev[2]
                if subs and n >= subs[-1][0].amb:
                    # the tag would be misread: every candidate of the sizes from n on gets its own tag
                    s.stat['expanded'] = s.stat.get('expanded', 0) + 1
                    first = True
                    for m, r in s.S.kids_from(st, n):
                        if r[0] == 'K': wd = K_ | (r[1] << 4)
                        elif r[0] == 'B': wd = B_ | (r[1] << 4)
                        else:
                            assert s.S.bound_ok(r[1], Sset)
                            wd = B_ | (Sset << 4)
                        subs.append((Frag([wd], [], [], WTAG if first else 0), None)); first = False; last = m
                    if first: extra = WTAG
                else:
                    s.stat['Z'] += 1; subs.append((Frag([Z_ | (Sset << 4) | (n << 20)], [], [], WTAG), None)); endz = True
                break
            last = s.S.size
            if ev[0] == 'K':
                s.stat['K'] += 1; subs.append((Frag([K_ | (ev[1] << 4)], [], [], WTAG), None))
            elif ev[0] == 'B':
                s.stat['B'] += 1; subs.append((Frag([B_ | (ev[1] << 4)], [], [], WTAG), None))
            else:
                ch = ev[1]
                if unit is None and d + 1 == s.depth:
                    name = s.unit_name(ch)
                    subs.append((Frag([H_], [], [name], WHOLE), None))
                else:
                    subs.append((s.walk(ch, d + 1, unit), ch))
        # a tag Z after this graph is misread from the size last + 1 on, or by the last graph below it
        amb = 99 if endz else min(last + 1, subs[-1][0].amb if subs else 99)
        tot = WSTATE + extra + sum(f.w for f, _ in subs)
        while tot > BUDGET:
            i = max((i for i in range(len(subs)) if subs[i][1] is not None), key=lambda i: subs[i][0].w, default=None)
            if i is None or subs[i][0].w <= WHOLE: break
            f, ch = subs[i]
            name = '%s_%d' % (unit if unit is not None else 'top%d' % s.M, s.npart); s.npart += 1
            s.close(ch, f, name)
            tot -= f.w - WHOLE
            subs[i] = (Frag([H_], [], [name], WHOLE), None)
        words = [E_]; ld = []; holes = []
        for f, _ in subs: words += f.words; ld += f.ld; holes += f.holes
        return Frag(words, ld, holes, tot, amb)

    # -- the units: the graphs at the depth s.depth, in the order of the walk
    def unit_name(s, ch):
        name = 'u%d_%d' % (s.M, s.nunit); s.nunit += 1
        s.units.append((name, ch))
        return name

    def find_units(s):
        """the graphs at the depth s.depth (without certificates)"""
        s.units = []; s.nunit = 0
        def rec(st, d):
            if not st[8]: return
            for ev in s.S.kids(st):
                if ev[0] == 'ok':
                    if d + 1 == s.depth: s.unit_name(ev[1])
                    else: rec(ev[1], d + 1)
        rec(s.S.seed(), 0)
        return s.units

class Writer:
    """modules of theorems; every module imports the previous one of its writer"""
    def __init__(s, outdir, prefix, imports=()):
        s.outdir = outdir; s.prefix = prefix; s.mods = []; s.buf = []; s.w = 0
        s.imports = list(imports)
        os.makedirs(outdir, exist_ok=True)
    def flush(s):
        if not s.buf: return
        name = '%s_%04d' % (s.prefix, len(s.mods))
        imp = 'import Kepler.Tame.Check\n' + ''.join('import Kepler.Tame.Gen.%s\n' % m for m in s.imports)
        if s.mods: imp += 'import Kepler.Tame.Gen.%s\n' % s.mods[-1]      # the modules of a writer form a chain
        txt = imp + '\nset_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace Kepler.Tame.Gen\n\n' + ''.join(s.buf) + 'end Kepler.Tame.Gen\n'
        path = os.path.join(s.outdir, name + '.lean')
        if not (os.path.exists(path) and open(path).read() == txt):
            open(path, 'w').write(txt)
        s.mods.append(name); s.buf = []; s.w = 0
    def add(s, txt, w):
        if s.buf and s.w + w > MODW: s.flush()
        s.buf.append(txt); s.w += w

def write_units(M, depth, outdir, W, N):
    arch = Arch()
    wr = Writer(outdir, 'U%d_%02d' % (M, W))
    g = Gen(M, wr, arch, depth)
    units = g.find_units()
    done = []
    for idx, (name, st) in enumerate(units):
        if idx % N != W: continue
        g.npart = 0
        fr = g.walk(st, depth, name)
        g.close(st, fr, name)
        done.append(name)
    wr.flush()
    with open(os.path.join(outdir, 'index_U%d_%02d.txt' % (M, W)), 'w') as f:
        f.write(' '.join(wr.mods) + '\n' + ' '.join(done) + '\n')
    print('series %d units %d/%d: %d of %d units' % (M, W, N, len(done), len(units)), g.stat, 'modules', len(wr.mods))

def write_top(M, depth, outdir):
    import glob
    mods = []
    for path in sorted(glob.glob(os.path.join(outdir, 'index_U%d_*.txt' % M))):
        mods += open(path).read().split('\n')[0].split()
    wr = Writer(outdir, 'Top%d' % M, imports=mods)
    g = Gen(M, wr, Arch(), depth)
    g.units = []; g.nunit = 0
    seed = g.S.seed()
    fr = g.walk(seed, 0, None)
    end = g.S.replay(seed, fr.words, 0, list(fr.ld))
    assert end == len(fr.words)
    cert = 0
    for i, wd in enumerate(fr.words): cert |= wd << (24 * i)
    txt = '/-- **The series %d**: the walk from the seed. -/\ntheorem seed%d_explored : Explored %d (seed %d) :=\n' % (M, M, M, M)
    txt += '  explored_of_checkP (f := %d) (c := 0x%x) (ld := [%s]) (obls := [%s]) (by decide +kernel)\n    (%s)\n\n' % (
        FUEL, cert, ', '.join(map(str, fr.ld)), ', '.join('b' + h for h in reversed(fr.holes)), all_term(['p' + h for h in reversed(fr.holes)]))
    wr.add(txt, fr.w)
    wr.flush()
    print('series %d top: units %d' % (M, len(g.units)), g.stat, 'modules', wr.mods)

def write_all(outdir):
    """Gen/All.lean: the last module of the tree above the units of every series"""
    import glob
    imps = []
    for M in (3, 4, 5, 6):
        tops = sorted(glob.glob(os.path.join(outdir, 'Top%d_*.lean' % M)))
        imps.append('import Kepler.Tame.Gen.%s\n' % os.path.basename(tops[-1])[:-5])
    open(os.path.join(outdir, 'All.lean'), 'w').write(''.join(imps) + '\n/-! The walks of the four series (written by `certgen/tamegen.py all`): the theorems\n`seed3_explored`, `seed4_explored`, `seed5_explored`, `seed6_explored`. -/\n')
    print('All:', ''.join(imps).split())

def write_link(outdir, nmod=16):
    """Gen/Link<n>.lean: the graph `Kepler.LP.Gen.g<k>` of the linear programs has the number `arch k`, and it is
    checked there; Gen/LinkAll.lean: this for every k below the number of the graphs"""
    hashes = [l.split()[0] for l in open(os.path.join(LPDIR, 'data', 'tame_hashes.txt')) if l.strip()]
    N = len(hashes); CH = 128
    chunks = [(a, min(N, a + CH)) for a in range(0, N, CH)]
    per = (len(chunks) + nmod - 1) // nmod
    names = []
    for m in range(nmod):
        cs = chunks[m * per:(m + 1) * per]
        if not cs: continue
        name = 'Link%02d' % m; names.append((name, cs))
        w = ['import Kepler.Tame.ArchNum\nimport Kepler.LP.Gen.All\n\n/-! The graphs %d to %d of the linear programs have the numbers of the list of `Archive.lean`\n(written by `certgen/tamegen.py link`). -/\n\n'
             'set_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace Kepler.Tame.Gen\n\nopen Kepler.Tame\n\n' % (cs[0][0], cs[-1][1] - 1)]
        for (a, b) in cs:
            for k in range(a, b):
                w.append('theorem link%d : archNum Kepler.LP.Gen.g%d = arch %d := by decide +kernel\n' % (k, k, k))
            w.append('theorem linkc%d : ∀ k, %d ≤ k → k < %d → ∃ g, archNum g = arch k ∧ Kepler.LP.Checked g := by\n  intro k h1 h2\n' % (a, a, b))
            for k in range(a, b - 1):
                w.append('  rcases Nat.lt_or_ge k %d with h | h\n  · have e : k = %d := by omega\n    rw [e]; exact ⟨_, link%d, Kepler.LP.Gen.c%d⟩\n' % (k + 1, k, k, k))
            w.append('  have e : k = %d := by omega\n  rw [e]; exact ⟨_, link%d, Kepler.LP.Gen.c%d⟩\n\n' % (b - 1, b - 1, b - 1))
        w.append('end Kepler.Tame.Gen\n')
        open(os.path.join(outdir, name + '.lean'), 'w').write(''.join(w))
    w = [''.join('import Kepler.Tame.Gen.%s\n' % n for n, _ in names), '\n/-! Every graph of the list of `Archive.lean` is a graph of the linear programs, and it is checked there\n(written by `certgen/tamegen.py link`). -/\n\nnamespace Kepler.Tame.Gen\n\nopen Kepler.Tame\n\n']
    w.append('theorem link_all : ∀ k, k < %d → ∃ g, archNum g = arch k ∧ Kepler.LP.Checked g := by\n  intro k hk\n' % N)
    for (a, b) in chunks[:-1]:
        w.append('  rcases Nat.lt_or_ge k %d with h | h\n  · exact linkc%d k (by omega) h\n' % (b, a))
    a, b = chunks[-1]
    w.append('  exact linkc%d k (by omega) (by omega)\n\nend Kepler.Tame.Gen\n' % a)
    open(os.path.join(outdir, 'LinkAll.lean'), 'w').write(''.join(w))
    print('link: %d graphs, %d chunks, %d modules' % (N, len(chunks), len(names)))

def write_linkok(outdir, nmod=16):
    """Gen/LinkOK<n>.lean: the graph `Kepler.LP.Gen.g<k>` passes `Kepler.Glue.listOK` (every face has at most 6
    nodes, all below 16, and there are fewer than 256 faces: the hypotheses of `Kepler.Glue.iso_arch` on the list
    graph), by evaluation in the kernel; with `link<k>` of Gen/Link<n>.lean (same modules and chunks of 128 graphs as
    `write_link`, which is not changed) and `Kepler.LP.Gen.c<k>`.  Gen/LinkOKAll.lean: `link_all_ok`, the statement
    of `link_all` with `listOK g = true` added, for every k below the number of the graphs"""
    hashes = [l.split()[0] for l in open(os.path.join(LPDIR, 'data', 'tame_hashes.txt')) if l.strip()]
    N = len(hashes); CH = 128
    chunks = [(a, min(N, a + CH)) for a in range(0, N, CH)]
    per = (len(chunks) + nmod - 1) // nmod
    stmt = '∃ g, archNum g = arch k ∧ Kepler.LP.Checked g ∧ Kepler.Glue.listOK g = true'
    names = []
    for m in range(nmod):
        cs = chunks[m * per:(m + 1) * per]
        if not cs: continue
        name = 'LinkOK%02d' % m; names.append((name, cs))
        w = ['import Kepler.Tame.Gen.Link%02d\nimport Kepler.Analytic.Final.GlueKey\n\n/-! The graphs %d to %d of the linear programs pass the test `Kepler.Glue.listOK` (at most `6` nodes below `16`\nin every face, fewer than `256` faces), and with `Link%02d.lean` they are the graphs of the list of `Archive.lean`\n(written by `certgen/tamegen.py linkok`). -/\n\n'
             'set_option maxRecDepth 100000\nset_option Elab.async false\n\nnamespace Kepler.Tame.Gen\n\nopen Kepler.Tame\n\n' % (m, cs[0][0], cs[-1][1] - 1, m)]
        for (a, b) in cs:
            for k in range(a, b):
                w.append('theorem lok%d : Kepler.Glue.listOK Kepler.LP.Gen.g%d = true := by decide +kernel\n' % (k, k))
            w.append('theorem linkokc%d : ∀ k, %d ≤ k → k < %d → %s := by\n  intro k h1 h2\n' % (a, a, b, stmt))
            for k in range(a, b - 1):
                w.append('  rcases Nat.lt_or_ge k %d with h | h\n  · have e : k = %d := by omega\n    rw [e]; exact ⟨_, link%d, Kepler.LP.Gen.c%d, lok%d⟩\n' % (k + 1, k, k, k, k))
            w.append('  have e : k = %d := by omega\n  rw [e]; exact ⟨_, link%d, Kepler.LP.Gen.c%d, lok%d⟩\n\n' % (b - 1, b - 1, b - 1, b - 1))
        w.append('end Kepler.Tame.Gen\n')
        open(os.path.join(outdir, name + '.lean'), 'w').write(''.join(w))
    w = [''.join('import Kepler.Tame.Gen.%s\n' % n for n, _ in names), '\n/-! Every graph of the list of `Archive.lean` is a graph of the linear programs that is checked there and passes\nthe test `Kepler.Glue.listOK` (written by `certgen/tamegen.py linkok`). -/\n\nnamespace Kepler.Tame.Gen\n\nopen Kepler.Tame\n\n']
    w.append('theorem link_all_ok : ∀ k, k < %d → %s := by\n  intro k hk\n' % (N, stmt))
    for (a, b) in chunks[:-1]:
        w.append('  rcases Nat.lt_or_ge k %d with h | h\n  · exact linkokc%d k (by omega) h\n' % (b, a))
    a, b = chunks[-1]
    w.append('  exact linkokc%d k (by omega) (by omega)\n\nend Kepler.Tame.Gen\n' % a)
    open(os.path.join(outdir, 'LinkOKAll.lean'), 'w').write(''.join(w))
    print('linkok: %d graphs, %d chunks, %d modules' % (N, len(chunks), len(names)))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'data': write_data(sys.argv[2])
    elif cmd == 'count': count(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else None)
    elif cmd == 'certs': write_units(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6]))
    elif cmd == 'top': write_top(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif cmd == 'all': write_all(sys.argv[2])
    elif cmd == 'link': write_link(sys.argv[2])
    elif cmd == 'linkok': write_linkok(sys.argv[2])
    else: raise SystemExit(__doc__)
