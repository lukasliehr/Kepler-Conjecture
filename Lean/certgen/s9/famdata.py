"""famdata.py -- the inequality families of the linear programs (Kepler/LP/Data.lean) with the entries of the list
that justify them (Kepler/Ineq/Statements.lean, INDEX.md) and the classification of lpfamcheck.py
(direct / reflected / with a further disjunct).  Used by famgen.py."""
import re, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
ROOT = os.path.dirname(LEAN)
K = os.path.join(LEAN, 'Kepler')

def load():
    data = open(os.path.join(K, 'LP', 'Data.lean')).read()
    idx = {}
    for line in open(os.path.join(K, 'Ineq', 'INDEX.md')):
        m = re.match(r'\| (\d+) \| `([^`]*)` \|', line)
        if m and m.group(2) not in idx:
            idx[m.group(2)] = int(m.group(1))
    stm = open(os.path.join(K, 'Ineq', 'Statements.lean')).read()
    ent = {}
    for m in re.finditer(r'def Entry(\d+) : Prop :=\n(.*?)\n\n', stm, re.S):
        ent[int(m.group(1))] = m.group(2)
    chk = open(os.path.join(ROOT, 'Certificates', 'LinearPrograms', 'results', 'lpfamcheck_output.txt')).read()
    verdict = {}
    for m in re.finditer(r'^(ineq\d+)\s+(.*?)\s{2,}(\w+)\s+(direct|reflected)', chk, re.M):
        verdict[m.group(1)] = m.group(4)
    fams = []
    for m in re.finditer(r'/-- `(ineq\d+)`, ID `([^`]*)`, darts `(\w+)`. -/\ndef fam(\d+) : Fam :=\n  ⟨\.(\w+), (\[.*?\]), (\[.*?\]), (\d+), (\d+)⟩', data):
        f = dict(ineq=m.group(1), id=m.group(2), n=int(m.group(4)), set=m.group(5))
        f['pos'] = re.findall(r'\(\.(\w+), (\d+)\)', m.group(6))
        f['neg'] = re.findall(r'\(\.(\w+), (\d+)\)', m.group(7))
        f['entry'] = idx.get(f['id'])
        f['verdict'] = verdict.get(f['ineq'])
        if f['entry'] is not None:
            f['body'] = ent[f['entry']]
            f['box'] = parse_box(f['body'])
            f['ndisj'] = f['body'].count('∨')
        fams.append(f)
    return fams, ent, idx

def lean_num(s):
    s = re.sub(r'\((-?[0-9.]+) : ℝ\)', r"Fr('\1')", s)
    return eval(s, {'Fr': Fr})

def parse_box(body):
    lines = body.split('\n')[1:7]
    box = []
    for i, l in enumerate(lines):
        l = l.strip().rstrip('→').strip()
        assert l.startswith('(') and l.endswith(')'), l
        inner = l[1:-1]
        lo_s, hi_s = inner.split(' ∧ ')
        lo = lo_s.rsplit(' ≤ x%d' % (i + 1), 1)[0]
        hi = hi_s.split('x%d ≤ ' % (i + 1), 1)[1]
        box.append((lean_num(lo), lean_num(hi)))
    return box

NT = {'dartX': 'Fr(6.3504)', 'dartY': '8', 'dart4_diag3': '9', 'apexf4': '8', 'apexff4': '8', 'apexf5': '6.3504',
      'apexff5': '6.3504'}
DELTA = {'dartX': 814, 'dartY': 815, 'apexf4': 816, 'apexff4': 817, 'apexf5': 818, 'apexff5': 819, 'dart4_diag3': 813}

if __name__ == '__main__':
    fams, ent, idx = load()
    kinds = {}
    for f in fams:
        if f['entry'] is None:
            print('special', f['n'], f['id'], f['set']); continue
        kinds.setdefault(f['set'], []).append(f)
    for k, fs in sorted(kinds.items()):
        boxes = {tuple(f['box']) for f in fs}
        print(k, len(fs), 'boxes', len(boxes), [(float(a), float(b)) for a, b in fs[0]['box']],
              {f['verdict'] for f in fs}, {f['ndisj'] for f in fs})
