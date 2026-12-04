#!/usr/bin/env python3
"""mkextra.py -- the further statements of (C1) as rows of the form of the table of entries.

Besides the 807 entries of the prepared list, the proof uses the five sharp inequalities (with eleven cases in
`Certificates/NonlinearInequalities/sharp/sharp.txt`) and the computations `crossdiag delta`, `fixed delta` and
`outer signs` (`cdelta/cdelta.txt`, `fdelta.txt`, `osign.txt`).  This script writes their cases that are ordinary
statements (a body on a box) to `certgen/extra_table.txt`, in the format `identifier | cases | base box | body`
of `prep_table.txt`, so that `ineqgen.py` and `linkgen.py` treat them as the entries 807, 808, ...  The five
corner cases of the sharp inequalities (equality at a corner of the box) are not ordinary statements; they are
written to `certgen/corner_table.txt` with their flags.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get('KEPLER_REPO', os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(REPO, 'Certificates', 'NonlinearInequalities', 'src'))
import ineqfront as F
base = os.path.join(REPO, 'Certificates', 'NonlinearInequalities')
rows = []; corners = []
for group, path in (('sharp', 'sharp/sharp.txt'), ('crossdiag delta', 'cdelta/cdelta.txt'),
                    ('fixed delta', 'cdelta/fdelta.txt'), ('outer signs', 'cdelta/osign.txt')):
    for line in open(os.path.join(base, path)):
        if not line.strip(): continue
        m = F.AZ.match(line.strip())
        assert m, line
        pid = m.group(2); rest = m.group(3)
        if pid.startswith('prep-'): pid = pid[5:]
        dom, body = F.split_domain_and_body(rest)
        if group == 'outer signs': pid = 'outer signs: ' + pid
        if ' corner ' in pid and pid.rsplit(' corner ', 1)[1].strip('01') == '':
            name, flags = pid.rsplit(' corner ', 1)
            corners.append('%s | %s | %s | %s' % (name, flags, dom, body))
        else:
            rows.append('%s | 1 | %s | %s' % (pid, dom, body))
open(os.path.join(HERE, 'extra_table.txt'), 'w').write('\n'.join(rows) + '\n')
open(os.path.join(HERE, 'corner_table.txt'), 'w').write('\n'.join(corners) + '\n')
print(len(rows), 'ordinary statements,', len(corners), 'corner cases')
