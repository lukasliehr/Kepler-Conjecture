#!/usr/bin/env python3
"""sharp_extract.py sharp_ineqs.hl out.txt
Extracts the case terms of Flyspeck's azure/flyspeck-nat/sharp_ineqs.hl into lines of the azure
format read by ineqfront.py ('n: n,(id): ineqm [vars] [domain] (body)'), one per case; the
monotone ('corner') cases are marked by the suffix ' corner <flags>' in the id, where flag 1
means decreasing in that variable (maximum at the lower end) and 0 increasing."""
import re, sys
txt = open(sys.argv[1]).read()
out = []; n = 0
blocks = re.split(r'(?=let case_tm\s*=\s*`)', txt)
for b in blocks:
    m = re.search(r'let case_id = "([^"]*)"', b)
    if not m: continue
    cid = m.group(1).split(',', 1)[1].strip('()').rsplit(',', 1)[0]
    terms = dict(re.findall(r'let (case\d*_tm)\s*=\s*`(ineqm.*?)`;;', b, re.S))
    flags = re.findall(r'prove_mono_case pp \[([^\]]*)\] (case\d*_tm)', b)
    mono = {t: ''.join('1' if f.strip() == 'true' else '0' for f in fl.split(';')) for fl, t in flags}
    for name, term in terms.items():
        if name == 'case_tm' and len(terms) > 1: continue   # the union statement; its cases are listed
        body = ' '.join(term.split())
        tag = '%s %s' % (cid, name) + (' corner ' + mono[name] if name in mono else '')
        out.append('%d: %d,(%s): %s' % (n, n, tag, body)); n += 1
open(sys.argv[2], 'w').write('\n'.join(out) + '\n')
print(n, 'cases')
