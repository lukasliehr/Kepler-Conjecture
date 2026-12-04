#!/usr/bin/env python3
"""Helpers to generate Lean case splits over families of (C1) entries split at the cutoff 2*h0 = 2.52."""
import re, itertools, sys

STMT = '/home/lukas_lean/Desktop/Hales/Lean/Kepler/Ineq/Statements.lean'

TOK = {
    '(4 : ℝ)': '4',
    '((((2 : ℝ) * hminus) * (2 : ℝ)) * hminus)': 'hm2',
    '((((2 : ℝ) * (1.26 : ℝ)) * (2 : ℝ)) * (1.26 : ℝ))': 'h02',
    '((((2 : ℝ) * (1.3254 : ℝ)) * (2 : ℝ)) * (1.3254 : ℝ))': 'hp2',
    '(8 : ℝ)': '8',
    '((1 : ℝ) * (1 : ℝ))': '1',
    '((2.8 : ℝ) * (2.8 : ℝ))': '2.8sq',
    '((2.01 : ℝ) * (2.01 : ℝ))': '2.01sq',
    '((2.001 : ℝ) * (2.001 : ℝ))': '2.001sq',
    '(2 : ℝ)': '2',
}

def load():
    s = open(STMT).read()
    blocks = re.split(r'\n/-- The entry ', s)
    out = {}
    for b in blocks:
        m = re.match(r'`([^`]*)` \(index (\d+)\)', b)
        if not m:
            continue
        idx = int(m.group(2))
        lines = b.split('\n')
        boxes = []
        for l in lines[3:9]:
            l = l.strip()
            mm = re.match(r'\((.*) ≤ x(\d) ∧ x\d ≤ (.*)\) →$', l)
            assert mm, (idx, l)
            lo, i, hi = mm.group(1), int(mm.group(2)), mm.group(3)
            boxes.append((TOK.get(lo, lo), TOK.get(hi, hi)))
        out[idx] = dict(name=m.group(1), boxes=boxes, body='\n'.join(lines[9:]))
    return out

E = load()

def pattern(idx, splitvars):
    """for each split variable: 'L' if its box is below 2.52, 'H' if above"""
    p = []
    for i in splitvars:
        lo, hi = E[idx]['boxes'][i - 1]
        if hi == 'h02':
            p.append('L')
        elif lo == 'h02':
            p.append('H')
        else:
            raise ValueError((idx, i, lo, hi))
    return ''.join(p)

# the Lean terms proving `LO ≤ yi^2` / `yi^2 ≤ HI` from hypotheses named in `hyp`
def lo_term(tok, i, hyp):
    if tok == '4':
        return f'bx_lo4 {hyp["lo2"][i]}'
    if tok == 'hm2':
        return f'bx_lohm {hyp["lohm"][i]}'
    if tok == 'h02':
        return f'bx_lo252 {hyp["H"][i]}'
    if tok == 'hp2':
        return f'bx_lohp {hyp["lohp"][i]}'
    raise ValueError(tok)

def hi_term(tok, i, hyp):
    n = hyp['n'][i]
    if tok == '8':
        return f'{hyp["hi8fn"][i]} {n} {hyp["hi8"][i]}'
    if tok == 'h02':
        return f'bx_hi252 {n} {hyp["L"][i]}'
    if tok == 'hm2':
        return f'{hyp["hihmfn"][i]} {n} {hyp["hihm"][i]}'
    if tok == 'hp2':
        return f'bx_hihp {n} {hyp["hihp"][i]}'
    raise ValueError(tok)

def box_args(idx, hyp):
    args = []
    for i in range(1, 7):
        lo, hi = E[idx]['boxes'][i - 1]
        if lo == '1' and hi == '1':
            args.append('(by norm_num)')
        else:
            args.append(f'⟨{lo_term(lo, i, hyp)}, {hi_term(hi, i, hyp)}⟩')
    return ' '.join(args)
