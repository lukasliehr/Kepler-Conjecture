#!/usr/bin/env python3
"""tamedbg.py M DEPTH UNIT PART OUT.lean -- a test file for one part of the certified search: one statement for
every tag of the part (the test of the tag at the graph that the generator has there), to find a disagreement
between `tamegen.py` and the Lean checker."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tamegen as T

class Null:
    def add(self, txt, w): pass

M, depth, unit, part, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
arch = T.Arch()
g = T.Gen(M, Null(), arch, depth)
units = g.find_units()
name, st = units[unit]
found = {}
orig_close = g.close
def close(st2, fr, nm):
    if nm == part: found['st'] = st2; found['fr'] = fr
    return nm
g.close = close
g.npart = 0
fr = g.walk(st, depth, name)
if part == name: found['st'] = st; found['fr'] = fr
root = found['st']; words = found['fr'].words; ld = list(found['fr'].ld)
S = g.S
out_lines = ['import Kepler.Tame.Check\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace Kepler.Tame.Dbg\nopen Kepler.Tame\n']
pos = [0]; n = [0]
def emit(stmt):
    out_lines.append('theorem t%d : %s := by decide +kernel\n' % (n[0], stmt)); n[0] += 1
def rec(st):
    w = words[pos[0]]; pos[0] += 1
    kind = w & 15; pay = (w >> 4) & 0xFFFF
    ls = T.lean_state(st)
    if kind == T.K_: emit('killOK %d %s %d = true' % (M, ls, pay)); return
    if kind == T.B_: emit('boundOK %d %s %d = true' % (M, ls, pay)); return
    if kind == T.N_: emit('fewOK %s = true' % ls); return
    if kind == T.W_:
        a, b = ld.pop(0), ld.pop(0); emit('dualOK %s %d %d = true' % (ls, a, b)); return
    if kind == T.I_:
        a, b = ld.pop(0), ld.pop(0); emit('isoOK %s %d %d = true' % (ls, a, b)); return
    if kind == T.H_: return
    assert kind == T.E_
    F, L, rest, ex = S.choose(st)
    ys = T.nib(F, L)
    emit('(match chosen %s with | some ch => decide (ch.ys = [%s] ∧ ch.L = %d ∧ ch.fmask = %d ∧ ch.rest = [%s]) | none => false) = true' % (
        ls, ', '.join(map(str, ys)), L, ex, ', '.join(T.lean_face(T.nib(f >> 5, f & 31)) for f in rest)))
    for ev in S.kids(st):
        if ev[0] == 'Z':
            w2 = words[pos[0]]; pos[0] += 1
            assert (w2 & 15) == T.Z_
            emit('skipOK %d %s %d %d %d = true' % (M, ls, ev[1], ev[2], ex)); return
        child = ev[-1]
        if ev[0] == 'ok': rec(child)
        else:
            w2 = words[pos[0]]; pos[0] += 1
            if ev[0] == 'K': emit('killOK %d %s %d = true' % (M, T.lean_state(child), ev[1]))
            else: emit('boundOK %d %s %d = true' % (M, T.lean_state(child), ev[1]))
rec(root)
out_lines.append('end Kepler.Tame.Dbg\n')
open(out, 'w').write(''.join(out_lines))
print('tags', pos[0], 'of', len(words), 'statements', n[0])
