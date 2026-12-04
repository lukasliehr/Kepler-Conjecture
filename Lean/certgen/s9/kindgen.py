"""kindgen.py -- writes Kepler/Analytic/Final/S9FamKind3.lean: for each kind of darts of the families, the lemma
kind_<s>: a dart of the kind s of a realized branch satisfies TriV (or NTV) at its simplex, which lies in KB_s."""
import os
OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                   'Kepler', 'Analytic', 'Final', 'S9FamKind3.lean')
CTX = 'hML h138 h088 h194 hR hC h hP ht'
SIMP = ('DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, '
        'dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, '
        'isApex4_iff, isApex5_iff, isDiag3_iff, nadd')
BASE = ['obtain ⟨a1, b1⟩ := kx1 %s' % CTX, 'obtain ⟨a2, b2⟩ := kx2 %s' % CTX, 'obtain ⟨a3, b3⟩ := kx3 %s' % CTX,
        'obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c %s' % CTX, 'obtain ⟨cl2, ch2⟩ := kx2c %s' % CTX,
        'obtain ⟨cl3, ch3⟩ := kx3c %s' % CTX, 'obtain ⟨a5, e5, l5, s5⟩ := kx5 %s' % CTX,
        'obtain ⟨a6, e6, l6, s6⟩ := kx6 %s' % CTX]
TRI = ['obtain ⟨a4, e4, l4, s4⟩ := kx4 %s hl' % CTX]
FACE = ['have Fe := kface %s hf' % CTX, 'have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _',
        'have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _',
        'have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _']
SMALL = ['have Fs := ksmall %s hs' % CTX, 'have v4 : (dsx σ P.nodes t).x4 ≤ 5.0625 := by rw [e4]; exact Fs _',
         'have v5 : (dsx σ P.nodes t).x5 ≤ 5.0625 := by rw [e5]; exact Fs _',
         'have v6 : (dsx σ P.nodes t).x6 ≤ 5.0625 := by rw [e6]; exact Fs _']
BIG = ['have B := kbig %s hb hl' % CTX]
TRIV = 'triDart hR hC hP ht hp hl'
NTV = 'ntDart hR hC hP ht hp'
CLOSE6 = 'refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith'
CLOSE6B = 'refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, B⟩ <;> linarith'
CLOSENT = 'refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith'

def std3(pat, extra=(), big=False, small=False):
    pre = TRI + FACE + (SMALL if small else []) + (BIG if big else []) + list(extra)
    return dict(tri=True, pat=pat, facts=pre, close=CLOSE6B if big else CLOSE6)

K = {}
K['dart_std3'] = std3('⟨hf, hl⟩')
K['dart_std3_big'] = std3('⟨⟨hf, hl⟩, hb⟩', big=True)
K['dart_std3_small'] = std3('⟨⟨hf, hl⟩, hs⟩', small=True)
K['apex_std3_hll'] = std3('⟨⟨hf, hl⟩, hlo3, hhi1, hlo2⟩', ['have := cl3 hlo3', 'have := ch1 hhi1', 'have := cl2 hlo2'])
K['apex_std3_lhh'] = std3('⟨⟨hf, hl⟩, hhi3, hlo1, hhi2⟩', ['have := ch3 hhi3', 'have := cl1 hlo1', 'have := ch2 hhi2'])
K['dart_std3_big_200_218'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hb⟩',
                                   ['have := cl3 hlo3', 'have := cl1 hlo1', 'have := cl2 hlo2'], big=True)
K['apex_std3_small_hll'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hs⟩',
                                 ['have := cl3 hlo3', 'have := ch1 hhi1', 'have := cl2 hlo2'], small=True)
HLL = ['have := cl3 hlo3', 'have := ch1 hhi1', 'have := cl2 hlo2']
K['dart_mll_w'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hlg4, hmid1⟩', HLL + ['have := l4 hlg4', 'have := cm1 hmid1'])
K['dart_mll_n'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hsh4, hmid1⟩', HLL + ['have := s4 hsh4', 'have := cm1 hmid1'])
K['dart_Hll_n'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hsh4, htop1⟩', HLL + ['have := s4 hsh4', 'have := ct1 htop1'])
K['dart_Hll_w'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hlg4, htop1⟩', HLL + ['have := l4 hlg4', 'have := ct1 htop1'])
K['dart_std3_lw'] = std3('⟨⟨hf, hl⟩, hb, hlg4, hlo1⟩', ['have := l4 hlg4', 'have := cl1 hlo1'])
LLL = ['have := cl3 hlo3', 'have := cl1 hlo1', 'have := cl2 hlo2']
K['apex_std3_lll_xww'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hlg6, hlg5⟩', LLL + ['have := l6 hlg6', 'have := l5 hlg5'])
K['apex_std3_lll_wxx'] = std3('⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hlg4⟩', LLL + ['have := l4 hlg4'])
K['dart_std3_mini'] = dict(tri=True, pat='⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hsm⟩', facts=TRI + FACE + LLL + [
    'have hv : (dsx σ P.nodes t).x4 ≤ 5.0625 ∧ (dsx σ P.nodes t).x5 ≤ 5.0625 ∧ (dsx σ P.nodes t).x6 ≤ 5.0625 := by',
    '  rcases hsm with hs | ⟨sh6, sh4, sh5⟩',
    '  · have Fs := ksmall %s hs' % CTX,
    '    exact ⟨by rw [e4]; exact Fs _, by rw [e5]; exact Fs _, by rw [e6]; exact Fs _⟩',
    '  · exact ⟨s4 sh4, s5 sh5, s6 sh6⟩',
    'obtain ⟨v4, v5, v6⟩ := hv'], close=CLOSE6)

def tri_apex(kindlemma, kind, tval, extra=()):
    pat = '⟨hk, rfl⟩' if not extra else '⟨⟨hk, rfl⟩, %s⟩' % ', '.join(x[0] for x in extra)
    facts = ['have hl : P.nodes.length = 3 := (hp.%s hk).1' % kind]
    if kindlemma == 'af':
        facts.append('obtain ⟨q4, q5, q6⟩ := (box_af %s hk).%s rfl' % (CTX, {0: '1', 1: '2.1', 2: '2.2'}[tval]))
    else:
        facts.append('obtain ⟨q4, q5, q6⟩ := box_%s %s hk rfl' % (kindlemma, CTX))
    facts += ['obtain ⟨q4a, q4b⟩ := q4', 'obtain ⟨q5a, q5b⟩ := q5', 'obtain ⟨q6a, q6b⟩ := q6']
    facts += [x[1] for x in extra]
    return dict(tri=True, pat=pat, facts=facts, close=CLOSE6)

K['apex_flat'] = tri_apex('ff', 'ff', 0)
K['apex_sup_flat'] = tri_apex('sf', 'sf', 0)
K['apex_A'] = tri_apex('af', 'af', 0)
K['apexfA'] = tri_apex('af', 'af', 1)
K['apexffA'] = tri_apex('af', 'af', 2)
K['apex_flat_l'] = tri_apex('ff', 'ff', 0, [('hlo1', 'have := cl1 hlo1')])
K['apex_flat_h'] = tri_apex('ff', 'ff', 0, [('hhi1', 'have := ch1 hhi1')])
K['apex_flat_hll'] = dict(tri=True, pat='⟨⟨hk, rfl⟩, hlo3, hhi1, hlo2⟩', facts=[
    'have hl : P.nodes.length = 3 := (hp.ff hk).1',
    'obtain ⟨q4, q5, q6⟩ := box_ff %s hk rfl' % CTX,
    'obtain ⟨q4a, q4b⟩ := q4', 'obtain ⟨q5a, q5b⟩ := q5', 'obtain ⟨q6a, q6b⟩ := q6'] + HLL, close=CLOSE6)

def nt(pat, facts):
    return dict(tri=False, pat=pat, facts=facts, close=CLOSENT)

Q456 = ['obtain ⟨q5a, q5b⟩ := q5', 'obtain ⟨q6a, q6b⟩ := q6']
K['apexf4'] = nt('⟨hk, rfl⟩', ['obtain ⟨q4, -, H, -⟩ := box_apex4 %s hk' % CTX, 'obtain ⟨q5, q6⟩ := H rfl'] + Q456)
K['apexff4'] = nt('⟨hk, rfl⟩', ['obtain ⟨q4, -, -, H⟩ := box_apex4 %s hk' % CTX, 'obtain ⟨q5, q6⟩ := H rfl'] + Q456)
K['apexf5'] = nt('⟨hk, rfl⟩', ['obtain ⟨q4, -, H, -⟩ := box_apex5 %s hk' % CTX, 'obtain ⟨q5, q6⟩ := H rfl'] + Q456)
K['apexff5'] = nt('⟨hk, rfl⟩', ['obtain ⟨q4, -, -, H⟩ := box_apex5 %s hk' % CTX, 'obtain ⟨q5, q6⟩ := H rfl'] + Q456)
K['dart4_diag3'] = nt('hk', ['obtain ⟨q4, q5, q6⟩ := box_diag3 %s hk' % CTX] + Q456)
K['dartX'] = nt('hm', [
    'have H : (6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧',
    '    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by',
    '  rcases hm with ⟨hk, hT⟩ | ⟨hf, hk⟩',
    '  · obtain ⟨q4, H, -, -⟩ := box_apex5 %s hk' % CTX,
    '    have hl := (hp.apex5 hk).1',
    '    exact ⟨q4, H (by omega)⟩',
    '  · exact box_face %s hf (by omega)' % CTX,
    'obtain ⟨q4, q5, q6⟩ := H'] + Q456)
K['dartY'] = nt('hm', [
    'have H : (8 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧',
    '    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by',
    '  rcases hm with ⟨hk, ht0⟩ | ⟨hk, hT⟩',
    '  · obtain ⟨⟨q4, -⟩, q5, q6⟩ := box_sf %s hk ht0' % CTX,
    '    exact ⟨q4, q5, q6⟩',
    '  · obtain ⟨q4, H, -, -⟩ := box_apex4 %s hk' % CTX,
    '    have hl := (hp.apex4 hk).1',
    '    exact ⟨q4, H (by omega)⟩',
    'obtain ⟨q4, q5, q6⟩ := H'] + Q456)

def lemma(name, spec):
    v = 'TriV' if spec['tri'] else 'NTV'
    lines = ['theorem kind_%s (hmem : DSet.%s.mem br (dartOf j t P P.nodes.length) = true) :' % (name, name),
             '    %s (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧' % v,
             '      KB_%s (dsx σ P.nodes t) := by' % name,
             '  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem\' hP)',
             '  simp only [%s] at hmem' % SIMP,
             ('  have %s := hmem' if spec['pat'].isidentifier() else '  obtain %s := hmem') % spec['pat']]
    lines += ['  ' + x for x in BASE]
    lines += ['  ' + x for x in spec['facts']]
    lines.append('  refine ⟨%s, ?_⟩' % (TRIV if spec['tri'] else NTV))
    lines.append('  unfold KB_%s' % name)
    lines.append('  ' + spec['close'])
    return '\n'.join(lines) + '\n'

HEAD = '''import Kepler.Analytic.Final.S9FamKind2

/-!
# Section 9: the kinds of darts of the families (written by `certgen/s9/kindgen.py`)

`kind_<s>`: a dart of the kind `s` of a realized branch satisfies `TriV` (or `NTV`) at its simplex, which lies in
the box `KB_s` of the kind.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

section Kinds

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

'''
s = HEAD
for k in sorted(K):
    s += lemma(k, K[k]) + '\n'
s += 'end Kinds\n\nend Kepler.S9\n'
open(OUT, 'w').write(s)
print(len(K), 'kinds')
