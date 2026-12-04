"""famgen.py -- writes the Lean files of Section 9 for the 118 inequality families that are entries of the list:

  Kepler/Analytic/Final/S9FamBox.lean   the boxes KB_<kind> of the kinds of darts, and the bundle S9Entries of
                                        the entries of the list used in Section 9
  Kepler/Analytic/Final/S9FamG<i>.lean  one lemma fam_<N> per family: the row of the family holds for the values
                                        v of the quantities of a dart, from the entry and the box of the kind
  Kepler/Analytic/Final/S9FamD<i>.lean  one lemma famRow_<N> per family: the row holds at the point zz of a
                                        realized branch (kind lemmas of S9FamKind.lean)

usage: python3 famgen.py      (run from anywhere)
"""
import os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import famdata

OUT = os.path.join(famdata.K, 'Analytic', 'Final')
NT = {'dartX': '6.3504', 'dartY': '8', 'dart4_diag3': '9', 'apexf4': '8', 'apexff4': '8', 'apexf5': '6.3504',
      'apexff5': '6.3504'}
BIG = {'dart_std3_big', 'dart_std3_big_200_218'}
# entries used outside the families (Section 9 and the lemmas it calls)
EXTRA = [138, 88, 194, 813, 814, 815, 816, 817, 818, 819, 107, 208, 209, 210, 1,
         120, 116, 11, 42, 199, 226, 96, 54, 62, 334, 202, 49, 128, 25, 123, 38, 197]

def dec(q):
    q = Fr(q)
    s = str(float(q))
    assert Fr(s) == q, (q, s)
    return s[:-2] if s.endswith('.0') else s

def kb_def(kind, box):
    parts = []
    for i, (lo, hi) in enumerate(box):
        x = 'X.x%d' % (i + 1)
        if kind in NT and i == 3:
            parts.append('(%s : ℝ) ≤ %s' % (NT[kind], x))
        else:
            parts.append('((%s : ℝ) ≤ %s ∧ %s ≤ %s)' % (dec(lo), x, x, dec(hi)))
    if kind in BIG:
        parts.append('(6.25 : ℝ) ≤ √X.x4 + √X.x5 + √X.x6')
    return 'def KB_%s (X : SX) : Prop :=\n  %s\n' % (kind, ' ∧\n    '.join(parts))

SIMP_E = ('Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6, '
          'Ineq.sqrt8, one_mul, mul_one')
HV_T = 'hv.azim, hv.azim2, hv.azim3, hv.rhazim, hv.rhazim2, hv.rhazim3, hv.y1, hv.y2, hv.y3, hv.y4, hv.y5, hv.y6, hv.tau, hv.sol'
HV_N = 'hv.azim, hv.y1, hv.y2, hv.y3, hv.y5, hv.y6'

def bx(b):
    return '⟨by first | linarith [%s.1] | (norm_num; linarith [%s.1]), by first | linarith [%s.2] | (norm_num; linarith [%s.2])⟩' % (b, b, b, b)

def fam_lemma(f):
    N, kind, e = f['n'], f['set'], f['entry']
    nt = kind in NT
    refl = f['verdict'] == 'reflected'
    big = kind in BIG
    hyp = '(hE : Ineq.Entry%04d)' % e
    if nt:
        hyp += ' (hD : Ineq.Entry%04d)' % famdata.DELTA[kind]
    lines = []
    lines.append('/-- The family `%s` (`%s`, ID `%s`, darts `%s`, %s). -/' % (('fam%d' % N), f['ineq'], f['id'], kind,
        'the angle at the diagonal %s' % NT[kind] if nt else f['verdict']))
    lines.append('theorem fam_%d %s {v : Sym → ℝ} {X : SX} (hv : %s v X) (hb : KB_%s X) :' % (N, hyp, 'NTV' if nt else 'TriV', kind))
    lines.append('    (fam%d.rp : ℝ) - fam%d.rn ≤ evalS v fam%d.pos - evalS v fam%d.neg := by' % (N, N, N, N))
    if big:
        lines.append('  obtain ⟨b1, b2, b3, b4, b5, b6, hbig⟩ := hb')
    else:
        lines.append('  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb')
    if nt:
        c = NT[kind]
        lines.append('  have hd := hD X.x1 X.x2 X.x3 %s X.x5 X.x6 %s %s %s ⟨by norm_num, by norm_num⟩ %s %s' %
                     (c, bx('b1'), bx('b2'), bx('b3'), bx('b5'), bx('b6')))
        lines.append('  have hm := dih_mono (c := %s) hv.x1pos hv.delta (by linarith) b4' % c)
        lines.append('  have e := hE X.x1 X.x2 X.x3 %s X.x5 X.x6 %s %s %s ⟨by norm_num, by norm_num⟩ %s %s' %
                     (c, bx('b1'), bx('b2'), bx('b3'), bx('b5'), bx('b6')))
        hvs = HV_N
    else:
        if refl:
            args = 'X.x1 X.x3 X.x2 X.x4 X.x6 X.x5'
            bs = [bx(b) for b in ['b1', 'b3', 'b2', 'b4', 'b6', 'b5']]
        else:
            args = 'X.x1 X.x2 X.x3 X.x4 X.x5 X.x6'
            bs = [bx(b) for b in ['b1', 'b2', 'b3', 'b4', 'b5', 'b6']]
        lines.append('  have e := hE %s %s' % (args, ' '.join(bs)))
        hvs = HV_T
    simp_goal = 'evalS, fam%d, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, %s' % (N, hvs)
    fin = []
    fin.append('simp only [%s] at e' % SIMP_E)
    if refl:
        fin.append('try simp only [sw_dih1 X, sw_dih2 X, sw_dih3 X, sw_rh1 X, sw_rh2 X, sw_rh3 X] at e')
    fin.append('simp only [%s]' % simp_goal)
    fin.append('have := pi_lo; have := pi_hi; have := sqrt8_lo; have := sqrt8_hi')
    fin.append('push_cast')
    fin.append('linarith')
    if f['ndisj']:
        lines.append('  rcases e with e | e <;>')
        lines.append('  · ' + '\n    '.join(fin))
    else:
        lines.append('  ' + '\n  '.join(fin))
    return '\n'.join(lines) + '\n'

HEAD = '''import Kepler.Analytic.Final.%s

/-!
# Section 9: inequality families (written by `certgen/s9/famgen.py`)

%s
-/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Kepler.S9

open Kepler.LP
open scoped Real

'''

def main():
    fams, ent, idx = famdata.load()
    kinds = {}
    for f in fams:
        if f['entry'] is not None:
            kinds.setdefault(f['set'], f['box'])
            assert tuple(kinds[f['set']]) == tuple(f['box'])
    used = sorted({f['entry'] for f in fams if f['entry'] is not None} | set(EXTRA))
    # the boxes and the bundle of entries
    s = HEAD % ('S9FamBase', 'The boxes `KB_<kind>` of the kinds of darts (the boxes of the entries of the families of '
                'the kind), and the bundle `S9Entries` of the entries of the list used in Section 9.')
    for k in sorted(kinds):
        s += '/-- The box of the darts `%s`. -/\n' % k + kb_def(k, kinds[k]) + '\n'
    s += '/-- **The entries of the list used in Section 9.** -/\nstructure S9Entries : Prop where\n'
    for e in used:
        s += '  e%04d : Ineq.Entry%04d\n' % (e, e)
    s += '\nend Kepler.S9\n'
    open(os.path.join(OUT, 'S9FamBox.lean'), 'w').write(s)
    # the family lemmas
    gen = [f for f in fams if f['entry'] is not None]
    chunks = [gen[i:i + 20] for i in range(0, len(gen), 20)]
    for ci, ch in enumerate(chunks):
        s = HEAD % ('S9FamBox', 'The rows of the families %s for the values of the quantities of a dart.' %
                    ', '.join('`fam%d`' % f['n'] for f in ch))
        for f in ch:
            s += fam_lemma(f) + '\n'
        s += 'end Kepler.S9\n'
        open(os.path.join(OUT, 'S9FamG%d.lean' % ci), 'w').write(s)
    print('kinds', len(kinds), 'families', len(gen), 'files', len(chunks), 'entries', len(used))

if __name__ == '__main__':
    main()


# ---------------------------------------------------------------- the dispatch lemmas
DHEAD = '''import Kepler.Analytic.Final.S9FamDBase
%s

/-!
# Section 9: the rows of the families at a realized branch (written by `certgen/s9/famgen.py`)

%s
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

'''

def disp_lemma(f):
    N, kind, e = f['n'], f['set'], f['entry']
    args = 'hE.e%04d' % e
    if kind in NT:
        args += ' hE.e%04d' % famdata.DELTA[kind]
    return '''theorem famRow_%d (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br %d j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam%d) rfl hr
  obtain ⟨hv, hb⟩ := kind_%s hML hE.e0138 hE.e0088 hE.e0194 hR hC h hP ht hmem
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  exact fam_%d %s hv hb
''' % (N, N, N, kind, N, args)

def main2():
    fams, ent, idx = famdata.load()
    gen = [f for f in fams if f['entry'] is not None]
    chunks = [gen[i:i + 30] for i in range(0, len(gen), 30)]
    gfiles = ['S9FamG%d' % i for i in range(0, (len(gen) + 19) // 20)]
    for ci, ch in enumerate(chunks):
        imports = '\n'.join('import Kepler.Analytic.Final.%s' % g for g in gfiles)
        s = DHEAD % (imports, 'The rows of the families %s.' % ', '.join('`fam%d`' % f['n'] for f in ch))
        for f in ch:
            s += disp_lemma(f) + '\n'
        s += 'end Kepler.S9\n'
        open(os.path.join(OUT, 'S9FamD%d.lean' % ci), 'w').write(s)
    # the whole dispatcher
    s = '''import Kepler.Analytic.Final.S9FamSpecial
%s

/-!
# Section 9: the rows of all families at a realized branch (written by `certgen/s9/famgen.py`)
-/

set_option maxHeartbeats 4000000

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **(L5)**: every row of an inequality family holds at the point of a realized branch. -/
theorem famRow_holds (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {f j t : ℕ} {r : Row} (hr : famRow br f j t = some r) :
    r.holds (zz σ br.faces) := by
  rcases Nat.lt_or_ge f 120 with hf | hf
  · interval_cases f
''' % '\n'.join('import Kepler.Analytic.Final.S9FamD%d' % i for i in range(len(chunks)))
    for N in range(120):
        if N == 86:
            s += '    · exact famRow_86 hE hML hR hC h hr\n'
        elif N == 87:
            s += '    · exact famRow_87 hE hML hR hC h hr\n'
        else:
            s += '    · exact famRow_%d hE hML hR hC h hr\n' % N
    s += '''  · exfalso
    have : family f = none := by
      unfold family; rw [sel_eq, if_neg (by rw [nblt_eq]; simp; omega)]
    unfold famRow at hr
    rw [this] at hr
    exact absurd hr (by simp)

end Kepler.S9

#print axioms Kepler.S9.famRow_holds
'''
    open(os.path.join(OUT, 'S9FamAll.lean'), 'w').write(s)
    print('dispatch files', len(chunks))

if __name__ == '__main__':
    main2()
