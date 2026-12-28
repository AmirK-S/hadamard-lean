/-
Order 1244 = 4 * 311. The order was announced, with data, on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint hexagon:2611.00637v1 says (p. 21, reference [1]).
The numbers used here are those of its table A1, p. 24 (19 November 2026, CC0 1.0, not peer-reviewed). The byline printed on the PDF is "Claude". The record page (read on 28 Dec 2026) says "Contributed by" E. Hasani, A. Nellore and R. Ward.
Its provenance statement says that the constructions, searches, proofs, programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov, and that the text was edited by Claude working with Hasani, Nellore and Ward.
The numbers were copied by a small program from the text of the PDF on the preprint's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_1244_gs : HasOrder 1244` (a Hadamard matrix of order 1244 exists).
Data: four sign sequences a, b, c, d on Z/311 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source gives the sign at 0, then one sign for each orbit of a subgroup of order 5 of the units mod
311, in the order of the powers of 17; + is +1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
aa3ee97288cfdc56dfe3b80b5a116f964e1d443b9f2d43b5461259023fdea016.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1244 : ℕ :=
  2962545389073982306882253903886657930978505842644851938756742495994163040177247629499547655534
/-- Sequence b. -/
def mB1244 : ℕ :=
  3076493126144396427791963228533513964330183487554854496316333499610655919376843600349528528231
/-- Sequence c. -/
def mC1244 : ℕ :=
  4021006064919572570737604346468250024292656707774295692276414159304903275970850841597285537836
/-- Sequence d. -/
def mD1244 : ℕ :=
  6527898608208658567653924948333751863683205946315886724671031429215385486010816510497348668

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1244_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 311 mA1244 (lo + j + 1) + agree 311 mB1244 (lo + j + 1) + agree 311 mC1244 (lo + j + 1) + agree 311 mD1244 (lo + j + 1) == 2 * 311

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1244_join {lo len c : ℕ} (h : lagsOK 311 mA1244 mB1244 mC1244 mD1244 lo = true) (hp : g1244_piece lo len = true) (hc : c = lo + len) :
    lagsOK 311 mA1244 mB1244 mC1244 mD1244 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1244_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 311 mA1244 mB1244 mC1244 mD1244 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1244_lags0 : g1244_piece 0 107 = true := by decide +kernel
theorem g1244_lags1 : g1244_piece 107 48 = true := by decide +kernel
theorem g1244_upto0 : lagsOK 311 mA1244 mB1244 mC1244 mD1244 107 = true := g1244_join (lo := 0) rfl g1244_lags0 rfl
theorem g1244_upto1 : lagsOK 311 mA1244 mB1244 mC1244 mD1244 155 = true := g1244_join (lo := 107) g1244_upto0 g1244_lags1 rfl
theorem g1244_guard : ((311 != 0) && maskOK 311 mA1244 && maskOK 311 mB1244 && maskOK 311 mC1244 && maskOK 311 mD1244) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1244 (the source's data, Goethals-Seidel array). -/
theorem cert_1244_gs : HasOrder 1244 :=
  gsCheck_sound 311 mA1244 mB1244 mC1244 mD1244 ((Bool.and_eq_true _ _).mpr ⟨g1244_guard, g1244_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 311 (mA1244 ^^^ 2 ^ 0) mB1244 mC1244 mD1244 = false := by decide +kernel

end T3
end HC
