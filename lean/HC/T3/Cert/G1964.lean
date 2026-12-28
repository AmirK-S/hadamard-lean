/-
Order 1964 = 4 * 491. The order was announced, with data, on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint hexagon:2611.00637v1 says (p. 21, reference [1]).
The numbers used here are those of its table A1, p. 24 (19 November 2026, CC0 1.0, not peer-reviewed). The byline printed on the PDF is "Claude". The record page (read on 28 Dec 2026) says "Contributed by" E. Hasani, A. Nellore and R. Ward.
Its provenance statement says that the constructions, searches, proofs, programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov, and that the text was edited by Claude working with Hasani, Nellore and Ward.
The numbers were copied by a small program from the text of the PDF on the preprint's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_1964_gs : HasOrder 1964` (a Hadamard matrix of order 1964 exists).
Data: four sign sequences a, b, c, d on Z/491 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source gives the sign at 0, then one sign for each orbit of a subgroup of order 7 of the units mod
491, in the order of the powers of 2; + is +1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
2662f7519cba68b67bd866c2ba2bfbe048f490a978c36a052d3d0d97b01713e8.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1964 : ℕ :=
  320150509594987564410901061597322716525459137020285923212596112996997366428571754144514779450422670382730271487430453318370140667167979819279635176
/-- Sequence b. -/
def mB1964 : ℕ :=
  824847082829998777114835034886571334931074745096285636700252331524862313370511036073256984542707044730486036500687929991478433509217642861058250123
/-- Sequence c. -/
def mC1964 : ℕ :=
  2485387060698200504042080773838522351159053076287448911548739019610730630624016314036693301336471619854861442187183021624185096076493272475076774456
/-- Sequence d. -/
def mD1964 : ℕ :=
  3268737209143136388196228742359175855875487666219678939430369172237820411731595955989502987810337534958349146969285982271503393847132471406411596141

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1964_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 491 mA1964 (lo + j + 1) + agree 491 mB1964 (lo + j + 1) + agree 491 mC1964 (lo + j + 1) + agree 491 mD1964 (lo + j + 1) == 2 * 491

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1964_join {lo len c : ℕ} (h : lagsOK 491 mA1964 mB1964 mC1964 mD1964 lo = true) (hp : g1964_piece lo len = true) (hc : c = lo + len) :
    lagsOK 491 mA1964 mB1964 mC1964 mD1964 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1964_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 491 mA1964 mB1964 mC1964 mD1964 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1964_lags0 : g1964_piece 0 68 = true := by decide +kernel
theorem g1964_lags1 : g1964_piece 68 68 = true := by decide +kernel
theorem g1964_lags2 : g1964_piece 136 68 = true := by decide +kernel
theorem g1964_lags3 : g1964_piece 204 41 = true := by decide +kernel
theorem g1964_upto0 : lagsOK 491 mA1964 mB1964 mC1964 mD1964 68 = true := g1964_join (lo := 0) rfl g1964_lags0 rfl
theorem g1964_upto1 : lagsOK 491 mA1964 mB1964 mC1964 mD1964 136 = true := g1964_join (lo := 68) g1964_upto0 g1964_lags1 rfl
theorem g1964_upto2 : lagsOK 491 mA1964 mB1964 mC1964 mD1964 204 = true := g1964_join (lo := 136) g1964_upto1 g1964_lags2 rfl
theorem g1964_upto3 : lagsOK 491 mA1964 mB1964 mC1964 mD1964 245 = true := g1964_join (lo := 204) g1964_upto2 g1964_lags3 rfl
theorem g1964_guard : ((491 != 0) && maskOK 491 mA1964 && maskOK 491 mB1964 && maskOK 491 mC1964 && maskOK 491 mD1964) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1964 (the source's data, Goethals-Seidel array). -/
theorem cert_1964_gs : HasOrder 1964 :=
  gsCheck_sound 491 mA1964 mB1964 mC1964 mD1964 ((Bool.and_eq_true _ _).mpr ⟨g1964_guard, g1964_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 491 (mA1964 ^^^ 2 ^ 3) mB1964 mC1964 mD1964 = false := by decide +kernel

end T3
end HC
