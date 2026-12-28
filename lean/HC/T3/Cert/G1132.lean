/-
Order 1132 = 4 * 283. The order was announced, with data, on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint hexagon:2611.00637v1 says (p. 21, reference [1]).
The numbers used here are those of its table A1, p. 24 (19 November 2026, CC0 1.0, not peer-reviewed). The byline printed on the PDF is "Claude". The record page (read on 28 Dec 2026) says "Contributed by" E. Hasani, A. Nellore and R. Ward.
Its provenance statement says that the constructions, searches, proofs, programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov, and that the text was edited by Claude working with Hasani, Nellore and Ward.
The numbers were copied by a small program from the text of the PDF on the preprint's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_1132_gs : HasOrder 1132` (a Hadamard matrix of order 1132 exists).
Data: four sign sequences a, b, c, d on Z/283 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source gives the sign at 0, then one sign for each orbit of a subgroup of order 3 of the units mod
283, in the order of the powers of 3; + is +1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
69de16d006c97cf3385cca4274e370b1006848938fd593c4596b8768ff003f0c.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1132 : ℕ :=
  325523446211326156419489625010620100589580396355361460567266188259971628731016655604
/-- Sequence b. -/
def mB1132 : ℕ :=
  13815120609604876628946879303572167607975877978985670830943649047939899633270793806156
/-- Sequence c. -/
def mC1132 : ℕ :=
  7391408481129092583893681762379826598131008293605376428521594411791869610080864596570
/-- Sequence d. -/
def mD1132 : ℕ :=
  2332659098970366560840405082930486699930118334777732504501459667152185784169727396750

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1132_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 283 mA1132 (lo + j + 1) + agree 283 mB1132 (lo + j + 1) + agree 283 mC1132 (lo + j + 1) + agree 283 mD1132 (lo + j + 1) == 2 * 283

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1132_join {lo len c : ℕ} (h : lagsOK 283 mA1132 mB1132 mC1132 mD1132 lo = true) (hp : g1132_piece lo len = true) (hc : c = lo + len) :
    lagsOK 283 mA1132 mB1132 mC1132 mD1132 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1132_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 283 mA1132 mB1132 mC1132 mD1132 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1132_lags0 : g1132_piece 0 118 = true := by decide +kernel
theorem g1132_lags1 : g1132_piece 118 23 = true := by decide +kernel
theorem g1132_upto0 : lagsOK 283 mA1132 mB1132 mC1132 mD1132 118 = true := g1132_join (lo := 0) rfl g1132_lags0 rfl
theorem g1132_upto1 : lagsOK 283 mA1132 mB1132 mC1132 mD1132 141 = true := g1132_join (lo := 118) g1132_upto0 g1132_lags1 rfl
theorem g1132_guard : ((283 != 0) && maskOK 283 mA1132 && maskOK 283 mB1132 && maskOK 283 mC1132 && maskOK 283 mD1132) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1132 (the source's data, Goethals-Seidel array). -/
theorem cert_1132_gs : HasOrder 1132 :=
  gsCheck_sound 283 mA1132 mB1132 mC1132 mD1132 ((Bool.and_eq_true _ _).mpr ⟨g1132_guard, g1132_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 283 (mA1132 ^^^ 2 ^ 3) mB1132 mC1132 mD1132 = false := by decide +kernel

end T3
end HC
