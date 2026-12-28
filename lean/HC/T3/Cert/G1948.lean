/-
Order 1948 = 4 * 487. The order was announced, with data, on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint hexagon:2611.00637v1 says (p. 21, reference [1]).
The numbers used here are those of its table A1, p. 24 (19 November 2026, CC0 1.0, not peer-reviewed). The byline printed on the PDF is "Claude". The record page (read on 28 Dec 2026) says "Contributed by" E. Hasani, A. Nellore and R. Ward.
Its provenance statement says that the constructions, searches, proofs, programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov, and that the text was edited by Claude working with Hasani, Nellore and Ward.
The numbers were copied by a small program from the text of the PDF on the preprint's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_1948_gs : HasOrder 1948` (a Hadamard matrix of order 1948 exists).
Data: four sign sequences a, b, c, d on Z/487 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source gives the sign at 0, then one sign for each orbit of a subgroup of order 9 of the units mod
487, in the order of the powers of 3; + is +1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
d4aea3a7c7072da428faefebbd8b12f83ab1814a9ffb9ec670bffe60555f9af6.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1948 : ℕ :=
  306183882198286835027708333084164467116752699874502611332899675046950322025677711132556092945110495707461281317566629889587667822669885915757003927
/-- Sequence b. -/
def mB1948 : ℕ :=
  29526709779813993281935813801201970918035239718733477054815320806809012246251238838290813084079929683222805600860170007262038461384513995392396760
/-- Sequence c. -/
def mC1948 : ℕ :=
  301145444584826181047109026090479023354273245152059697316242681025436463091333854051779271371404626579500646579881726913020362191164915524315945535
/-- Sequence d. -/
def mD1948 : ℕ :=
  101085262845573447494928163192024356458684345330287996470778575259088694332044757938546497195337710491904680187427916259080885520625374610937567844

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1948_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 487 mA1948 (lo + j + 1) + agree 487 mB1948 (lo + j + 1) + agree 487 mC1948 (lo + j + 1) + agree 487 mD1948 (lo + j + 1) == 2 * 487

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1948_join {lo len c : ℕ} (h : lagsOK 487 mA1948 mB1948 mC1948 mD1948 lo = true) (hp : g1948_piece lo len = true) (hc : c = lo + len) :
    lagsOK 487 mA1948 mB1948 mC1948 mD1948 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1948_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 487 mA1948 mB1948 mC1948 mD1948 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1948_lags0 : g1948_piece 0 68 = true := by decide +kernel
theorem g1948_lags1 : g1948_piece 68 68 = true := by decide +kernel
theorem g1948_lags2 : g1948_piece 136 68 = true := by decide +kernel
theorem g1948_lags3 : g1948_piece 204 39 = true := by decide +kernel
theorem g1948_upto0 : lagsOK 487 mA1948 mB1948 mC1948 mD1948 68 = true := g1948_join (lo := 0) rfl g1948_lags0 rfl
theorem g1948_upto1 : lagsOK 487 mA1948 mB1948 mC1948 mD1948 136 = true := g1948_join (lo := 68) g1948_upto0 g1948_lags1 rfl
theorem g1948_upto2 : lagsOK 487 mA1948 mB1948 mC1948 mD1948 204 = true := g1948_join (lo := 136) g1948_upto1 g1948_lags2 rfl
theorem g1948_upto3 : lagsOK 487 mA1948 mB1948 mC1948 mD1948 243 = true := g1948_join (lo := 204) g1948_upto2 g1948_lags3 rfl
theorem g1948_guard : ((487 != 0) && maskOK 487 mA1948 && maskOK 487 mB1948 && maskOK 487 mC1948 && maskOK 487 mD1948) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1948 (the source's data, Goethals-Seidel array). -/
theorem cert_1948_gs : HasOrder 1948 :=
  gsCheck_sound 487 mA1948 mB1948 mC1948 mD1948 ((Bool.and_eq_true _ _).mpr ⟨g1948_guard, g1948_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 487 (mA1948 ^^^ 2 ^ 3) mB1948 mC1948 mD1948 = false := by decide +kernel

end T3
end HC
