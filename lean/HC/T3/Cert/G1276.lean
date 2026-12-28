/-
Order 1276 = 4 * 319, n = 29 * 11. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(10) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 2) and a Williamson set of order 11 (known: enumerated by Baumert and Hall, 1965),
recomputed by a tiny search. They are combined by the classical theorem of Cooper and Wallis, and the four
circulants go into the Goethals-Seidel array. Order 1276 is a classical, known order, and none of these ingredients
is ours.
Source of the T-sequences (length 29, from Turyn-type sequences TT(10)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 2, n = 10, representative 1, printed code `0001f4a96`; the code was read through a page reader
on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive distribution
licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 11: found by our own tiny exact search, meet in the middle on symmetric circulants.
Source for their existence: Baumert and Hall (1965) enumerated Williamson matrices of all odd orders up to 23, as
stated in Bright, Kotsireas, Ganesh, arXiv:1804.01172 (read in the ar5iv rendering); their paper was not read.
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/319 read as x -> (x mod 29, x mod 11). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1276_gs : HasOrder 1276` (a Hadamard matrix of order 1276 exists).
Data: four sign sequences a, b, c, d on Z/319 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
8126b71f2ab14a57f336bbce8c7003ea707a0cc7853a94b6f3920cbff1257320.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1276 : ℕ :=
  998157495041144824683434711091547975286202623786408679000883348407600628945376850879471671670688
/-- Sequence b. -/
def mB1276 : ℕ :=
  1046365243489124822542501701951360576487618516835366140070842714694191863437149160631412668621005
/-- Sequence c. -/
def mC1276 : ℕ :=
  242866613134753810537240911547482743651389369229201210782015258799091942217854031502003952298293
/-- Sequence d. -/
def mD1276 : ℕ :=
  198252363438147713407520539724896571913203557826535376637503835224857253579727775202421004744281

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1276_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 319 mA1276 (lo + j + 1) + agree 319 mB1276 (lo + j + 1) + agree 319 mC1276 (lo + j + 1) + agree 319 mD1276 (lo + j + 1) == 2 * 319

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1276_join {lo len c : ℕ} (h : lagsOK 319 mA1276 mB1276 mC1276 mD1276 lo = true) (hp : g1276_piece lo len = true) (hc : c = lo + len) :
    lagsOK 319 mA1276 mB1276 mC1276 mD1276 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1276_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 319 mA1276 mB1276 mC1276 mD1276 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1276_lags0 : g1276_piece 0 105 = true := by decide +kernel
theorem g1276_lags1 : g1276_piece 105 54 = true := by decide +kernel
theorem g1276_upto0 : lagsOK 319 mA1276 mB1276 mC1276 mD1276 105 = true := g1276_join (lo := 0) rfl g1276_lags0 rfl
theorem g1276_upto1 : lagsOK 319 mA1276 mB1276 mC1276 mD1276 159 = true := g1276_join (lo := 105) g1276_upto0 g1276_lags1 rfl
theorem g1276_guard : ((319 != 0) && maskOK 319 mA1276 && maskOK 319 mB1276 && maskOK 319 mC1276 && maskOK 319 mD1276) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1276 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1276_gs : HasOrder 1276 :=
  gsCheck_sound 319 mA1276 mB1276 mC1276 mD1276 ((Bool.and_eq_true _ _).mpr ⟨g1276_guard, g1276_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 319 (mA1276 ^^^ 2 ^ 3) mB1276 mC1276 mD1276 = false := by decide +kernel

end T3
end HC
