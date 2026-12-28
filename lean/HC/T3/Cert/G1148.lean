/-
Order 1148 = 4 * 287, n = 7 * 41. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(4,3), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 41 of R. J. Turyn (1972, q =
81). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1148 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 7): base sequences BS(4,3), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 41: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 81, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/287 read as x -> (x mod 7, x mod 41). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1148_gs : HasOrder 1148` (a Hadamard matrix of order 1148 exists).
Data: four sign sequences a, b, c, d on Z/287 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
6e3768f045f676962c7db36171fe47451ff3ea821e5b26d6f01ed18b445a5271.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1148 : ℕ :=
  110019850035350220016829650609218379619097901520649163856349010761248810237560672240434
/-- Sequence b. -/
def mB1148 : ℕ :=
  50271488865470625094932248043565422613132101082356915497667248331155254274461240923027
/-- Sequence c. -/
def mC1148 : ℕ :=
  176634319414363183240296993583290324410386437283740274328003002459488845005363800542731
/-- Sequence d. -/
def mD1148 : ℕ :=
  8386011285867318374576950178418299111849419526175967844531708164732733626874286448980

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1148_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 287 mA1148 (lo + j + 1) + agree 287 mB1148 (lo + j + 1) + agree 287 mC1148 (lo + j + 1) + agree 287 mD1148 (lo + j + 1) == 2 * 287

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1148_join {lo len c : ℕ} (h : lagsOK 287 mA1148 mB1148 mC1148 mD1148 lo = true) (hp : g1148_piece lo len = true) (hc : c = lo + len) :
    lagsOK 287 mA1148 mB1148 mC1148 mD1148 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1148_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 287 mA1148 mB1148 mC1148 mD1148 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1148_lags0 : g1148_piece 0 116 = true := by decide +kernel
theorem g1148_lags1 : g1148_piece 116 27 = true := by decide +kernel
theorem g1148_upto0 : lagsOK 287 mA1148 mB1148 mC1148 mD1148 116 = true := g1148_join (lo := 0) rfl g1148_lags0 rfl
theorem g1148_upto1 : lagsOK 287 mA1148 mB1148 mC1148 mD1148 143 = true := g1148_join (lo := 116) g1148_upto0 g1148_lags1 rfl
theorem g1148_guard : ((287 != 0) && maskOK 287 mA1148 && maskOK 287 mB1148 && maskOK 287 mC1148 && maskOK 287 mD1148) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1148 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1148_gs : HasOrder 1148 :=
  gsCheck_sound 287 mA1148 mB1148 mC1148 mD1148 ((Bool.and_eq_true _ _).mpr ⟨g1148_guard, g1148_upto1⟩)

/-- Negative control: entry 1 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 287 (mA1148 ^^^ 2 ^ 1) mB1148 mC1148 mD1148 = false := by decide +kernel

end T3
end HC
