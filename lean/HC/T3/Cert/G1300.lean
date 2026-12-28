/-
Order 1300 = 4 * 325, n = 13 * 25. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(7,6) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 25 of R. J. Turyn (1972, q = 49). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1300 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 13, from base sequences BS(7,6)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 6, item 1, printed code `0612 ; 127`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 25: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 49, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/325 read as x -> (x mod 13, x mod 25). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1300_gs : HasOrder 1300` (a Hadamard matrix of order 1300 exists).
Data: four sign sequences a, b, c, d on Z/325 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
fab69861227c3cd3fd6b97b671ea5bb8ed6e78a89348fb10105cce2de8e0153b.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1300 : ℕ :=
  28461773772122775914964729959817033981832623421817236956721738488363118927149752970642471616427978
/-- Sequence b. -/
def mB1300 : ℕ :=
  5109044096135992218198511402061580005185562262063290097708027740217964628962597440729146950703357
/-- Sequence c. -/
def mC1300 : ℕ :=
  50632109090463870096752063510583399133737242346970063063052814481744583385855617720509513416364515
/-- Sequence d. -/
def mD1300 : ℕ :=
  15993166333203418309821265032318407841508866468590084922992746795390266131560245306179357814145322

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1300_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 325 mA1300 (lo + j + 1) + agree 325 mB1300 (lo + j + 1) + agree 325 mC1300 (lo + j + 1) + agree 325 mD1300 (lo + j + 1) == 2 * 325

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1300_join {lo len c : ℕ} (h : lagsOK 325 mA1300 mB1300 mC1300 mD1300 lo = true) (hp : g1300_piece lo len = true) (hc : c = lo + len) :
    lagsOK 325 mA1300 mB1300 mC1300 mD1300 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1300_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 325 mA1300 mB1300 mC1300 mD1300 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1300_lags0 : g1300_piece 0 103 = true := by decide +kernel
theorem g1300_lags1 : g1300_piece 103 59 = true := by decide +kernel
theorem g1300_upto0 : lagsOK 325 mA1300 mB1300 mC1300 mD1300 103 = true := g1300_join (lo := 0) rfl g1300_lags0 rfl
theorem g1300_upto1 : lagsOK 325 mA1300 mB1300 mC1300 mD1300 162 = true := g1300_join (lo := 103) g1300_upto0 g1300_lags1 rfl
theorem g1300_guard : ((325 != 0) && maskOK 325 mA1300 && maskOK 325 mB1300 && maskOK 325 mC1300 && maskOK 325 mD1300) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1300 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1300_gs : HasOrder 1300 :=
  gsCheck_sound 325 mA1300 mB1300 mC1300 mD1300 ((Bool.and_eq_true _ _).mpr ⟨g1300_guard, g1300_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 325 (mA1300 ^^^ 2 ^ 3) mB1300 mC1300 mD1300 = false := by decide +kernel

end T3
end HC
