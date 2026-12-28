/-
Order 1100 = 4 * 275, n = 11 * 25. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(6,5) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 25 of R. J. Turyn (1972, q = 49). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1100 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 11, from base sequences BS(6,5)): D. Z. Djokovic, Classification of base sequences
BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 5, item 1, printed code `016 ; 640`; the code is the one used for
order 836 (PDF p. 15). It was read again on the ar5iv page on 28 Dec 2026. Licence of the
paper: arXiv non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 25: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 49, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/275 read as x -> (x mod 11, x mod 25). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1100_gs : HasOrder 1100` (a Hadamard matrix of order 1100 exists).
Data: four sign sequences a, b, c, d on Z/275 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
cda652a2f4ac932712a6b9c321f27d58ccc2ab5ee4ccc756b25f6365cf80041a.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1100 : ℕ :=
  37647080827746376874512471958301206489195660799793276184202509555540418591814317994
/-- Sequence b. -/
def mB1100 : ℕ :=
  48653682609448510020549805772472082457264126482438029560055367926737524569710726453
/-- Sequence c. -/
def mC1100 : ℕ :=
  18470250665862972108926966656125247865850177054971298968594028739393217941396752835
/-- Sequence d. -/
def mD1100 : ℕ :=
  53585354450461606171971408925153413070300426688187296834391257770567564906230746274

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1100_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 275 mA1100 (lo + j + 1) + agree 275 mB1100 (lo + j + 1) + agree 275 mC1100 (lo + j + 1) + agree 275 mD1100 (lo + j + 1) == 2 * 275

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1100_join {lo len c : ℕ} (h : lagsOK 275 mA1100 mB1100 mC1100 mD1100 lo = true) (hp : g1100_piece lo len = true) (hc : c = lo + len) :
    lagsOK 275 mA1100 mB1100 mC1100 mD1100 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1100_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 275 mA1100 mB1100 mC1100 mD1100 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1100_lags0 : g1100_piece 0 121 = true := by decide +kernel
theorem g1100_lags1 : g1100_piece 121 16 = true := by decide +kernel
theorem g1100_upto0 : lagsOK 275 mA1100 mB1100 mC1100 mD1100 121 = true := g1100_join (lo := 0) rfl g1100_lags0 rfl
theorem g1100_upto1 : lagsOK 275 mA1100 mB1100 mC1100 mD1100 137 = true := g1100_join (lo := 121) g1100_upto0 g1100_lags1 rfl
theorem g1100_guard : ((275 != 0) && maskOK 275 mA1100 && maskOK 275 mB1100 && maskOK 275 mC1100 && maskOK 275 mD1100) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1100 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1100_gs : HasOrder 1100 :=
  gsCheck_sound 275 mA1100 mB1100 mC1100 mD1100 ((Bool.and_eq_true _ _).mpr ⟨g1100_guard, g1100_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 275 (mA1100 ^^^ 2 ^ 3) mB1100 mC1100 mD1100 = false := by decide +kernel

end T3
end HC
