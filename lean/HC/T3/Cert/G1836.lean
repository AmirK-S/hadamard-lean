/-
Order 1836 = 4 * 459, n = 17 * 27. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(9,8) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 27 of R. J. Turyn (1972, q = 53). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1836 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 17, from base sequences BS(9,8)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 8, item 1, printed code `06113 ; 1638`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 27: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 53, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/459 read as x -> (x mod 17, x mod 27). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1836_gs : HasOrder 1836` (a Hadamard matrix of order 1836 exists).
Data: four sign sequences a, b, c, d on Z/459 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
ec575a807730ff64986b0e4131e612109b48e6ca57713dda36cface821f022fc.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1836 : ℕ :=
  140913626033018589450780256677986598147792648630083606248858054374094623388978837071018915958046536306094866256292462229136413876533536703
/-- Sequence b. -/
def mB1836 : ℕ :=
  141106697334784226000931263876231988386689991194962543640860122922502292515369508429092007407459361844955589531852801354528585920164472640
/-- Sequence c. -/
def mC1836 : ℕ :=
  1054008054342326685802357886559494974142669400849312203675059274094165176781355106988478290776136186605419421413103198691912172497565984043
/-- Sequence d. -/
def mD1836 : ℕ :=
  434750721890709524010057861675127312710989546369991776266974654153749451543969988645127298865770296106871943721367235836222295150561909290

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1836_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 459 mA1836 (lo + j + 1) + agree 459 mB1836 (lo + j + 1) + agree 459 mC1836 (lo + j + 1) + agree 459 mD1836 (lo + j + 1) == 2 * 459

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1836_join {lo len c : ℕ} (h : lagsOK 459 mA1836 mB1836 mC1836 mD1836 lo = true) (hp : g1836_piece lo len = true) (hc : c = lo + len) :
    lagsOK 459 mA1836 mB1836 mC1836 mD1836 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1836_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 459 mA1836 mB1836 mC1836 mD1836 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1836_lags0 : g1836_piece 0 72 = true := by decide +kernel
theorem g1836_lags1 : g1836_piece 72 72 = true := by decide +kernel
theorem g1836_lags2 : g1836_piece 144 72 = true := by decide +kernel
theorem g1836_lags3 : g1836_piece 216 13 = true := by decide +kernel
theorem g1836_upto0 : lagsOK 459 mA1836 mB1836 mC1836 mD1836 72 = true := g1836_join (lo := 0) rfl g1836_lags0 rfl
theorem g1836_upto1 : lagsOK 459 mA1836 mB1836 mC1836 mD1836 144 = true := g1836_join (lo := 72) g1836_upto0 g1836_lags1 rfl
theorem g1836_upto2 : lagsOK 459 mA1836 mB1836 mC1836 mD1836 216 = true := g1836_join (lo := 144) g1836_upto1 g1836_lags2 rfl
theorem g1836_upto3 : lagsOK 459 mA1836 mB1836 mC1836 mD1836 229 = true := g1836_join (lo := 216) g1836_upto2 g1836_lags3 rfl
theorem g1836_guard : ((459 != 0) && maskOK 459 mA1836 && maskOK 459 mB1836 && maskOK 459 mC1836 && maskOK 459 mD1836) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1836 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1836_gs : HasOrder 1836 :=
  gsCheck_sound 459 mA1836 mB1836 mC1836 mD1836 ((Bool.and_eq_true _ _).mpr ⟨g1836_guard, g1836_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 459 (mA1836 ^^^ 2 ^ 3) mB1836 mC1836 mD1836 = false := by decide +kernel

end T3
end HC
