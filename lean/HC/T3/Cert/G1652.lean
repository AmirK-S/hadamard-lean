/-
Order 1652 = 4 * 413, n = 59 * 7. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(20) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 7 of R. J. Turyn (1972, q = 13). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1652 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 59, from Turyn-type sequences TT(20)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 20, representative 1, printed code `000038e2739c7a0b695`; the code was read through a
page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive
distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 7: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 13, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/413 read as x -> (x mod 59, x mod 7). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1652_gs : HasOrder 1652` (a Hadamard matrix of order 1652 exists).
Data: four sign sequences a, b, c, d on Z/413 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
d3dbd84f941fd1035348fbfda8410847bc919c3023e4e831f9cf61cb6effdc77.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1652 : ℕ :=
  2037000471579601913723625764500485438043525649914079392050978720975453023055235299479955176477409980221992857279340285980013
/-- Sequence b. -/
def mB1652 : ℕ :=
  8093021998185653812569948528072618743005398295120338935580405874074745582104977317993464979159738140443662881339671247917714
/-- Sequence c. -/
def mC1652 : ℕ :=
  6627318163814626285451790077493444969257762636675903400710739030217407857995176405233297821363601244432493437698232588189751
/-- Sequence d. -/
def mD1652 : ℕ :=
  17569018765040836049964486085347915800770879122249853123913911236341106789267046725367998988118186211010089379627741030121654

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1652_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 413 mA1652 (lo + j + 1) + agree 413 mB1652 (lo + j + 1) + agree 413 mC1652 (lo + j + 1) + agree 413 mD1652 (lo + j + 1) == 2 * 413

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1652_join {lo len c : ℕ} (h : lagsOK 413 mA1652 mB1652 mC1652 mD1652 lo = true) (hp : g1652_piece lo len = true) (hc : c = lo + len) :
    lagsOK 413 mA1652 mB1652 mC1652 mD1652 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1652_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 413 mA1652 mB1652 mC1652 mD1652 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1652_lags0 : g1652_piece 0 81 = true := by decide +kernel
theorem g1652_lags1 : g1652_piece 81 81 = true := by decide +kernel
theorem g1652_lags2 : g1652_piece 162 44 = true := by decide +kernel
theorem g1652_upto0 : lagsOK 413 mA1652 mB1652 mC1652 mD1652 81 = true := g1652_join (lo := 0) rfl g1652_lags0 rfl
theorem g1652_upto1 : lagsOK 413 mA1652 mB1652 mC1652 mD1652 162 = true := g1652_join (lo := 81) g1652_upto0 g1652_lags1 rfl
theorem g1652_upto2 : lagsOK 413 mA1652 mB1652 mC1652 mD1652 206 = true := g1652_join (lo := 162) g1652_upto1 g1652_lags2 rfl
theorem g1652_guard : ((413 != 0) && maskOK 413 mA1652 && maskOK 413 mB1652 && maskOK 413 mC1652 && maskOK 413 mD1652) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1652 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1652_gs : HasOrder 1652 :=
  gsCheck_sound 413 mA1652 mB1652 mC1652 mD1652 ((Bool.and_eq_true _ _).mpr ⟨g1652_guard, g1652_upto2⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 413 (mA1652 ^^^ 2 ^ 0) mB1652 mC1652 mD1652 = false := by decide +kernel

end T3
end HC
