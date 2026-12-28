/-
Order 1316 = 4 * 329, n = 47 * 7. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(16) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 7 of R. J. Turyn (1972, q = 13). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1316 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 47, from Turyn-type sequences TT(16)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 16, representative 1, printed code `0000778e52de556`; the code was read through a page
reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive
distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 7: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 13, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/329 read as x -> (x mod 47, x mod 7). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1316_gs : HasOrder 1316` (a Hadamard matrix of order 1316 exists).
Data: four sign sequences a, b, c, d on Z/329 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
38134cc42f42356e006c46d6f20e7fef25f6e37bcb8412937a51b84baa0c1571.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1316 : ℕ :=
  258996883390421472512619251581862520940748605349740414462469621242768549469069644516974881018975245
/-- Sequence b. -/
def mB1316 : ℕ :=
  341032135882150842646243237279625458150073134498892745631783210016946648084965740947958128655166450
/-- Sequence c. -/
def mC1316 : ℕ :=
  504983373061485153871546727810498670640670108714671190005286969284202945185313312462943454111545687
/-- Sequence d. -/
def mD1316 : ℕ :=
  1062564630516518063659549546920291891994904113534488791250868421073281566873207467437279921667733974

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1316_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 329 mA1316 (lo + j + 1) + agree 329 mB1316 (lo + j + 1) + agree 329 mC1316 (lo + j + 1) + agree 329 mD1316 (lo + j + 1) == 2 * 329

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1316_join {lo len c : ℕ} (h : lagsOK 329 mA1316 mB1316 mC1316 mD1316 lo = true) (hp : g1316_piece lo len = true) (hc : c = lo + len) :
    lagsOK 329 mA1316 mB1316 mC1316 mD1316 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1316_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 329 mA1316 mB1316 mC1316 mD1316 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1316_lags0 : g1316_piece 0 101 = true := by decide +kernel
theorem g1316_lags1 : g1316_piece 101 63 = true := by decide +kernel
theorem g1316_upto0 : lagsOK 329 mA1316 mB1316 mC1316 mD1316 101 = true := g1316_join (lo := 0) rfl g1316_lags0 rfl
theorem g1316_upto1 : lagsOK 329 mA1316 mB1316 mC1316 mD1316 164 = true := g1316_join (lo := 101) g1316_upto0 g1316_lags1 rfl
theorem g1316_guard : ((329 != 0) && maskOK 329 mA1316 && maskOK 329 mB1316 && maskOK 329 mC1316 && maskOK 329 mD1316) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1316 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1316_gs : HasOrder 1316 :=
  gsCheck_sound 329 mA1316 mB1316 mC1316 mD1316 ((Bool.and_eq_true _ _).mpr ⟨g1316_guard, g1316_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 329 (mA1316 ^^^ 2 ^ 0) mB1316 mC1316 mD1316 = false := by decide +kernel

end T3
end HC
