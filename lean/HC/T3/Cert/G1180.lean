/-
Order 1180 = 4 * 295, n = 59 * 5. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(20) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 5 of R. J. Turyn (1972, q = 9). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1180 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 59, from Turyn-type sequences TT(20)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 20, representative 1, printed code `000038e2739c7a0b695`; the code was read through a
page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive
distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 5: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 9, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/295 read as x -> (x mod 59, x mod 5). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1180_gs : HasOrder 1180` (a Hadamard matrix of order 1180 exists).
Data: four sign sequences a, b, c, d on Z/295 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
d3979b14725b11c167397982623c51912caa517a7a1004cd7a5f22c00d4e6693.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1180 : ℕ :=
  16315270720921864698434349999801646137175712820570080695435685228127499399611974156732430
/-- Sequence b. -/
def mB1180 : ℕ :=
  12569865805025891551648052673820096911915359791819360544535209631247163763166160762779633
/-- Sequence c. -/
def mC1180 : ℕ :=
  55074558343671852325216781303954547547889786339681956554372144643468324001451888361897379
/-- Sequence d. -/
def mD1180 : ℕ :=
  22338852506649382412178366194010849930868716835647424643323069034729526633994668990331266

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1180_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 295 mA1180 (lo + j + 1) + agree 295 mB1180 (lo + j + 1) + agree 295 mC1180 (lo + j + 1) + agree 295 mD1180 (lo + j + 1) == 2 * 295

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1180_join {lo len c : ℕ} (h : lagsOK 295 mA1180 mB1180 mC1180 mD1180 lo = true) (hp : g1180_piece lo len = true) (hc : c = lo + len) :
    lagsOK 295 mA1180 mB1180 mC1180 mD1180 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1180_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 295 mA1180 mB1180 mC1180 mD1180 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1180_lags0 : g1180_piece 0 113 = true := by decide +kernel
theorem g1180_lags1 : g1180_piece 113 34 = true := by decide +kernel
theorem g1180_upto0 : lagsOK 295 mA1180 mB1180 mC1180 mD1180 113 = true := g1180_join (lo := 0) rfl g1180_lags0 rfl
theorem g1180_upto1 : lagsOK 295 mA1180 mB1180 mC1180 mD1180 147 = true := g1180_join (lo := 113) g1180_upto0 g1180_lags1 rfl
theorem g1180_guard : ((295 != 0) && maskOK 295 mA1180 && maskOK 295 mB1180 && maskOK 295 mC1180 && maskOK 295 mD1180) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1180 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1180_gs : HasOrder 1180 :=
  gsCheck_sound 295 mA1180 mB1180 mC1180 mD1180 ((Bool.and_eq_true _ _).mpr ⟨g1180_guard, g1180_upto1⟩)

/-- Negative control: entry 2 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 295 (mA1180 ^^^ 2 ^ 2) mB1180 mC1180 mD1180 = false := by decide +kernel

end T3
end HC
