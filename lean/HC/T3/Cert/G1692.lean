/-
Order 1692 = 4 * 423, n = 47 * 9. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(16) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 9 of R. J. Turyn (1972, q = 17). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1692 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 47, from Turyn-type sequences TT(16)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 16, representative 1, printed code `0000778e52de556`; the code was read through a page
reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive
distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 9: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 17, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/423 read as x -> (x mod 47, x mod 9). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1692_gs : HasOrder 1692` (a Hadamard matrix of order 1692 exists).
Data: four sign sequences a, b, c, d on Z/423 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
9e4ae0c219f069a4a2119c7dbbfc39c01cb21ea972f0cce8e10147ef1bb60045.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1692 : ℕ :=
  6674633992079133826313877180277646760772127440574434432515130154517848651402626760238086752355690738472712438887627543531996982
/-- Sequence b. -/
def mB1692 : ℕ :=
  5336656701423249699455228567575811650348697195291985885185793471160093125206938863226687534491008209006261435013643768605391049
/-- Sequence c. -/
def mC1692 : ℕ :=
  17568808579434415114287175774018470159451886807161175928593860251959918428326003229957489407792736316269389136672838133147647435
/-- Sequence d. -/
def mD1692 : ℕ :=
  5515348636176984278375128487994493318174908076885831968177678245125929513185901031680648784899169081840126910535725543256571850

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1692_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 423 mA1692 (lo + j + 1) + agree 423 mB1692 (lo + j + 1) + agree 423 mC1692 (lo + j + 1) + agree 423 mD1692 (lo + j + 1) == 2 * 423

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1692_join {lo len c : ℕ} (h : lagsOK 423 mA1692 mB1692 mC1692 mD1692 lo = true) (hp : g1692_piece lo len = true) (hc : c = lo + len) :
    lagsOK 423 mA1692 mB1692 mC1692 mD1692 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1692_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 423 mA1692 mB1692 mC1692 mD1692 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1692_lags0 : g1692_piece 0 79 = true := by decide +kernel
theorem g1692_lags1 : g1692_piece 79 79 = true := by decide +kernel
theorem g1692_lags2 : g1692_piece 158 53 = true := by decide +kernel
theorem g1692_upto0 : lagsOK 423 mA1692 mB1692 mC1692 mD1692 79 = true := g1692_join (lo := 0) rfl g1692_lags0 rfl
theorem g1692_upto1 : lagsOK 423 mA1692 mB1692 mC1692 mD1692 158 = true := g1692_join (lo := 79) g1692_upto0 g1692_lags1 rfl
theorem g1692_upto2 : lagsOK 423 mA1692 mB1692 mC1692 mD1692 211 = true := g1692_join (lo := 158) g1692_upto1 g1692_lags2 rfl
theorem g1692_guard : ((423 != 0) && maskOK 423 mA1692 && maskOK 423 mB1692 && maskOK 423 mC1692 && maskOK 423 mD1692) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1692 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1692_gs : HasOrder 1692 :=
  gsCheck_sound 423 mA1692 mB1692 mC1692 mD1692 ((Bool.and_eq_true _ _).mpr ⟨g1692_guard, g1692_upto2⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 423 (mA1692 ^^^ 2 ^ 3) mB1692 mC1692 mD1692 = false := by decide +kernel

end T3
end HC
