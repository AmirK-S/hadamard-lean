/-
Order 1220 = 4 * 305, n = 5 * 61. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(3,2), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 61 of R. J. Turyn (1972, q =
121). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1220 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 5): base sequences BS(3,2), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 61: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 121, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/305 read as x -> (x mod 5, x mod 61). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1220_gs : HasOrder 1220` (a Hadamard matrix of order 1220 exists).
Data: four sign sequences a, b, c, d on Z/305 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
8c5734209cbf1d7e3154aa16e9ed2f70287c5bcd345d31c28409f670152c9c58.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1220 : ℕ :=
  46481223383704110289850693945510227752505034559392287440095751858558245102292542006997533324
/-- Sequence b. -/
def mB1220 : ℕ :=
  44382459165741449253946681886093719722566593036134801208394869402771586056837207342125567727
/-- Sequence c. -/
def mC1220 : ℕ :=
  50844981671466859342283989493022088691551447602744677709517501064134049996239223570135773263
/-- Sequence d. -/
def mD1220 : ℕ :=
  8298754700752971396061142652568879246632084145097404945157804480381936914420698372345791442

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1220_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 305 mA1220 (lo + j + 1) + agree 305 mB1220 (lo + j + 1) + agree 305 mC1220 (lo + j + 1) + agree 305 mD1220 (lo + j + 1) == 2 * 305

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1220_join {lo len c : ℕ} (h : lagsOK 305 mA1220 mB1220 mC1220 mD1220 lo = true) (hp : g1220_piece lo len = true) (hc : c = lo + len) :
    lagsOK 305 mA1220 mB1220 mC1220 mD1220 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1220_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 305 mA1220 mB1220 mC1220 mD1220 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1220_lags0 : g1220_piece 0 109 = true := by decide +kernel
theorem g1220_lags1 : g1220_piece 109 43 = true := by decide +kernel
theorem g1220_upto0 : lagsOK 305 mA1220 mB1220 mC1220 mD1220 109 = true := g1220_join (lo := 0) rfl g1220_lags0 rfl
theorem g1220_upto1 : lagsOK 305 mA1220 mB1220 mC1220 mD1220 152 = true := g1220_join (lo := 109) g1220_upto0 g1220_lags1 rfl
theorem g1220_guard : ((305 != 0) && maskOK 305 mA1220 && maskOK 305 mB1220 && maskOK 305 mC1220 && maskOK 305 mD1220) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1220 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1220_gs : HasOrder 1220 :=
  gsCheck_sound 305 mA1220 mB1220 mC1220 mD1220 ((Bool.and_eq_true _ _).mpr ⟨g1220_guard, g1220_upto1⟩)

/-- Negative control: entry 5 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 305 (mA1220 ^^^ 2 ^ 5) mB1220 mC1220 mD1220 = false := by decide +kernel

end T3
end HC
