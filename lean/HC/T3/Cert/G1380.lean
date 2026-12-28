/-
Order 1380 = 4 * 345, n = 3 * 115. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(2,1), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 115 of R. J. Turyn (1972, q =
229). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1380 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 3): base sequences BS(2,1), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 115: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 229, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/345 read as x -> (x mod 3, x mod 115). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1380_gs : HasOrder 1380` (a Hadamard matrix of order 1380 exists).
Data: four sign sequences a, b, c, d on Z/345 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
e4ee8eae87d1be5c6d426edbcd3f5eff0dc269fcb6c8c0727a6970a5e248d892.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1380 : ℕ :=
  66486732044541527706212932257095699093577057436967393197467408533040360692257495494485862828743204394461
/-- Sequence b. -/
def mB1380 : ℕ :=
  56527876775949476007419836309872594365907333590752582373094953217540699287877031336906124861168536340372
/-- Sequence c. -/
def mC1380 : ℕ :=
  16362362348086203098574129956845207642688426570513299754348790166798319974460695164902600680562146089405
/-- Sequence d. -/
def mD1380 : ℕ :=
  63023591464083333500692693986020059127346125209534276706147625849735859754315982580586590612490789352458

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1380_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 345 mA1380 (lo + j + 1) + agree 345 mB1380 (lo + j + 1) + agree 345 mC1380 (lo + j + 1) + agree 345 mD1380 (lo + j + 1) == 2 * 345

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1380_join {lo len c : ℕ} (h : lagsOK 345 mA1380 mB1380 mC1380 mD1380 lo = true) (hp : g1380_piece lo len = true) (hc : c = lo + len) :
    lagsOK 345 mA1380 mB1380 mC1380 mD1380 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1380_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 345 mA1380 mB1380 mC1380 mD1380 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1380_lags0 : g1380_piece 0 97 = true := by decide +kernel
theorem g1380_lags1 : g1380_piece 97 75 = true := by decide +kernel
theorem g1380_upto0 : lagsOK 345 mA1380 mB1380 mC1380 mD1380 97 = true := g1380_join (lo := 0) rfl g1380_lags0 rfl
theorem g1380_upto1 : lagsOK 345 mA1380 mB1380 mC1380 mD1380 172 = true := g1380_join (lo := 97) g1380_upto0 g1380_lags1 rfl
theorem g1380_guard : ((345 != 0) && maskOK 345 mA1380 && maskOK 345 mB1380 && maskOK 345 mC1380 && maskOK 345 mD1380) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1380 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1380_gs : HasOrder 1380 :=
  gsCheck_sound 345 mA1380 mB1380 mC1380 mD1380 ((Bool.and_eq_true _ _).mpr ⟨g1380_guard, g1380_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 345 (mA1380 ^^^ 2 ^ 3) mB1380 mC1380 mD1380 = false := by decide +kernel

end T3
end HC
