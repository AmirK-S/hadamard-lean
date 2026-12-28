/-
Order 1476 = 4 * 369, n = 9 * 41. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(5,4), classical (classified by D. Z. Djokovic, arXiv:1002.1414),
recomputed by a tiny search, and the Williamson matrices of order 41 of R. J. Turyn (1972, q = 81). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1476 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 9): base sequences BS(5,4), found by our own tiny exact search, not read from a
table. Their existence is classical: arXiv:1002.1414 classifies BS(n+1,n) for n <= 30.
Williamson matrices of order 41: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 81, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/369 read as x -> (x mod 9, x mod 41). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1476_gs : HasOrder 1476` (a Hadamard matrix of order 1476 exists).
Data: four sign sequences a, b, c, d on Z/369 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
2f875204169dd9a43594510b16147eb6dc6258ef5a46be09da524eb3f5c49d8d.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1476 : ℕ :=
  871907272682604809222074494572051469740806186792375236985330727446784422235968879441860680983551347721786060346
/-- Sequence b. -/
def mB1476 : ℕ :=
  1033694614758773767214313860851149823286052188032819534208623188449216689326703132884371608751020801878867769585
/-- Sequence c. -/
def mC1476 : ℕ :=
  509775067840904162111956707223543446814939851142959946027151282363658494570747894112221646920964604281092135571
/-- Sequence d. -/
def mD1476 : ℕ :=
  1159199945254594570422129321110435058090143549365965317208557175819447115121780703557782102690428599537210962854

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1476_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 369 mA1476 (lo + j + 1) + agree 369 mB1476 (lo + j + 1) + agree 369 mC1476 (lo + j + 1) + agree 369 mD1476 (lo + j + 1) == 2 * 369

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1476_join {lo len c : ℕ} (h : lagsOK 369 mA1476 mB1476 mC1476 mD1476 lo = true) (hp : g1476_piece lo len = true) (hc : c = lo + len) :
    lagsOK 369 mA1476 mB1476 mC1476 mD1476 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1476_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 369 mA1476 mB1476 mC1476 mD1476 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1476_lags0 : g1476_piece 0 90 = true := by decide +kernel
theorem g1476_lags1 : g1476_piece 90 90 = true := by decide +kernel
theorem g1476_lags2 : g1476_piece 180 4 = true := by decide +kernel
theorem g1476_upto0 : lagsOK 369 mA1476 mB1476 mC1476 mD1476 90 = true := g1476_join (lo := 0) rfl g1476_lags0 rfl
theorem g1476_upto1 : lagsOK 369 mA1476 mB1476 mC1476 mD1476 180 = true := g1476_join (lo := 90) g1476_upto0 g1476_lags1 rfl
theorem g1476_upto2 : lagsOK 369 mA1476 mB1476 mC1476 mD1476 184 = true := g1476_join (lo := 180) g1476_upto1 g1476_lags2 rfl
theorem g1476_guard : ((369 != 0) && maskOK 369 mA1476 && maskOK 369 mB1476 && maskOK 369 mC1476 && maskOK 369 mD1476) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1476 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1476_gs : HasOrder 1476 :=
  gsCheck_sound 369 mA1476 mB1476 mC1476 mD1476 ((Bool.and_eq_true _ _).mpr ⟨g1476_guard, g1476_upto2⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 369 (mA1476 ^^^ 2 ^ 0) mB1476 mC1476 mD1476 = false := by decide +kernel

end T3
end HC
