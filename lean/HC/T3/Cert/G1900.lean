/-
Order 1900 = 4 * 475, n = 19 * 25. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(10,9) printed by D. Z. Djokovic (arXiv:1002.1414, Table 3) and the
Williamson matrices of order 25 of R. J. Turyn (1972, q = 49). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1900 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 19, from base sequences BS(10,9)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 3, n = 9, item 1, printed code `01235 ; 66450`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 25: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 49, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/475 read as x -> (x mod 19, x mod 25). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1900_gs : HasOrder 1900` (a Hadamard matrix of order 1900 exists).
Data: four sign sequences a, b, c, d on Z/475 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
a107e6d54390c7b5f99743d559272a6427769d3fa68e30255d81414f18278bd7.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1900 : ℕ :=
  72917240891057736877084532258542917453004363343005990368430400922340256727176854414988470345671073716092042003618811017714070917844151431664634
/-- Sequence b. -/
def mB1900 : ℕ :=
  52375930936642229236015111870150123726420844065485237057530365942023341720120722277923336295209202004160519631986042120337894385183152322683569
/-- Sequence c. -/
def mC1900 : ℕ :=
  41114450907245306744932851578132333755747175033437940659677997534103767152222158251390212781821164281144855971860409575164385298956443676350035
/-- Sequence d. -/
def mD1900 : ℕ :=
  61809277598808829906991194401833513047436545381891452195405638969061264592493062427674164687509741447118204947411159540032580814039905253382374

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1900_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 475 mA1900 (lo + j + 1) + agree 475 mB1900 (lo + j + 1) + agree 475 mC1900 (lo + j + 1) + agree 475 mD1900 (lo + j + 1) == 2 * 475

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1900_join {lo len c : ℕ} (h : lagsOK 475 mA1900 mB1900 mC1900 mD1900 lo = true) (hp : g1900_piece lo len = true) (hc : c = lo + len) :
    lagsOK 475 mA1900 mB1900 mC1900 mD1900 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1900_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 475 mA1900 mB1900 mC1900 mD1900 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1900_lags0 : g1900_piece 0 70 = true := by decide +kernel
theorem g1900_lags1 : g1900_piece 70 70 = true := by decide +kernel
theorem g1900_lags2 : g1900_piece 140 70 = true := by decide +kernel
theorem g1900_lags3 : g1900_piece 210 27 = true := by decide +kernel
theorem g1900_upto0 : lagsOK 475 mA1900 mB1900 mC1900 mD1900 70 = true := g1900_join (lo := 0) rfl g1900_lags0 rfl
theorem g1900_upto1 : lagsOK 475 mA1900 mB1900 mC1900 mD1900 140 = true := g1900_join (lo := 70) g1900_upto0 g1900_lags1 rfl
theorem g1900_upto2 : lagsOK 475 mA1900 mB1900 mC1900 mD1900 210 = true := g1900_join (lo := 140) g1900_upto1 g1900_lags2 rfl
theorem g1900_upto3 : lagsOK 475 mA1900 mB1900 mC1900 mD1900 237 = true := g1900_join (lo := 210) g1900_upto2 g1900_lags3 rfl
theorem g1900_guard : ((475 != 0) && maskOK 475 mA1900 && maskOK 475 mB1900 && maskOK 475 mC1900 && maskOK 475 mD1900) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1900 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1900_gs : HasOrder 1900 :=
  gsCheck_sound 475 mA1900 mB1900 mC1900 mD1900 ((Bool.and_eq_true _ _).mpr ⟨g1900_guard, g1900_upto3⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 475 (mA1900 ^^^ 2 ^ 0) mB1900 mC1900 mD1900 = false := by decide +kernel

end T3
end HC
