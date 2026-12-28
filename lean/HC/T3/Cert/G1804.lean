/-
Order 1804 = 4 * 451, n = 11 * 41. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(6,5) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 41 of R. J. Turyn (1972, q = 81). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1804 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 11, from base sequences BS(6,5)): D. Z. Djokovic, Classification of base sequences
BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 5, item 1, printed code `016 ; 640`; the code is the one used for
order 836 (PDF p. 15). It was read again on the ar5iv page on 28 Dec 2026. Licence of the
paper: arXiv non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 41: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 81, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/451 read as x -> (x mod 11, x mod 41). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1804_gs : HasOrder 1804` (a Hadamard matrix of order 1804 exists).
Data: four sign sequences a, b, c, d on Z/451 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
06debe7c5f6f68fdd5f9c249bccb0b1cd9d7db266293f5efe66e32b3e8b8ca6a.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1804 : ℕ :=
  4201737321479068416719729923494839592240905333172446108712508440177748693827377094051337946560354146876083161221637859773095113026964354
/-- Sequence b. -/
def mB1804 : ℕ :=
  5339750235748646362842470807375208086855275055661802811367917568739291554572798589984064690245619109895644780355357827977231608178077981
/-- Sequence c. -/
def mC1804 : ℕ :=
  2310829646712977790595957606955884092936089684037590552034075033116559119607827863605853196411516793808435180279639639415880147455441163
/-- Sequence d. -/
def mD1804 : ℕ :=
  4580469929125686627968273871197740987970036499773619684530621160189198968252258917019199192017122004958324493603200915094838349192035434

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1804_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 451 mA1804 (lo + j + 1) + agree 451 mB1804 (lo + j + 1) + agree 451 mC1804 (lo + j + 1) + agree 451 mD1804 (lo + j + 1) == 2 * 451

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1804_join {lo len c : ℕ} (h : lagsOK 451 mA1804 mB1804 mC1804 mD1804 lo = true) (hp : g1804_piece lo len = true) (hc : c = lo + len) :
    lagsOK 451 mA1804 mB1804 mC1804 mD1804 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1804_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 451 mA1804 mB1804 mC1804 mD1804 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1804_lags0 : g1804_piece 0 74 = true := by decide +kernel
theorem g1804_lags1 : g1804_piece 74 74 = true := by decide +kernel
theorem g1804_lags2 : g1804_piece 148 74 = true := by decide +kernel
theorem g1804_lags3 : g1804_piece 222 3 = true := by decide +kernel
theorem g1804_upto0 : lagsOK 451 mA1804 mB1804 mC1804 mD1804 74 = true := g1804_join (lo := 0) rfl g1804_lags0 rfl
theorem g1804_upto1 : lagsOK 451 mA1804 mB1804 mC1804 mD1804 148 = true := g1804_join (lo := 74) g1804_upto0 g1804_lags1 rfl
theorem g1804_upto2 : lagsOK 451 mA1804 mB1804 mC1804 mD1804 222 = true := g1804_join (lo := 148) g1804_upto1 g1804_lags2 rfl
theorem g1804_upto3 : lagsOK 451 mA1804 mB1804 mC1804 mD1804 225 = true := g1804_join (lo := 222) g1804_upto2 g1804_lags3 rfl
theorem g1804_guard : ((451 != 0) && maskOK 451 mA1804 && maskOK 451 mB1804 && maskOK 451 mC1804 && maskOK 451 mD1804) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1804 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1804_gs : HasOrder 1804 :=
  gsCheck_sound 451 mA1804 mB1804 mC1804 mD1804 ((Bool.and_eq_true _ _).mpr ⟨g1804_guard, g1804_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 451 (mA1804 ^^^ 2 ^ 3) mB1804 mC1804 mD1804 = false := by decide +kernel

end T3
end HC
