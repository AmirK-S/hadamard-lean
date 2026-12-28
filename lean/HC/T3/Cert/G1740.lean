/-
Order 1740 = 4 * 435, n = 3 * 145. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(2,1), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 145 of R. J. Turyn (1972, q =
289). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1740 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 3): base sequences BS(2,1), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 145: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 289, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/435 read as x -> (x mod 3, x mod 145). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1740_gs : HasOrder 1740` (a Hadamard matrix of order 1740 exists).
Data: four sign sequences a, b, c, d on Z/435 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
78177d1c962d8ccdf5a835f8679a38e3cac6a6196f2d2595dacef8d50892b7a7.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1740 : ℕ :=
  14708631267935871934815326126223833412774437214339931529175583300419072520014830962951487522636539930657054260165248135037310565384
/-- Sequence b. -/
def mB1740 : ℕ :=
  5158238585807932273311139668448063765313096587228081677282106164746923009643598546806761436443308281757163751189343615588147785281
/-- Sequence c. -/
def mC1740 : ℕ :=
  36664742984847972937350691162829747395057001705650136262951976767978076032801799696002466288310431954222676631881714119015034333755
/-- Sequence d. -/
def mD1740 : ℕ :=
  61914340489376056325171245356394324564070563250706295432687228127706515779768867191955540318006908878700185346469749596959097112460

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1740_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 435 mA1740 (lo + j + 1) + agree 435 mB1740 (lo + j + 1) + agree 435 mC1740 (lo + j + 1) + agree 435 mD1740 (lo + j + 1) == 2 * 435

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1740_join {lo len c : ℕ} (h : lagsOK 435 mA1740 mB1740 mC1740 mD1740 lo = true) (hp : g1740_piece lo len = true) (hc : c = lo + len) :
    lagsOK 435 mA1740 mB1740 mC1740 mD1740 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1740_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 435 mA1740 mB1740 mC1740 mD1740 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1740_lags0 : g1740_piece 0 77 = true := by decide +kernel
theorem g1740_lags1 : g1740_piece 77 77 = true := by decide +kernel
theorem g1740_lags2 : g1740_piece 154 63 = true := by decide +kernel
theorem g1740_upto0 : lagsOK 435 mA1740 mB1740 mC1740 mD1740 77 = true := g1740_join (lo := 0) rfl g1740_lags0 rfl
theorem g1740_upto1 : lagsOK 435 mA1740 mB1740 mC1740 mD1740 154 = true := g1740_join (lo := 77) g1740_upto0 g1740_lags1 rfl
theorem g1740_upto2 : lagsOK 435 mA1740 mB1740 mC1740 mD1740 217 = true := g1740_join (lo := 154) g1740_upto1 g1740_lags2 rfl
theorem g1740_guard : ((435 != 0) && maskOK 435 mA1740 && maskOK 435 mB1740 && maskOK 435 mC1740 && maskOK 435 mD1740) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1740 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1740_gs : HasOrder 1740 :=
  gsCheck_sound 435 mA1740 mB1740 mC1740 mD1740 ((Bool.and_eq_true _ _).mpr ⟨g1740_guard, g1740_upto2⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 435 (mA1740 ^^^ 2 ^ 3) mB1740 mC1740 mD1740 = false := by decide +kernel

end T3
end HC
