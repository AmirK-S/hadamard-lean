/-
Order 1564 = 4 * 391, n = 23 * 17. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(12,11) printed by D. Z. Djokovic (arXiv:1002.1414, Table 5) and a
Williamson set of order 17 (known: enumerated by Baumert and Hall, 1965), recomputed by a tiny search. They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1564 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 23, from base sequences BS(12,11)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 5, n = 11, item 1, printed code `011823 ; 661422`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 17: found by our own tiny exact search, meet in the middle on symmetric circulants.
Source for their existence: Baumert and Hall (1965) enumerated Williamson matrices of all odd orders up to 23, as
stated in Bright, Kotsireas, Ganesh, arXiv:1804.01172 (read in the ar5iv rendering); their paper was not read.
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/391 read as x -> (x mod 23, x mod 17). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1564_gs : HasOrder 1564` (a Hadamard matrix of order 1564 exists).
Data: four sign sequences a, b, c, d on Z/391 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
0b68c13b4891da900456fa01e13ee78b934242dde058afb9f12c8d935b3c75ff.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1564 : ℕ :=
  3649790801003075167763787420015515242880116244487982873283595677591343924727797431948488284376839719557529400109923784
/-- Sequence b. -/
def mB1564 : ℕ :=
  2240420783969520712323038592396413475882114268405331950878183921003875650908907696155229302486294707638267823567755919
/-- Sequence c. -/
def mC1564 : ℕ :=
  4144806130927365340526199635534748751772811677792696584789146337029045580195932525998558950465529339771834301520941819
/-- Sequence d. -/
def mD1564 : ℕ :=
  523998499972017795355590254551229287820120191095567853012111322634169483144716403256180995213904869975933885954536893

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1564_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 391 mA1564 (lo + j + 1) + agree 391 mB1564 (lo + j + 1) + agree 391 mC1564 (lo + j + 1) + agree 391 mD1564 (lo + j + 1) == 2 * 391

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1564_join {lo len c : ℕ} (h : lagsOK 391 mA1564 mB1564 mC1564 mD1564 lo = true) (hp : g1564_piece lo len = true) (hc : c = lo + len) :
    lagsOK 391 mA1564 mB1564 mC1564 mD1564 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1564_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 391 mA1564 mB1564 mC1564 mD1564 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1564_lags0 : g1564_piece 0 85 = true := by decide +kernel
theorem g1564_lags1 : g1564_piece 85 85 = true := by decide +kernel
theorem g1564_lags2 : g1564_piece 170 25 = true := by decide +kernel
theorem g1564_upto0 : lagsOK 391 mA1564 mB1564 mC1564 mD1564 85 = true := g1564_join (lo := 0) rfl g1564_lags0 rfl
theorem g1564_upto1 : lagsOK 391 mA1564 mB1564 mC1564 mD1564 170 = true := g1564_join (lo := 85) g1564_upto0 g1564_lags1 rfl
theorem g1564_upto2 : lagsOK 391 mA1564 mB1564 mC1564 mD1564 195 = true := g1564_join (lo := 170) g1564_upto1 g1564_lags2 rfl
theorem g1564_guard : ((391 != 0) && maskOK 391 mA1564 && maskOK 391 mB1564 && maskOK 391 mC1564 && maskOK 391 mD1564) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1564 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1564_gs : HasOrder 1564 :=
  gsCheck_sound 391 mA1564 mB1564 mC1564 mD1564 ((Bool.and_eq_true _ _).mpr ⟨g1564_guard, g1564_upto2⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 391 (mA1564 ^^^ 2 ^ 3) mB1564 mC1564 mD1564 = false := by decide +kernel

end T3
end HC
