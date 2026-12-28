/-
Order 1012 = 4 * 253, n = 23 * 11. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(12,11) printed by D. Z. Djokovic (arXiv:1002.1414, Table 5) and a
Williamson set of order 11 (known: enumerated by Baumert and Hall, 1965), recomputed by a tiny search. They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1012 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 23, from base sequences BS(12,11)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 5, n = 11, item 1, printed code `011823 ; 661422`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 11: found by our own tiny exact search, meet in the middle on symmetric circulants.
Source for their existence: Baumert and Hall (1965) enumerated Williamson matrices of all odd orders up to 23, as
stated in Bright, Kotsireas, Ganesh, arXiv:1804.01172 (read in the ar5iv rendering); their paper was not read.
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/253 read as x -> (x mod 23, x mod 11). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1012_gs : HasOrder 1012` (a Hadamard matrix of order 1012 exists).
Data: four sign sequences a, b, c, d on Z/253 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
2aec3903c1142bcc950fac2f436506dd195f31c8e8b53a98fc5ec0aaf7dd61fb.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1012 : ℕ :=
  6011159945116685587064140701213834314102395994497845093815138008687524565320
/-- Sequence b. -/
def mB1012 : ℕ :=
  1402218191939849793896189101261765045273340646726904272885107446252163379893
/-- Sequence c. -/
def mC1012 : ℕ :=
  12214853760996290957796239732396786985841230559528380239250623727446048443213
/-- Sequence d. -/
def mD1012 : ℕ :=
  9651944149990369990022943002942365464189438479589617770149974947071688302769

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1012_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 253 mA1012 (lo + j + 1) + agree 253 mB1012 (lo + j + 1) + agree 253 mC1012 (lo + j + 1) + agree 253 mD1012 (lo + j + 1) == 2 * 253

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1012_join {lo len c : ℕ} (h : lagsOK 253 mA1012 mB1012 mC1012 mD1012 lo = true) (hp : g1012_piece lo len = true) (hc : c = lo + len) :
    lagsOK 253 mA1012 mB1012 mC1012 mD1012 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1012_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 253 mA1012 mB1012 mC1012 mD1012 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1012_lags0 : g1012_piece 0 126 = true := by decide +kernel
theorem g1012_upto0 : lagsOK 253 mA1012 mB1012 mC1012 mD1012 126 = true := g1012_join (lo := 0) rfl g1012_lags0 rfl
theorem g1012_guard : ((253 != 0) && maskOK 253 mA1012 && maskOK 253 mB1012 && maskOK 253 mC1012 && maskOK 253 mD1012) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1012 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1012_gs : HasOrder 1012 :=
  gsCheck_sound 253 mA1012 mB1012 mC1012 mD1012 ((Bool.and_eq_true _ _).mpr ⟨g1012_guard, g1012_upto0⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 253 (mA1012 ^^^ 2 ^ 3) mB1012 mC1012 mD1012 = false := by decide +kernel

end T3
end HC
