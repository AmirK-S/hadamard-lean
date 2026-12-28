/-
Order 1972 = 4 * 493, n = 29 * 17. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(10) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 2) and a Williamson set of order 17 (known: enumerated by Baumert and Hall, 1965),
recomputed by a tiny search. They are combined by the classical theorem of Cooper and Wallis, and the four
circulants go into the Goethals-Seidel array. Order 1972 is a classical, known order, and none of these ingredients
is ours.
Source of the T-sequences (length 29, from Turyn-type sequences TT(10)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 2, n = 10, representative 1, printed code `0001f4a96`; the code was read through a page reader
on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive distribution
licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 17: found by our own tiny exact search, meet in the middle on symmetric circulants.
Source for their existence: Baumert and Hall (1965) enumerated Williamson matrices of all odd orders up to 23, as
stated in Bright, Kotsireas, Ganesh, arXiv:1804.01172 (read in the ar5iv rendering); their paper was not read.
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/493 read as x -> (x mod 29, x mod 17). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1972_gs : HasOrder 1972` (a Hadamard matrix of order 1972 exists).
Data: four sign sequences a, b, c, d on Z/493 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
0253d414402307072c312be19437f745681229f71d2da229837fb1feca391bde.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1972 : ℕ :=
  3043359961166222653444509435603574067200039017561458956721458979474669657723180374299126379803204951751617023046258954388127898848074903816142204848
/-- Sequence b. -/
def mB1972 : ℕ :=
  17745223386516703354156733853700825421750157776582119747686268772435974891422067365216276677482264198248374154198824004963005032259815822498337029223
/-- Sequence c. -/
def mC1972 : ℕ :=
  1833137585173308111818189079962294056687424849382353088068672117536983975987230221689016709940587724909727839806939565618733444113296275424644482067
/-- Sequence d. -/
def mD1972 : ℕ :=
  18935434775309541820699041350368294140924791503750955560341987694208918501910130631550174428331520358002325318329904631950625789911655051819435595717

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1972_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 493 mA1972 (lo + j + 1) + agree 493 mB1972 (lo + j + 1) + agree 493 mC1972 (lo + j + 1) + agree 493 mD1972 (lo + j + 1) == 2 * 493

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1972_join {lo len c : ℕ} (h : lagsOK 493 mA1972 mB1972 mC1972 mD1972 lo = true) (hp : g1972_piece lo len = true) (hc : c = lo + len) :
    lagsOK 493 mA1972 mB1972 mC1972 mD1972 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1972_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 493 mA1972 mB1972 mC1972 mD1972 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1972_lags0 : g1972_piece 0 67 = true := by decide +kernel
theorem g1972_lags1 : g1972_piece 67 67 = true := by decide +kernel
theorem g1972_lags2 : g1972_piece 134 67 = true := by decide +kernel
theorem g1972_lags3 : g1972_piece 201 45 = true := by decide +kernel
theorem g1972_upto0 : lagsOK 493 mA1972 mB1972 mC1972 mD1972 67 = true := g1972_join (lo := 0) rfl g1972_lags0 rfl
theorem g1972_upto1 : lagsOK 493 mA1972 mB1972 mC1972 mD1972 134 = true := g1972_join (lo := 67) g1972_upto0 g1972_lags1 rfl
theorem g1972_upto2 : lagsOK 493 mA1972 mB1972 mC1972 mD1972 201 = true := g1972_join (lo := 134) g1972_upto1 g1972_lags2 rfl
theorem g1972_upto3 : lagsOK 493 mA1972 mB1972 mC1972 mD1972 246 = true := g1972_join (lo := 201) g1972_upto2 g1972_lags3 rfl
theorem g1972_guard : ((493 != 0) && maskOK 493 mA1972 && maskOK 493 mB1972 && maskOK 493 mC1972 && maskOK 493 mD1972) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1972 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1972_gs : HasOrder 1972 :=
  gsCheck_sound 493 mA1972 mB1972 mC1972 mD1972 ((Bool.and_eq_true _ _).mpr ⟨g1972_guard, g1972_upto3⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 493 (mA1972 ^^^ 2 ^ 0) mB1972 mC1972 mD1972 = false := by decide +kernel

end T3
end HC
