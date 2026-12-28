/-
Order 1212 = 4 * 303, n = 101 * 3. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2). By our reading notes, M. Cati and D. V. Pasechnik
(arXiv:2411.18897) credit order 1212 to Djokovic and Kotsireas; they cite D. Z. Djokovic and I. S. Kotsireas, A class
of cyclic (v; k1, k2, k3; lambda) difference families with v = 3 (mod 4) a prime, Special Matrices 4 (2016) 317-325,
which was not read (303 is not a prime, so that title does not explain the order by itself).
The matrix is assembled from Turyn-type sequences TT(34) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, section 4) and the Williamson matrices of order 3 of R. J. Turyn (1972, q = 5). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1212 is a classical, known order, and none of these ingredients is ours. Ours is only the assembly by script
and the check.
Source of the T-sequences (length 101, from Turyn-type sequences TT(34)): D. Best, D. Z. Djokovic, H. Kharaghani,
H. Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1, section 4, the
fifth of the six encoded sequences (n = 34 by its place in the list and its length), printed code
`052351540cf016cfbe5809958b32825bc`; the code was read through a page reader on 28 Dec 2026 (ar5iv rendering, so no
PDF page number). The paper says that the TT(n) for n = 26, 28, 30, 32, 34 were constructed by S. Kounias and K.
Sotirakoglou, Construction of orthogonal sequences, Proc. 14th Greek Stat. Conf. 2001, 229-236 (in Greek, not read).
The printed code omits the last digit, which is always 1. Licence of the paper: arXiv non-exclusive distribution
licence 1.0; only the short printed codes
were typed, with credit.
Williamson matrices of order 3: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 5, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated
in E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/303 read as x -> (x mod 101, x mod 3). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical
map, credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a
map credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script and the check are ours. They are not new
mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of
HC/T3/Checker.lean.
Theorem `HC.T3.cert_1212_gs : HasOrder 1212` (a Hadamard matrix of order 1212 exists).
Data: four sign sequences a, b, c, d on Z/303 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
3c9947d392135cc9a7cf13c78dd50a576894767690a965de214d28f234a0b58b.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1212 : ℕ :=
  4092155910367396836764212051750818712563420840612702901286097392144743250055200509851547205
/-- Sequence b. -/
def mB1212 : ℕ :=
  5100975184798605809480802253978222500470835125299004397040485322364031461976527235213478330
/-- Sequence c. -/
def mC1212 : ℕ :=
  4092154939667770850850284977558086125800355399260695854549279196815788610054547442979593203
/-- Sequence d. -/
def mD1212 : ℕ :=
  8867288299581929712304386053893816945549984185660790749157540387298179322821389984382634426

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1212_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 303 mA1212 (lo + j + 1) + agree 303 mB1212 (lo + j + 1) + agree 303 mC1212 (lo + j + 1) + agree 303 mD1212 (lo + j + 1) == 2 * 303

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1212_join {lo len c : ℕ} (h : lagsOK 303 mA1212 mB1212 mC1212 mD1212 lo = true) (hp : g1212_piece lo len = true) (hc : c = lo + len) :
    lagsOK 303 mA1212 mB1212 mC1212 mD1212 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1212_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 303 mA1212 mB1212 mC1212 mD1212 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1212_lags0 : g1212_piece 0 110 = true := by decide +kernel
theorem g1212_lags1 : g1212_piece 110 41 = true := by decide +kernel
theorem g1212_upto0 : lagsOK 303 mA1212 mB1212 mC1212 mD1212 110 = true := g1212_join (lo := 0) rfl g1212_lags0 rfl
theorem g1212_upto1 : lagsOK 303 mA1212 mB1212 mC1212 mD1212 151 = true := g1212_join (lo := 110) g1212_upto0 g1212_lags1 rfl
theorem g1212_guard : ((303 != 0) && maskOK 303 mA1212 && maskOK 303 mB1212 && maskOK 303 mC1212 && maskOK 303 mD1212) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1212 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1212_gs : HasOrder 1212 :=
  gsCheck_sound 303 mA1212 mB1212 mC1212 mD1212 ((Bool.and_eq_true _ _).mpr ⟨g1212_guard, g1212_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 303 (mA1212 ^^^ 2 ^ 0) mB1212 mC1212 mD1212 = false := by decide +kernel

end T3
end HC
