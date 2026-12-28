/-
Order 1508 = 4 * 377, n = 29 * 13. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(10) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 2) and the Williamson matrices of order 13 of R. J. Turyn (1972, q = 25). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1508 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 29, from Turyn-type sequences TT(10)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 2, n = 10, representative 1, printed code `0001f4a96`; the code was read through a page reader
on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv non-exclusive distribution
licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 13: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 25, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/377 read as x -> (x mod 29, x mod 13). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1508_gs : HasOrder 1508` (a Hadamard matrix of order 1508 exists).
Data: four sign sequences a, b, c, d on Z/377 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
4822d66d3fb58817f788b981922fc71985f6ac2d993d2c9b74f2bab30db98583.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1508 : ℕ :=
  80300893529859645138107062782988062224656339890900922503657550272339978142063173689860679712846679033186279501986
/-- Sequence b. -/
def mB1508 : ℕ :=
  70681625179552926890076698741194455157761198796387650840803723569409915623617863416689716448747969190785806250845
/-- Sequence c. -/
def mC1508 : ℕ :=
  206255218569452239590071152529314322326587291385838503835472809133554211805517376645731681889836350971390747095667
/-- Sequence d. -/
def mD1508 : ℕ :=
  53437309256426843474221140671247133256742393346251660442554798507633704322894117350088775665399290121698328833650

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1508_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 377 mA1508 (lo + j + 1) + agree 377 mB1508 (lo + j + 1) + agree 377 mC1508 (lo + j + 1) + agree 377 mD1508 (lo + j + 1) == 2 * 377

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1508_join {lo len c : ℕ} (h : lagsOK 377 mA1508 mB1508 mC1508 mD1508 lo = true) (hp : g1508_piece lo len = true) (hc : c = lo + len) :
    lagsOK 377 mA1508 mB1508 mC1508 mD1508 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1508_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 377 mA1508 mB1508 mC1508 mD1508 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1508_lags0 : g1508_piece 0 88 = true := by decide +kernel
theorem g1508_lags1 : g1508_piece 88 88 = true := by decide +kernel
theorem g1508_lags2 : g1508_piece 176 12 = true := by decide +kernel
theorem g1508_upto0 : lagsOK 377 mA1508 mB1508 mC1508 mD1508 88 = true := g1508_join (lo := 0) rfl g1508_lags0 rfl
theorem g1508_upto1 : lagsOK 377 mA1508 mB1508 mC1508 mD1508 176 = true := g1508_join (lo := 88) g1508_upto0 g1508_lags1 rfl
theorem g1508_upto2 : lagsOK 377 mA1508 mB1508 mC1508 mD1508 188 = true := g1508_join (lo := 176) g1508_upto1 g1508_lags2 rfl
theorem g1508_guard : ((377 != 0) && maskOK 377 mA1508 && maskOK 377 mB1508 && maskOK 377 mC1508 && maskOK 377 mD1508) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1508 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1508_gs : HasOrder 1508 :=
  gsCheck_sound 377 mA1508 mB1508 mC1508 mD1508 ((Bool.and_eq_true _ _).mpr ⟨g1508_guard, g1508_upto2⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 377 (mA1508 ^^^ 2 ^ 3) mB1508 mC1508 mD1508 = false := by decide +kernel

end T3
end HC
