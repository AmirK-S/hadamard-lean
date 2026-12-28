/-
Order 1780 = 4 * 445, n = 89 * 5. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(30) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 5 of R. J. Turyn (1972, q = 9). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1780 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 89, from Turyn-type sequences TT(30)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 30, representative 1, printed code `000000f70b106f9d427a25e9a9695`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 5: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 9, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/445 read as x -> (x mod 89, x mod 5). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1780_gs : HasOrder 1780` (a Hadamard matrix of order 1780 exists).
Data: four sign sequences a, b, c, d on Z/445 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
9696f140c9067d64ddd1547be76fe710c1b327f8387401a5f6fc8974e605d080.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1780 : ℕ :=
  24215539614693196336772611530314685028645705971199920827345457713697164783822646440663685607340452474391562697539772373571903182424350
/-- Sequence b. -/
def mB1780 : ℕ :=
  18028015893074222887831183877527859784014176913596169506876503982249822653914524840768663645361105362713245726334841256051095725061857
/-- Sequence c. -/
def mC1780 : ℕ :=
  76878367536785702446614162836434216421811274383217836393364899578341904588597643741713883245772765672890890440026386890272966097501363
/-- Sequence d. -/
def mD1780 : ℕ :=
  31881301638714912539373091959091938570943557868617182929677312518495373473148913693870806444746505695254649503094782553044388461115538

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1780_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 445 mA1780 (lo + j + 1) + agree 445 mB1780 (lo + j + 1) + agree 445 mC1780 (lo + j + 1) + agree 445 mD1780 (lo + j + 1) == 2 * 445

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1780_join {lo len c : ℕ} (h : lagsOK 445 mA1780 mB1780 mC1780 mD1780 lo = true) (hp : g1780_piece lo len = true) (hc : c = lo + len) :
    lagsOK 445 mA1780 mB1780 mC1780 mD1780 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1780_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 445 mA1780 mB1780 mC1780 mD1780 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1780_lags0 : g1780_piece 0 75 = true := by decide +kernel
theorem g1780_lags1 : g1780_piece 75 75 = true := by decide +kernel
theorem g1780_lags2 : g1780_piece 150 72 = true := by decide +kernel
theorem g1780_upto0 : lagsOK 445 mA1780 mB1780 mC1780 mD1780 75 = true := g1780_join (lo := 0) rfl g1780_lags0 rfl
theorem g1780_upto1 : lagsOK 445 mA1780 mB1780 mC1780 mD1780 150 = true := g1780_join (lo := 75) g1780_upto0 g1780_lags1 rfl
theorem g1780_upto2 : lagsOK 445 mA1780 mB1780 mC1780 mD1780 222 = true := g1780_join (lo := 150) g1780_upto1 g1780_lags2 rfl
theorem g1780_guard : ((445 != 0) && maskOK 445 mA1780 && maskOK 445 mB1780 && maskOK 445 mC1780 && maskOK 445 mD1780) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1780 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1780_gs : HasOrder 1780 :=
  gsCheck_sound 445 mA1780 mB1780 mC1780 mD1780 ((Bool.and_eq_true _ _).mpr ⟨g1780_guard, g1780_upto2⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 445 (mA1780 ^^^ 2 ^ 3) mB1780 mC1780 mD1780 = false := by decide +kernel

end T3
end HC
