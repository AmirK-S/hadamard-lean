/-
Order 1068 = 4 * 267, n = 89 * 3. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from Turyn-type sequences TT(30) printed by D. Best, D. Z. Djokovic, H. Kharaghani and H.
Ramp (arXiv:1206.4107, Table 3) and the Williamson matrices of order 3 of R. J. Turyn (1972, q = 5). They are
combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel array.
Order 1068 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 89, from Turyn-type sequences TT(30)): D. Best, D. Z. Djokovic, H. Kharaghani, H.
Ramp, Turyn-type sequences: Classification, Enumeration and Construction, arXiv:1206.4107v1 (J. Combin. Designs 21
(2013) 24-35), Table 3, n = 30, representative 1, printed code `000000f70b106f9d427a25e9a9695`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 3: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 5, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/267 read as x -> (x mod 89, x mod 3). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974). Turyn-type sequences give base sequences by a map
credited there to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1068_gs : HasOrder 1068` (a Hadamard matrix of order 1068 exists).
Data: four sign sequences a, b, c, d on Z/267 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
043c378c890c9e69432ac2d45ae8e51a4e5f42c34a2d4164f9c5dadeab8c3bbd.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1068 : ℕ :=
  10840144072449831470936554919617413474559856139935591746512901516200954665017481
/-- Sequence b. -/
def mB1068 : ℕ :=
  75571556581377717334828832049607463384433080177859823763371001144078017671552886
/-- Sequence c. -/
def mC1068 : ℕ :=
  10832894723601309765784714179305875691692582026825348395687824081700153548983615
/-- Sequence d. -/
def mD1068 : ℕ :=
  128744376596913735958386720674336656797398250117164230223052582826741577478922102

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1068_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 267 mA1068 (lo + j + 1) + agree 267 mB1068 (lo + j + 1) + agree 267 mC1068 (lo + j + 1) + agree 267 mD1068 (lo + j + 1) == 2 * 267

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1068_join {lo len c : ℕ} (h : lagsOK 267 mA1068 mB1068 mC1068 mD1068 lo = true) (hp : g1068_piece lo len = true) (hc : c = lo + len) :
    lagsOK 267 mA1068 mB1068 mC1068 mD1068 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1068_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 267 mA1068 mB1068 mC1068 mD1068 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1068_lags0 : g1068_piece 0 125 = true := by decide +kernel
theorem g1068_lags1 : g1068_piece 125 8 = true := by decide +kernel
theorem g1068_upto0 : lagsOK 267 mA1068 mB1068 mC1068 mD1068 125 = true := g1068_join (lo := 0) rfl g1068_lags0 rfl
theorem g1068_upto1 : lagsOK 267 mA1068 mB1068 mC1068 mD1068 133 = true := g1068_join (lo := 125) g1068_upto0 g1068_lags1 rfl
theorem g1068_guard : ((267 != 0) && maskOK 267 mA1068 && maskOK 267 mB1068 && maskOK 267 mC1068 && maskOK 267 mD1068) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1068 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1068_gs : HasOrder 1068 :=
  gsCheck_sound 267 mA1068 mB1068 mC1068 mD1068 ((Bool.and_eq_true _ _).mpr ⟨g1068_guard, g1068_upto1⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 267 (mA1068 ^^^ 2 ^ 3) mB1068 mC1068 mD1068 = false := by decide +kernel

end T3
end HC
