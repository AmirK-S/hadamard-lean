/-
Order 1036 = 4 * 259, n = 7 * 37. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(4,3), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 37 of R. J. Turyn (1972, q =
73). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1036 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 7): base sequences BS(4,3), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 37: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 73, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/259 read as x -> (x mod 7, x mod 37). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1036_gs : HasOrder 1036` (a Hadamard matrix of order 1036 exists).
Data: four sign sequences a, b, c, d on Z/259 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
ddc23932f09b38bc2a19c9558da594063241438fecb66ede5d846b0eed6b7409.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1036 : ℕ :=
  831198630742297214145070844179106063709864597074396599051043470175844559836676
/-- Sequence b. -/
def mB1036 : ℕ :=
  604971198669395442530264396538067437616180979717323798670622830367952436004517
/-- Sequence c. -/
def mC1036 : ℕ :=
  400038187183011464088010475971679791090592754523069007254527353114408878133465
/-- Sequence d. -/
def mD1036 : ℕ :=
  766999300413447657768276282492612248368697505657034272901057477946300292628358

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1036_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 259 mA1036 (lo + j + 1) + agree 259 mB1036 (lo + j + 1) + agree 259 mC1036 (lo + j + 1) + agree 259 mD1036 (lo + j + 1) == 2 * 259

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1036_join {lo len c : ℕ} (h : lagsOK 259 mA1036 mB1036 mC1036 mD1036 lo = true) (hp : g1036_piece lo len = true) (hc : c = lo + len) :
    lagsOK 259 mA1036 mB1036 mC1036 mD1036 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1036_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 259 mA1036 mB1036 mC1036 mD1036 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1036_lags0 : g1036_piece 0 129 = true := by decide +kernel
theorem g1036_upto0 : lagsOK 259 mA1036 mB1036 mC1036 mD1036 129 = true := g1036_join (lo := 0) rfl g1036_lags0 rfl
theorem g1036_guard : ((259 != 0) && maskOK 259 mA1036 && maskOK 259 mB1036 && maskOK 259 mC1036 && maskOK 259 mD1036) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1036 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1036_gs : HasOrder 1036 :=
  gsCheck_sound 259 mA1036 mB1036 mC1036 mD1036 ((Bool.and_eq_true _ _).mpr ⟨g1036_guard, g1036_upto0⟩)

/-- Negative control: entry 2 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 259 (mA1036 ^^^ 2 ^ 2) mB1036 mC1036 mD1036 = false := by decide +kernel

end T3
end HC
