/-
Order 1340 = 4 * 335, n = 67 * 5. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2). Who settled
order 1340 was not traced. The matrix is assembled from base
sequences BS(34,33) printed by D. Z. Djokovic (arXiv:1003.1454,
Table 7) and the Williamson matrices of order 5 of R. J. Turyn
(1972, q = 9). They are combined by the classical theorem of
Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1340 is a classical, known order,
and none of these ingredients is ours. Ours is only the assembly
by script and the check. Source of the T-sequences (length 67,
from base sequences BS(34,33)): D. Z. Djokovic, On the base
sequence conjecture, arXiv:1003.1454v1 (Discrete Math. 310 (2010)
1956-1964), Table 7, n = 33, item 1-1, printed code
`01643272281847733 ; 64437112182612640`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering); PDF p.
15; the column is headed A & B; C & D; the encoding is explained
in section 2, p. 3; the exact check of the base sequences passes.
Licence of the paper: arXiv non-exclusive distribution licence
1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 5: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 9, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated
in E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/335 read as x -> (x mod 67, x mod 5). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical
map, credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script and the check are ours. They are not new
mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of
HC/T3/Checker.lean.
Theorem `HC.T3.cert_1340_gs : HasOrder 1340` (a Hadamard matrix of order 1340 exists).
Data: four sign sequences a, b, c, d on Z/335 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
24af824083fe7df40a01ab093322950c4dcd4c51809b6ed6b40898f186ec2eb6.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1340 : ℕ :=
  35897228086645163787610140208429162861179318361649488140258330732884237419451670316377190713376805262
/-- Sequence b. -/
def mB1340 : ℕ :=
  61837450254738799791291226880604327763602189997437483057877793708586726820866641304320174119682383769
/-- Sequence c. -/
def mC1340 : ℕ :=
  8730773870294941405410925422395084375286269558903528591203181258180941710834375917670584915577545731
/-- Sequence d. -/
def mD1340 : ℕ :=
  37512487016642310131277736305980595726345314522602791128134704085179958254409683568321750844300644810

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1340_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 335 mA1340 (lo + j + 1) + agree 335 mB1340 (lo + j + 1) + agree 335 mC1340 (lo + j + 1) + agree 335 mD1340 (lo + j + 1) == 2 * 335

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1340_join {lo len c : ℕ} (h : lagsOK 335 mA1340 mB1340 mC1340 mD1340 lo = true) (hp : g1340_piece lo len = true) (hc : c = lo + len) :
    lagsOK 335 mA1340 mB1340 mC1340 mD1340 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1340_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 335 mA1340 mB1340 mC1340 mD1340 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1340_lags0 : g1340_piece 0 100 = true := by decide +kernel
theorem g1340_lags1 : g1340_piece 100 67 = true := by decide +kernel
theorem g1340_upto0 : lagsOK 335 mA1340 mB1340 mC1340 mD1340 100 = true := g1340_join (lo := 0) rfl g1340_lags0 rfl
theorem g1340_upto1 : lagsOK 335 mA1340 mB1340 mC1340 mD1340 167 = true := g1340_join (lo := 100) g1340_upto0 g1340_lags1 rfl
theorem g1340_guard : ((335 != 0) && maskOK 335 mA1340 && maskOK 335 mB1340 && maskOK 335 mC1340 && maskOK 335 mD1340) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1340 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1340_gs : HasOrder 1340 :=
  gsCheck_sound 335 mA1340 mB1340 mC1340 mD1340 ((Bool.and_eq_true _ _).mpr ⟨g1340_guard, g1340_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 335 (mA1340 ^^^ 2 ^ 0) mB1340 mC1340 mD1340 = false := by decide +kernel

end T3
end HC
