/-
The order-8 matrices and the split tables of order 16, for the cell of Cell.lean, with their relations.
Formalises sections 1 and 2 (finite part) of Puniru, "Real Hadamard orders with a prescribed odd part", v1.0,
Part IV, pp. 19-20; credit for the construction: Puniru, and H. Verma, arXiv:2612.27940, for the
matrices of type `U, P, C, F` (ours are those of HC.Attack.Skew.Base, found by our own search; they satisfy
the extra relation `F Fᵀ = 16 - P C` needed here).
Order 8: NOT the matrices printed in the paper. `V` is the skew matrix built on the squares modulo 7; `B, H, S`
were found by our own search (linear algebra and enumeration of signs, 3 seconds), which follows the recipe
printed on p. 20 of the paper. Only the relations proved below are used.
-/
import HC.Attack.Skew.Base

open Matrix

namespace HC.SkewLinear.Data

open Skew.BaseData (ofRows dot mul_eq mul_eq_smul_one mul_eq_mul mul_eq_neg_mul)

/-- Order 8 matrix read from a table of rows. -/
def ofRows8 (T : List (List ℤ)) : Matrix (Fin 8) (Fin 8) ℤ := fun i j => (T.getD i.val []).getD j.val 0

/-- Entry `(i, j)` of a product of order 8, as an explicit sum. -/
def dot8 (A B : Matrix (Fin 8) (Fin 8) ℤ) (i j : Fin 8) : ℤ :=
  (A i 0 * B 0 j + (A i 1 * B 1 j + (A i 2 * B 2 j + (A i 3 * B 3 j +
  (A i 4 * B 4 j + (A i 5 * B 5 j + (A i 6 * B 6 j + (A i 7 * B 7 j + 0))))))))

theorem mul_eq8 (A B : Matrix (Fin 8) (Fin 8) ℤ) (i j : Fin 8) : (A * B) i j = dot8 A B i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  rfl

theorem mul_eq_smul_one8 {A B : Matrix (Fin 8) (Fin 8) ℤ} {c : ℤ}
    (h : ∀ i j, dot8 A B i j = if i = j then c else 0) : A * B = c • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j
  rw [mul_eq8, h, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

theorem mul_eq_mul8 {A B C D : Matrix (Fin 8) (Fin 8) ℤ} (h : ∀ i j, dot8 A B i j = dot8 C D i j) :
    A * B = C * D := by
  ext i j
  rw [mul_eq8, mul_eq8, h]

theorem mul_eq_neg_mul8 {A B C D : Matrix (Fin 8) (Fin 8) ℤ} (h : ∀ i j, dot8 A B i j = -dot8 C D i j) :
    A * B = -(C * D) := by
  ext i j
  rw [Matrix.neg_apply, mul_eq8, mul_eq8, h]

/-- Boolean test "is a sign", on plain integers. -/
def pmB (x : ℤ) : Bool := x == 1 || x == -1

/-- Boolean test "exactly one is non-zero, and it is a sign". -/
def oneB (x y : ℤ) : Bool := (pmB x && y == 0) || (x == 0 && pmB y)

theorem pmB_iff {x : ℤ} : pmB x = true ↔ x = 1 ∨ x = -1 := by simp [pmB]

theorem oneB_iff {x y : ℤ} :
    oneB x y = true ↔ ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by simp [oneB, pmB]

theorem mul_eq_zero {A B : Matrix (Fin 16) (Fin 16) ℤ} (h : ∀ i j, dot A B i j = 0) : A * B = 0 := by
  ext i j
  rw [mul_eq, h, Matrix.zero_apply]

theorem mul_eq_two_smul {A B C D : Matrix (Fin 16) (Fin 16) ℤ} (h : ∀ i j, dot A B i j = 2 * dot C D i j) :
    A * B = (2 : ℤ) • (C * D) := by
  ext i j
  rw [Matrix.smul_apply, mul_eq, mul_eq, h, smul_eq_mul]

/-- `(P - C) / 2`, the operator `L00 = p Π0` of Part IV, times 4. -/
def L0 : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [0, 0, 0, -1, 1, 1, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1],
  [0, 0, 1, 0, -1, 0, -1, -1, 1, 1, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 0, 1, 0, 1, 1, -1, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 1, 1, 0, -1, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0],
  [1, 0, 1, 0, 1, -1, 0, 0, 0, -1, 0, 0, 1, 0, -1, -1],
  [0, -1, 0, -1, 0, 0, -1, 1, 1, 0, -1, -1, 0, -1, 0, 0],
  [-1, -1, 1, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0],
  [1, 1, 1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0],
  [0, 1, -1, 0, 0, -1, 0, 1, -1, -1, 0, 0, -1, -1, 0, 0],
  [0, 1, 0, -1, 0, 0, -1, -1, 1, 0, 1, 1, 0, -1, 0, 0],
  [1, 0, 0, 1, -1, 0, -1, 0, 0, 0, 1, -1, 0, 0, 1, -1],
  [1, 0, -1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 1, 1],
  [0, 0, 1, 0, 1, 0, -1, 1, 1, -1, -1, 0, 0, 0, 0, -1],
  [0, 0, 0, 1, 1, -1, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1],
  [1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0]]

/-- `(P + C) / 2`, the operator `L11 = p Π1`, times 4. -/
def L1 : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [1, 1, 1, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0],
  [1, 0, 0, 1, -1, 0, -1, 0, 0, 0, -1, 1, 0, 0, -1, 1],
  [0, -1, 1, 0, 0, 1, 0, -1, -1, -1, 0, 0, -1, -1, 0, 0],
  [0, 0, -1, 0, -1, 0, 1, -1, 1, -1, -1, 0, 0, 0, 0, -1],
  [0, -1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, -1, 0, 0],
  [1, 0, -1, 0, 1, 1, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1],
  [0, 0, 0, -1, -1, 1, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1],
  [1, 0, 0, -1, -1, 0, 1, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [-1, 0, -1, 0, -1, 1, 0, 0, 0, -1, 0, 0, 1, 0, -1, -1],
  [0, 1, 1, 0, 0, 1, 0, 1, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, -1, 0, -1, 0, 0, -1, 1, -1, 0, 1, 1, 0, 1, 0, 0],
  [-1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0],
  [1, 1, -1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0],
  [0, 0, 1, 0, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 1]]

/-- `(F + Fᵀ) / 2`, a multiple of the symmetric matrix `X` of Part IV. -/
def X0 : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, -1, -1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 1, -1, 1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, 1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1]]

/-- `(F - Fᵀ) / 2`, a multiple of the skew matrix `Y` of Part IV. -/
def Y0 : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, 1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, -1, -1, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, 1, 1, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1],
  [-1, -1, 1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Skew, signs off the diagonal, `V * V = -7`. -/
def V : Matrix (Fin 8) (Fin 8) ℤ := ofRows8 [
  [0, 1, 1, 1, 1, 1, 1, 1],
  [-1, 0, 1, 1, -1, 1, -1, -1],
  [-1, -1, 0, 1, 1, -1, 1, -1],
  [-1, -1, -1, 0, 1, 1, -1, 1],
  [-1, 1, -1, -1, 0, 1, 1, -1],
  [-1, -1, 1, -1, -1, 0, 1, 1],
  [-1, 1, -1, 1, -1, -1, 0, 1],
  [-1, 1, 1, -1, 1, -1, -1, 0]]

/-- Symmetric Hadamard matrix of order 8. -/
def B : Matrix (Fin 8) (Fin 8) ℤ := ofRows8 [
  [1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, -1, 1, -1, -1, -1],
  [1, 1, -1, 1, -1, -1, -1, 1],
  [1, -1, 1, -1, -1, -1, 1, 1],
  [1, 1, -1, -1, -1, 1, 1, -1],
  [1, -1, -1, -1, 1, 1, -1, 1],
  [1, -1, -1, 1, 1, -1, 1, -1],
  [1, -1, 1, 1, -1, 1, -1, -1]]

/-- Hadamard matrix of order 8. -/
def H : Matrix (Fin 8) (Fin 8) ℤ := ofRows8 [
  [1, 1, -1, -1, 1, -1, -1, 1],
  [1, -1, -1, -1, -1, -1, 1, -1],
  [-1, -1, 1, -1, -1, -1, -1, 1],
  [-1, -1, -1, -1, 1, 1, 1, 1],
  [1, -1, -1, 1, -1, 1, -1, 1],
  [-1, -1, -1, 1, 1, -1, -1, -1],
  [-1, 1, -1, 1, -1, -1, 1, 1],
  [1, -1, 1, 1, 1, -1, 1, 1]]

/-- `(H + S) / 2`, with `S` the third Hadamard matrix of the search. -/
def Hp : Matrix (Fin 8) (Fin 8) ℤ := ofRows8 [
  [1, 0, 0, -1, 1, -1, 0, 0],
  [0, -1, 0, -1, -1, 0, 1, 0],
  [-1, 0, 1, -1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 1],
  [1, 0, 0, 0, -1, 0, -1, 1],
  [0, -1, -1, 0, 0, 0, -1, -1],
  [-1, 0, -1, 0, 0, -1, 0, 1],
  [0, -1, 1, 1, 0, -1, 0, 0]]

/-- `(H - S) / 2`. -/
def Hm : Matrix (Fin 8) (Fin 8) ℤ := ofRows8 [
  [0, 1, -1, 0, 0, 0, -1, 1],
  [1, 0, -1, 0, 0, -1, 0, -1],
  [0, -1, 0, 0, -1, -1, 0, 1],
  [-1, 0, -1, -1, 0, 0, 1, 0],
  [0, -1, -1, 1, 0, 1, 0, 0],
  [-1, 0, 0, 1, 1, -1, 0, 0],
  [0, 1, 0, 1, -1, 0, 1, 0],
  [1, 0, 0, 0, 1, 0, 1, 1]]

/-! ### Order 8 -/

theorem V_skew : Vᵀ = -V := Matrix.ext (show ∀ i j, V j i = -V i j by decide +kernel)
theorem V_diag : ∀ i, V i i = 0 := by decide +kernel
theorem V_pm : ∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1 := fun i j h =>
  pmB_iff.mp ((show ∀ i j, i ≠ j → pmB (V i j) = true by decide +kernel) i j h)
theorem V_sq : V * V = (-7 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := mul_eq_smul_one8 (by decide +kernel)
theorem B_symm : Bᵀ = B := Matrix.ext fun i j =>
  sub_eq_zero.mp ((show ∀ i j, B j i - B i j = 0 by decide +kernel) i j)
theorem B_pm : ∀ i j, B i j = 1 ∨ B i j = -1 := fun i j =>
  pmB_iff.mp ((show ∀ i j, pmB (B i j) = true by decide +kernel) i j)
theorem B_sq : B * B = (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := mul_eq_smul_one8 (by decide +kernel)
theorem VB : V * B = -(B * V) := mul_eq_neg_mul8 (by decide +kernel)
theorem VH : V * H = -(H * V) := mul_eq_neg_mul8 (by decide +kernel)
theorem VHp : V * Hp = -(Hp * V) := mul_eq_neg_mul8 (by decide +kernel)
theorem VHm : V * Hm = -(Hm * V) := mul_eq_neg_mul8 (by decide +kernel)
theorem BH : B * H = -(H * B) := mul_eq_neg_mul8 (by decide +kernel)
theorem BHp : B * Hp = -(Hp * B) := mul_eq_neg_mul8 (by decide +kernel)
theorem BHm : B * Hm = -(Hm * B) := mul_eq_neg_mul8 (by decide +kernel)
theorem H_pm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j =>
  pmB_iff.mp ((show ∀ i j, pmB (H i j) = true by decide +kernel) i j)
/-- `H + S` and `H - S` have disjoint supports covering the square. -/
theorem Hpm_cover : ∀ i j, ((Hp i j = 1 ∨ Hp i j = -1) ∧ Hm i j = 0) ∨
    (Hp i j = 0 ∧ (Hm i j = 1 ∨ Hm i j = -1)) := fun i j =>
  oneB_iff.mp ((show ∀ i j, oneB (Hp i j) (Hm i j) = true by decide +kernel) i j)
theorem HH : H * Hᵀ = (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := mul_eq_smul_one8 (by decide +kernel)
theorem HpHp : Hp * Hpᵀ = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := mul_eq_smul_one8 (by decide +kernel)
theorem HmHm : Hm * Hmᵀ = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := mul_eq_smul_one8 (by decide +kernel)
/-- The relation (2) `h sᵀ = -s hᵀ` of Part IV, in the form used. -/
theorem HpH : Hp * Hᵀ = H * Hmᵀ := mul_eq_mul8 (by decide +kernel)
theorem HHp : H * Hpᵀ = Hm * Hᵀ := mul_eq_mul8 (by decide +kernel)

/-! ### Order 16 -/

open Skew (base)

theorem L_cover : ∀ i j, ((L0 i j = 1 ∨ L0 i j = -1) ∧ L1 i j = 0) ∨
    (L0 i j = 0 ∧ (L1 i j = 1 ∨ L1 i j = -1)) := fun i j =>
  oneB_iff.mp ((show ∀ i j, oneB (L0 i j) (L1 i j) = true by decide +kernel) i j)
theorem XY_cover : ∀ i j, ((X0 i j = 1 ∨ X0 i j = -1) ∧ Y0 i j = 0) ∨
    (X0 i j = 0 ∧ (Y0 i j = 1 ∨ Y0 i j = -1)) := fun i j =>
  oneB_iff.mp ((show ∀ i j, oneB (X0 i j) (Y0 i j) = true by decide +kernel) i j)
theorem UL0 : base.U * L0 = -(L0 * base.U) := mul_eq_neg_mul (by decide +kernel)
theorem UL1 : base.U * L1 = -(L1 * base.U) := mul_eq_neg_mul (by decide +kernel)
theorem UX : base.U * X0 = -(X0 * base.U) := mul_eq_neg_mul (by decide +kernel)
theorem UY : base.U * Y0 = -(Y0 * base.U) := mul_eq_neg_mul (by decide +kernel)
theorem PL0 : base.P * L0 = L0 * base.P := mul_eq_mul (by decide +kernel)
theorem PL1 : base.P * L1 = L1 * base.P := mul_eq_mul (by decide +kernel)
theorem PX : base.P * X0 = X0 * base.P := mul_eq_mul (by decide +kernel)
theorem PY : base.P * Y0 = Y0 * base.P := mul_eq_mul (by decide +kernel)
theorem CX : base.C * X0 = -(X0 * base.C) := mul_eq_neg_mul (by decide +kernel)
theorem CY : base.C * Y0 = -(Y0 * base.C) := mul_eq_neg_mul (by decide +kernel)
theorem XX : X0 * X0ᵀ = (8 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := mul_eq_smul_one (by decide +kernel)
theorem YY : Y0 * Y0ᵀ = (8 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := mul_eq_smul_one (by decide +kernel)
theorem YX : Y0 * X0ᵀ = X0 * Y0ᵀ := mul_eq_mul (by decide +kernel)
/-- The projection formulas (1) of Part IV: `F Fᵀ = 16 - P C = 2 L0 L0ᵀ`, `Fᵀ F = 16 + P C = 2 L1 L1ᵀ`. -/
theorem FF : base.F * base.Fᵀ = (2 : ℤ) • (L0 * L0ᵀ) := mul_eq_two_smul (by decide +kernel)
theorem FtF : base.Fᵀ * base.F = (2 : ℤ) • (L1 * L1ᵀ) := mul_eq_two_smul (by decide +kernel)
theorem FL1 : base.F * L1ᵀ = L0 * base.F := mul_eq_mul (by decide +kernel)
theorem L1Ft : L1 * base.Fᵀ = base.Fᵀ * L0ᵀ := mul_eq_mul (by decide +kernel)
theorem L0F0 : L0 * base.Fᵀ = 0 := mul_eq_zero (by decide +kernel)
theorem L0L1 : L0 * L1ᵀ = 0 := mul_eq_zero (by decide +kernel)
theorem L1L0 : L1 * L0ᵀ = 0 := mul_eq_zero (by decide +kernel)
theorem FL0 : base.F * L0ᵀ = 0 := mul_eq_zero (by decide +kernel)
theorem FtL1 : base.Fᵀ * L1ᵀ = 0 := mul_eq_zero (by decide +kernel)
theorem L1F : L1 * base.F = 0 := mul_eq_zero (by decide +kernel)

/-- Negative control: the relation (2) fails if `H - S` is replaced by `H + S`. -/
example : ¬ ∀ i j, dot8 Hp Hᵀ i j = dot8 H Hpᵀ i j := by decide +kernel

end HC.SkewLinear.Data

/-- info: 'HC.SkewLinear.Data.FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.Data.FF
