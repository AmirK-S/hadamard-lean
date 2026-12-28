/-
A cell of order 256 = 16 * 8 * 2, in place of the cell of order 2048 = 16 * 16 * 8 of Cell.lean:
  M00 = (P - C)/2 . H . i     M01 = F . (H + S)/2 . 1     M10 = -Fᵀ . (H - S)/2 . 1     M11 = (P + C)/2 . H . i
  Q = U . 1 . 1 + P . V . 1 + P . B . i     R = C . B . r          ("." is the Kronecker product)
with `i = [[0, 1], [-1, 0]]`, `r = [[1, 1], [1, -1]]`.
Credit: the construction and the transfer are Puniru's, "Real Hadamard orders with a prescribed odd part", working
paper v1.0, Part IV; `U, P, C, F` are of H. Verma's type, arXiv:2612.27940.
The cell of order 256 is a variant used here of the cell of Cell.lean.
Tables: all those of order 16 and 8 are the ones of Data.lean. The order 8 tables there (`V, B, H, Hp, Hm`) are not
the matrices printed in the paper; they satisfy the same relations. So this is a cell of the same shape.

-/
import HC.Attack.SkewLinear.General

open Matrix
open scoped Kronecker

namespace HC.SkewLinear

open Skew (neg_kron kron_neg pm_mul base)

namespace C256

/-- `i`, skew of order 2, `i * i = -1`. -/
def i2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
/-- `r`, symmetric Hadamard matrix of order 2. -/
def r2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- The pair `(i, r)` of order 2. -/
theorem frame_ir : Frame 2 i2 r2 :=
  ⟨by decide +kernel, by decide +kernel,
    fun i j h => Data.pmB_iff.mp ((show ∀ i j, i ≠ j → Data.pmB (i2 i j) = true by decide +kernel) i j h),
    by decide +kernel, by decide +kernel,
    fun i j => Data.pmB_iff.mp ((show ∀ i j, Data.pmB (r2 i j) = true by decide +kernel) i j),
    by decide +kernel, by decide +kernel⟩

/-- Third factor; the sign of `M10` is put here. -/
def E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![![i2, 1], ![-1, i2]]

theorem iE (i j : Fin 2) : i2 * E i j = E i j * i2 := by revert i j; decide +kernel
theorem i2_i2t : i2 * i2ᵀ = 1 := by decide +kernel
theorem CL0 : base.C * Data.L0 = Data.L0 * base.C := Skew.BaseData.mul_eq_mul (by decide +kernel)
theorem CL1 : base.C * Data.L1 = Data.L1 * base.C := Skew.BaseData.mul_eq_mul (by decide +kernel)

theorem CF' : base.C * base.Fᵀ = -(base.Fᵀ * base.C) := by
  have h := congrArg Matrix.transpose base.CF
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, base.C_symm] at h
  rw [h, neg_neg]

/-- The four operators: `L` and `K` are the first and third factors of Cell.lean. -/
def M (i j : Fin 2) : Matrix (Fin 16 × (Fin 8 × Fin 2)) (Fin 16 × (Fin 8 × Fin 2)) ℤ :=
  L i j ⊗ₖ (K i j ⊗ₖ E i j)

theorem M_mul (i j u v : Fin 2) : M i j * (M u v)ᵀ =
    (L i j * (L u v)ᵀ) ⊗ₖ ((K i j * (K u v)ᵀ) ⊗ₖ (E i j * (E u v)ᵀ)) := by
  simp only [M, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]

/-- `1` and `i` have disjoint supports covering the square. -/
theorem E_cover : ∀ k l, ((i2 k l = 1 ∨ i2 k l = -1) ∧ (1 : Matrix (Fin 2) (Fin 2) ℤ) k l = 0) ∨
    (i2 k l = 0 ∧ ((1 : Matrix (Fin 2) (Fin 2) ℤ) k l = 1 ∨ (1 : Matrix (Fin 2) (Fin 2) ℤ) k l = -1)) :=
  fun k l => Data.oneB_iff.mp ((show ∀ k l, Data.oneB (i2 k l) ((1 : Matrix (Fin 2) (Fin 2) ℤ) k l) = true by
    decide +kernel) k l)

theorem neg_pm {x : ℤ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by omega

theorem M_cover (k l : Fin 16 × (Fin 8 × Fin 2)) : ∃ i j, (M i j k l = 1 ∨ M i j k l = -1) ∧
    ∀ i' j', (i' ≠ i ∨ j' ≠ j) → M i' j' k l = 0 := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨l1, l2, l3⟩ := l
  have e : ∀ i j, M i j (k1, k2, k3) (l1, l2, l3) = L i j k1 l1 * (K i j k2 l2 * E i j k3 l3) :=
    fun _ _ => rfl
  simp only [e]
  rcases E_cover k3 l3 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases Data.L_cover k1 l1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 0, pm_mul h0 (pm_mul (Data.H_pm k2 l2) hx), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [L, E, hy, h1] at h ⊢
    · refine ⟨1, 1, pm_mul h1 (pm_mul (Data.H_pm k2 l2) hx), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [L, E, hy, h0] at h ⊢
  · rcases Data.Hpm_cover k2 l2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 1, pm_mul (base.F_pm k1 l1) (pm_mul h0 hy), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [K, E, hx, h1] at h ⊢
    · refine ⟨1, 0, pm_mul (F_pm' k1 l1) (pm_mul h1 (neg_pm hy)), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [K, E, hx, h0] at h ⊢

theorem E_same (i : Fin 2) : E i 1 * (E i 1)ᵀ = 1 ∧ E i 0 * (E i 0)ᵀ = 1 := by revert i; decide +kernel
theorem E_cross : E 0 1 * (E 1 1)ᵀ = E 0 0 * (E 1 0)ᵀ ∧ E 1 1 * (E 0 1)ᵀ = E 1 0 * (E 0 0)ᵀ := by
  decide +kernel

/-- `M i j (M u j)ᵀ` does not depend on `j`. -/
theorem M_same (i u : Fin 2) : M i 1 * (M u 1)ᵀ = M i 0 * (M u 0)ᵀ := by
  rw [M_mul, M_mul]
  fin_cases i <;> fin_cases u
  · change (base.F * base.Fᵀ) ⊗ₖ ((Data.Hp * Data.Hpᵀ) ⊗ₖ (E 0 1 * (E 0 1)ᵀ)) =
      (Data.L0 * Data.L0ᵀ) ⊗ₖ ((Data.H * Data.Hᵀ) ⊗ₖ (E 0 0 * (E 0 0)ᵀ))
    rw [Data.FF, Data.HpHp, Data.HH, (E_same 0).1, (E_same 0).2]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    norm_num
  · change (base.F * Data.L1ᵀ) ⊗ₖ ((Data.Hp * Data.Hᵀ) ⊗ₖ (E 0 1 * (E 1 1)ᵀ)) =
      (Data.L0 * base.F) ⊗ₖ ((Data.H * Data.Hmᵀ) ⊗ₖ (E 0 0 * (E 1 0)ᵀ))
    rw [Data.FL1, Data.HpH, E_cross.1]
  · change (Data.L1 * base.Fᵀ) ⊗ₖ ((Data.H * Data.Hpᵀ) ⊗ₖ (E 1 1 * (E 0 1)ᵀ)) =
      (base.Fᵀ * Data.L0ᵀ) ⊗ₖ ((Data.Hm * Data.Hᵀ) ⊗ₖ (E 1 0 * (E 0 0)ᵀ))
    rw [Data.L1Ft, Data.HHp, E_cross.2]
  · change (Data.L1 * Data.L1ᵀ) ⊗ₖ ((Data.H * Data.Hᵀ) ⊗ₖ (E 1 1 * (E 1 1)ᵀ)) =
      (base.Fᵀ * base.F) ⊗ₖ ((Data.Hm * Data.Hmᵀ) ⊗ₖ (E 1 0 * (E 1 0)ᵀ))
    rw [Data.FtF, Data.HmHm, Data.HH, (E_same 1).1, (E_same 1).2]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    norm_num

theorem M_gram (i j u v : Fin 2) :
    M i j * (M u v)ᵀ = if j = v then M i 0 * (M u 0)ᵀ else 0 := by
  have h0 := L_orth i u
  fin_cases j <;> fin_cases v
  · rfl
  · change M i 0 * (M u 1)ᵀ = 0
    rw [M_mul, h0.1, Matrix.zero_kronecker]
  · change M i 1 * (M u 0)ᵀ = 0
    rw [M_mul, h0.2, Matrix.zero_kronecker]
  · exact M_same i u

theorem M_tot : M 0 0 * (M 0 0)ᵀ + M 1 0 * (M 1 0)ᵀ =
    (128 : ℤ) • (1 : Matrix (Fin 16 × (Fin 8 × Fin 2)) (Fin 16 × (Fin 8 × Fin 2)) ℤ) := by
  rw [M_mul, M_mul, (E_same 0).2, (E_same 1).2]
  change (Data.L0 * Data.L0ᵀ) ⊗ₖ ((Data.H * Data.Hᵀ) ⊗ₖ 1) +
    (base.Fᵀ * base.F) ⊗ₖ ((Data.Hm * Data.Hmᵀ) ⊗ₖ 1) = _
  have h : base.Fᵀ * base.F = (32 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) - (2 : ℤ) • (Data.L0 * Data.L0ᵀ) := by
    rw [← Data.FF, ← base.F_anti, add_sub_cancel_left]
  rw [h, Data.HmHm, Data.HH]
  simp only [Skew.sub_kron, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

/-- `C . r` commutes with the first and third factors together: the two signs agree. -/
theorem CrLE (i j : Fin 2) :
    (base.C * L i j = L i j * base.C ∧ r2 * E i j = -(E i j * r2)) ∨
    (base.C * L i j = -(L i j * base.C) ∧ r2 * E i j = E i j * r2) := by
  fin_cases i <;> fin_cases j
  exacts [Or.inl ⟨CL0, by decide +kernel⟩, Or.inr ⟨base.CF, by decide +kernel⟩,
    Or.inr ⟨CF', by decide +kernel⟩, Or.inl ⟨CL1, by decide +kernel⟩]

/-- Negative control: with `+Fᵀ` in place of `-Fᵀ` the cross relation of the third factor fails. -/
example : ¬ i2 * (1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = 1 * i2ᵀ := by decide +kernel

end C256

/-- **The cell of order 256**, on an index type of size `16 * 8 * 2`. -/
def cell256 : CellD 256 (Fin 16 × (Fin 8 × Fin 2)) where
  M := C256.M
  G := fun i u => C256.M i 0 * (C256.M u 0)ᵀ
  Q := base.U ⊗ₖ 1 + base.P ⊗ₖ (Data.V ⊗ₖ 1 + Data.B ⊗ₖ C256.i2)
  R := base.C ⊗ₖ (Data.B ⊗ₖ C256.r2)
  card := by simp
  frame := frame_UP.kron frame_UC base.PC (frame_VB.kron frame_VB rfl C256.frame_ir)
  cover := C256.M_cover
  gram := C256.M_gram
  tot := C256.M_tot
  QM i j := by
    simp only [C256.M, add_mul, mul_add, Matrix.kronecker_add, ← Matrix.mul_kronecker_mul, UL, PL, VK, BK, C256.iE,
      Matrix.one_mul, Matrix.mul_one, neg_kron, kron_neg]
    abel
  RM i j := by
    rcases C256.CrLE i j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [C256.M, ← Matrix.mul_kronecker_mul, h1, h2, BK, neg_kron, kron_neg, neg_neg]

end HC.SkewLinear

/-- info: 'HC.SkewLinear.cell256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.cell256
