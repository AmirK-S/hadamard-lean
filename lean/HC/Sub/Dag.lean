/-
More on the dagger `X† = (X.map inv)ᵀ`.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Asym.Combine.
-/
import HC.Asym.Combine

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- The dagger reverses products.

-/
theorem dag_mul {N : ℕ} {ι : Type*} [Fintype ι] (X Y : Matrix ι ι (A N)) :
    dag (X * Y) = dag Y * dag X := by
  ext p q
  simp [dag, Matrix.mul_apply, mul_comm]

/-- Entry of the dagger.
 -/
theorem dag_apply {N : ℕ} {ι : Type*} (X : Matrix ι ι (A N)) (p q : ι) : dag X p q = inv (X q p) := by
  rfl

/-- The identity matrix is fixed by the dagger.
 -/
theorem dag_one {N : ℕ} {ι : Type*} [DecidableEq ι] : dag (1 : Matrix ι ι (A N)) = 1 := by
  ext p q
  by_cases h : p = q
  · subst h; simp [dag_apply]
  · simp [dag_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- The zero matrix is fixed by the dagger.
 -/
theorem dag_zero {N : ℕ} {ι : Type*} : dag (0 : Matrix ι ι (A N)) = 0 := by
  ext p q; simp [dag_apply]

/-- The dagger commutes with negation.
 -/
theorem dag_neg {N : ℕ} {ι : Type*} (X : Matrix ι ι (A N)) : dag (-X) = -dag X := by
  ext p q; simp [dag_apply]

/-- The dagger is additive.
 -/
theorem dag_add {N : ℕ} {ι : Type*} (X Y : Matrix ι ι (A N)) : dag (X + Y) = dag X + dag Y := by
  ext p q; simp [dag_apply]

/-- Dagger of a block matrix: the two off-diagonal blocks swap.
 -/
theorem dag_fromBlocks {N : ℕ} {ι : Type*} (P Q R S : Matrix ι ι (A N)) :
    dag (Matrix.fromBlocks P Q R S) = Matrix.fromBlocks (dag P) (dag R) (dag Q) (dag S) := by
  simp only [dag, Matrix.fromBlocks_map, Matrix.fromBlocks_transpose]

/-- The dagger commutes with a change of index set.
 -/
theorem dag_submatrix {N : ℕ} {ι κ : Type*} (X : Matrix ι ι (A N)) (f : κ → ι) :
    dag (X.submatrix f f) = (dag X).submatrix f f := by
  rfl

/-- Dagger of a diagonal matrix.

-/
theorem dag_diagonal {N : ℕ} {ι : Type*} [DecidableEq ι] (d : ι → A N) :
    dag (Matrix.diagonal d) = Matrix.diagonal fun i => inv (d i) := by
  unfold dag
  rw [Matrix.diagonal_map (map_zero inv), Matrix.diagonal_transpose]

/-- The involution fixes the integers.
 -/
theorem inv_intCast {N : ℕ} (z : ℤ) : inv ((z : ℤ) : A N) = ((z : ℤ) : A N) := by
  exact map_intCast inv z

/-- The involution fixes the natural numbers.
 -/
theorem inv_natCast {N : ℕ} (k : ℕ) : inv ((k : ℕ) : A N) = ((k : ℕ) : A N) := by
  exact map_natCast inv k

/-- Gram identities multiply.

-/
theorem gram_mul {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι (A N)} {c d : A N}
    (hX : X * dag X = c • (1 : Matrix ι ι (A N))) (hY : Y * dag Y = d • (1 : Matrix ι ι (A N))) :
    X * Y * dag (X * Y) = (c * d) • (1 : Matrix ι ι (A N)) := by
  have h : X * Y * (dag Y * dag X) = X * (Y * dag Y) * dag X := by simp only [Matrix.mul_assoc]
  rw [dag_mul, h, hY, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hX, smul_smul, mul_comm]

/-- A nonzero natural number is a regular element of `ℤ[ZMod N]`.




-/
theorem isRegular_natCast {N : ℕ} {k : ℕ} (hk : k ≠ 0) : IsRegular ((k : ℕ) : A N) := by
  have hl : IsLeftRegular ((k : ℕ) : A N) := by
    intro x y hxy
    have hxy' : ((k : ℕ) : A N) * x = ((k : ℕ) : A N) * y := hxy
    ext g
    have hg := congrArg (fun z : A N => z.coeff g) hxy'
    simp only [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero,
      zero_add] at hg
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hg
  exact ⟨hl, fun x y hxy => hl (by simpa only [mul_comm] using hxy)⟩

/-- Negative control: `k ≠ 0` is needed.
 -/
example : ¬ IsRegular ((0 : ℕ) : A 3) := by
  intro h
  have h10 : (1 : A 3) = 0 := h.left (by simp)
  exact one_ne_zero h10

/-- From `X X† = c` to `X† X = c`, when `c` is regular.








-/
theorem gram_comm {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι (A N)} {c : A N}
    (hc : IsRegular c) (hX : X * dag X = c • (1 : Matrix ι ι (A N))) :
    dag X * X = c • (1 : Matrix ι ι (A N)) := by
  have hdet : IsRegular (X.det * (dag X).det) := by
    have := congr(Matrix.det $hX)
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    rw [this]
    exact hc.pow _
  have hreg : IsLeftRegular X :=
    (Matrix.isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  exact hreg <| show X * (dag X * X) = X * (c • (1 : Matrix ι ι (A N))) by
    rw [← mul_assoc, hX, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

end

end Sub
end HC
