/-
The lifts `tA U = U ⊗ 1` and `tB V = 1 ⊗ V` on `κ × κ`.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Dag.
-/
import HC.Sub.Dag

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym
open scoped Kronecker

noncomputable
section




/-- `tA U = U ⊗ 1`: `U` acts on the first coordinate. -/
def tA {N : ℕ} {κ : Type*} [DecidableEq κ] (U : Matrix κ κ (A N)) : Matrix (κ × κ) (κ × κ) (A N) :=
  U ⊗ₖ (1 : Matrix κ κ (A N))

/-- `tB V = 1 ⊗ V`: `V` acts on the second coordinate. -/
def tB {N : ℕ} {κ : Type*} [DecidableEq κ] (V : Matrix κ κ (A N)) : Matrix (κ × κ) (κ × κ) (A N) :=
  (1 : Matrix κ κ (A N)) ⊗ₖ V

/-- Entries of `tA U`.
 -/
theorem tA_apply {N : ℕ} {κ : Type*} [DecidableEq κ] (U : Matrix κ κ (A N)) (i j i' j' : κ) :
    tA U (i, j) (i', j') = if j = j' then U i i' else 0 := by
  simp [tA, Matrix.one_apply]

/-- Entries of `tB V`.
 -/
theorem tB_apply {N : ℕ} {κ : Type*} [DecidableEq κ] (V : Matrix κ κ (A N)) (i j i' j' : κ) :
    tB V (i, j) (i', j') = if i = i' then V j j' else 0 := by
  simp [tB, Matrix.one_apply]

/-- The two lifts commute.

-/
theorem tA_mul_tB {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (U V : Matrix κ κ (A N)) :
    tA U * tB V = tB V * tA U := by
  simp only [tA, tB, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The dagger commutes with the first lift.

-/
theorem dag_tA {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ (A N)) :
    dag (tA U) = tA (dag U) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [dag_apply, tA_apply, tA_apply, dag_apply]
  by_cases h : j = j'
  · simp [h]
  · simp [h, Ne.symm h]

/-- The dagger commutes with the second lift.
 -/
theorem dag_tB {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix κ κ (A N)) :
    dag (tB V) = tB (dag V) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [dag_apply, tB_apply, tB_apply, dag_apply]
  by_cases h : i = i'
  · simp [h]
  · simp [h, Ne.symm h]

/-- A Gram identity of `U` lifts to `tA U`.

-/
theorem tA_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ (A N)} {c : A N}
    (h : U * dag U = c • (1 : Matrix κ κ (A N))) :
    tA U * dag (tA U) = c • (1 : Matrix (κ × κ) (κ × κ) (A N)) := by
  rw [dag_tA, tA, tA, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

/-- The same on the other side.
 -/
theorem tA_gram' {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ (A N)} {c : A N}
    (h : dag U * U = c • (1 : Matrix κ κ (A N))) :
    dag (tA U) * tA U = c • (1 : Matrix (κ × κ) (κ × κ) (A N)) := by
  rw [dag_tA, tA, tA, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

/-- A Gram identity of `V` lifts to `tB V`.

-/
theorem tB_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ (A N)} {c : A N}
    (h : V * dag V = c • (1 : Matrix κ κ (A N))) :
    tB V * dag (tB V) = c • (1 : Matrix (κ × κ) (κ × κ) (A N)) := by
  rw [dag_tB, tB, tB, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]

/-- The same on the other side.
 -/
theorem tB_gram' {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ (A N)} {c : A N}
    (h : dag V * V = c • (1 : Matrix κ κ (A N))) :
    dag (tB V) * tB V = c • (1 : Matrix (κ × κ) (κ × κ) (A N)) := by
  rw [dag_tB, tB, tB, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]

end

end Sub
end HC
