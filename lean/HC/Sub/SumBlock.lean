/-
The block matrix `M = [[A, uB], [-vB†, wA†]]` and its Gram identity.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Lift.
-/
import HC.Sub.Lift

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- Phase identity `u w* = v*` for `u = T^g`, `v = T^(h-1)`, `w = T^(g+h-1)`.
 -/
theorem phase_u_w {N : ℕ} (g h : ZMod N) : mono g * inv (mono (g + h - 1)) = inv (mono (h - 1)) := by
  rw [inv_mono, inv_mono, ← mono_add]
  congr 1
  ring

/-- Phase identity `w u* = v`.
 -/
theorem phase_w_u {N : ℕ} (g h : ZMod N) : mono (g + h - 1) * inv (mono g) = mono (h - 1) := by
  rw [inv_mono, ← mono_add]
  congr 1
  ring

/-- Phase identity `w = T^h · T^(g-1)`.
 -/
theorem phase_w_split {N : ℕ} (g h : ZMod N) : mono (g + h - 1) = mono h * mono (g - 1) := by
  rw [← mono_add]
  congr 1
  ring

/-- The block matrix of the sum lemma, with three phases `u v w`. -/
def sumM {N : ℕ} {κ : Type*} [DecidableEq κ] (u v w : A N) (U V : Matrix κ κ (A N)) :
    Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N) :=
  Matrix.fromBlocks (tA U) (u • tB V) (-(v • dag (tB V))) (w • dag (tA U))

/-- The dagger of the block matrix.

-/
theorem dag_sumM {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (u v w : A N)
    (U V : Matrix κ κ (A N)) :
    dag (sumM u v w U V)
      = Matrix.fromBlocks (dag (tA U)) (-(inv v • tB V)) (inv u • dag (tB V)) (inv w • tA U) := by
  rw [sumM, dag_fromBlocks, dag_neg, dag_smul, dag_smul, dag_smul, dag_dag, dag_dag]

/-- Gram identity of the block matrix: `M M† = ca + cb`.






-/
theorem sumM_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {u v w ca cb : A N}
    {U V : Matrix κ κ (A N)}
    (hu : u * inv u = 1) (hv : v * inv v = 1) (hw : w * inv w = 1)
    (huw : u * inv w = inv v) (hwu : w * inv u = v)
    (hU : U * dag U = ca • (1 : Matrix κ κ (A N))) (hU' : dag U * U = ca • (1 : Matrix κ κ (A N)))
    (hV : V * dag V = cb • (1 : Matrix κ κ (A N))) (hV' : dag V * V = cb • (1 : Matrix κ κ (A N))) :
    sumM u v w U V * dag (sumM u v w U V)
      = (ca + cb) • (1 : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N)) := by
  have hBA : tB V * tA U = tA U * tB V := (tA_mul_tB U V).symm
  have hBA' : dag (tB V) * dag (tA U) = dag (tA U) * dag (tB V) := by
    rw [← dag_mul, ← dag_mul, hBA]
  rw [dag_sumM, sumM, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    smul_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hBA, hBA',
    tA_gram hU, tA_gram' hU', tB_gram hV, tB_gram' hV', smul_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · match_scalars
    linear_combination cb * hu
  · match_scalars
    linear_combination huw
  · match_scalars
    linear_combination hwu
  · match_scalars
    linear_combination cb * hv + ca * hw

/-- The block matrix at `U = V = (1)`, `u = v = w = 1`, with one sign flipped: the
lower left block is `+ v B†` instead of `- v B†`. -/
def sumMBad : Matrix ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (A 1) :=
  Matrix.fromBlocks (tA (1 : Matrix (Fin 1) (Fin 1) (A 1))) (tB (1 : Matrix (Fin 1) (Fin 1) (A 1)))
    (dag (tB (1 : Matrix (Fin 1) (Fin 1) (A 1)))) (dag (tA (1 : Matrix (Fin 1) (Fin 1) (A 1))))

/-- Negative control: with the flipped sign the Gram identity of `sumM_gram`
(whose right side would be `(1 + 1) • 1`) fails.

-/
theorem sumM_sign_needed :
    sumMBad * dag sumMBad
      ≠ (2 : A 1) • (1 : Matrix ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (A 1)) := by
  have hA : tA (1 : Matrix (Fin 1) (Fin 1) (A 1)) = 1 := Matrix.one_kronecker_one
  have hB : tB (1 : Matrix (Fin 1) (Fin 1) (A 1)) = 1 := Matrix.one_kronecker_one
  intro h
  rw [sumMBad, hA, hB, dag_one, dag_fromBlocks, dag_one, Matrix.fromBlocks_multiply] at h
  have h1 := congrFun (congrFun h (Sum.inl (0, 0))) (Sum.inr (0, 0))
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_mul, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.smul_apply, Matrix.one_apply_ne (Sum.inl_ne_inr), smul_zero] at h1
  have h2 := congrArg (fun x : A 1 => x.coeff 0) h1
  simp [AddMonoidAlgebra.one_def] at h2

end

end Sub
end HC
