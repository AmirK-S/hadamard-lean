/-
Skew doubling. `HC.HasOrder.two_pow_mul` is in HC/Reductions.lean.





    K = [[ H,  H ],
         [-Hᵀ, Hᵀ]]        on Fin n ⊕ Fin n.

K Kᵀ = 2n I needs only H Hᵀ = Hᵀ H = n I (both are fields of Mathlib's `IsHadamard`); skewness of H is used
only for K + Kᵀ = 2I.

Depends on: HC/SkewGoethalsSeidel.lean (transfer lemma `hasSkewOrder_of_isHadamard`).
-/
import HC.SkewGoethalsSeidel

open Matrix

namespace HC
namespace T3

/-- The skew doubling of `H`: the block matrix `[[H, H], [-Hᵀ, Hᵀ]]`, indexed by
`Fin n ⊕ Fin n`. -/
def skewDouble {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks H H (-Hᵀ) Hᵀ

/-- If `H` is Hadamard, so is its skew doubling (no skewness needed).
Proof idea: entries are entries of `±H`; `Matrix.fromBlocks_multiply` (Data/Matrix/Block.lean:229) and
`Matrix.fromBlocks_transpose` (:133) reduce `K Kᵀ` and `Kᵀ K` to blocks `2 H Hᵀ`, `0`, `2 Hᵀ H`;
`Fintype.card (Fin n ⊕ Fin n) = n + n` by `Fintype.card_sum`. -/
theorem skewDouble_isHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    (skewDouble H).IsHadamard := by
  have h1 : H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have := hH.mul_conjTranspose
    rwa [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at this
  have h2 : Hᵀ * H = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have := hH.conjTranspose_mul
    rwa [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at this
  have pm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j =>
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)
  have hc : ((Fintype.card (Fin n ⊕ Fin n) : ℕ) : ℤ) = (n : ℤ) + n := by
    simp [Fintype.card_sum]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [skewDouble, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply]
    · exact pm i j
    · exact pm i j
    · rcases pm j i with h | h <;> simp [h]
    · exact pm j i
  · rw [conjTranspose_eq_transpose_of_trivial, hc, ← fromBlocks_one, fromBlocks_smul]
    simp only [skewDouble, fromBlocks_transpose, fromBlocks_multiply, transpose_neg,
      transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, h1, h2, smul_zero]
    rw [fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [add_smul]
  · rw [conjTranspose_eq_transpose_of_trivial, hc, ← fromBlocks_one, fromBlocks_smul]
    simp only [skewDouble, fromBlocks_transpose, fromBlocks_multiply, transpose_neg,
      transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, h1, h2, smul_zero]
    rw [fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [add_smul]

/-- If `H + Hᵀ = 2I`, then `K + Kᵀ = 2I` for the skew doubling `K`. -/
theorem skewDouble_add_transpose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hs : H + Hᵀ = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    skewDouble H + (skewDouble H)ᵀ = (2 : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) := by


  rw [← fromBlocks_one, fromBlocks_smul]
  simp only [skewDouble, fromBlocks_transpose, fromBlocks_add, transpose_neg, transpose_transpose,
    smul_zero]
  rw [fromBlocks_inj, add_comm Hᵀ H]
  exact ⟨hs, add_neg_cancel H, neg_add_cancel Hᵀ, hs⟩

/-- Skew doubling: a skew Hadamard matrix of order `n` gives one of order `2n`.
Declared at `HC.HasSkewOrder.double` (with `_root_`), so that dot notation `h.double` works. -/
theorem _root_.HC.HasSkewOrder.double {n : ℕ} (h : HasSkewOrder n) : HasSkewOrder (2 * n) := by


  obtain ⟨H, hH, hs⟩ := h
  exact hasSkewOrder_of_isHadamard (skewDouble_isHadamard hH) (skewDouble_add_transpose hs)
    (by rw [Fintype.card_sum, Fintype.card_fin, two_mul])

/-- Iterated skew doubling: a skew Hadamard matrix of order `n` gives one of order `2^t n`. -/
theorem _root_.HC.HasSkewOrder.two_pow_mul {n : ℕ} (h : HasSkewOrder n) (t : ℕ) : HasSkewOrder (2 ^ t * n) := by

  induction t with
  | zero => simpa using h
  | succ t ih =>
    have := ih.double
    rwa [← mul_assoc, ← pow_succ'] at this

/-- Non-vacuity: skew order 4 (`HC.hasSkewOrder_four_via_gs`) doubles to skew order 8. -/
example : HasSkewOrder 8 := hasSkewOrder_four_via_gs.double

/-- Non-vacuity: `2^3 * 4 = 32`. -/
example : HasSkewOrder 32 := hasSkewOrder_four_via_gs.two_pow_mul 3

end T3
end HC
