/-
Length doubling `X ↦ X · H`.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Witness.
-/
import HC.Sub.Witness

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- The block matrix `H = [[1, 1], [u, -u]]` on `κ ⊕ κ`. -/
def dblH (κ : Type*) [DecidableEq κ] {N : ℕ} (u : A N) : Matrix (κ ⊕ κ) (κ ⊕ κ) (A N) :=
  Matrix.fromBlocks (1 : Matrix κ κ (A N)) (1 : Matrix κ κ (A N))
    (u • (1 : Matrix κ κ (A N))) (-(u • (1 : Matrix κ κ (A N))))


/-- `H H† = 2` when `u u* = 1`.



-/
theorem dblH_gram (κ : Type*) [Fintype κ] [DecidableEq κ] {N : ℕ} {u : A N} (hu : u * inv u = 1) :
    dblH κ u * dag (dblH κ u) = (2 : A N) • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) (A N)) := by
  rw [dblH, dag_fromBlocks, dag_neg, dag_one, dag_smul_one, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, smul_smul, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← one_add_one_eq_two, add_smul, one_smul]
  · exact add_neg_cancel _
  · exact add_neg_cancel _
  · rw [← one_add_one_eq_two, add_smul]

/-- Left columns of `X · H`.

-/
theorem mul_dblH_inl {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (κ ⊕ κ) (κ ⊕ κ) (A N)) (u : A N) (p : κ ⊕ κ) (q : κ) :
    (X * dblH κ u) p (Sum.inl q) = X p (Sum.inl q) + u * X p (Sum.inr q) := by
  simp [dblH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

/-- Right columns of `X · H`.
 -/
theorem mul_dblH_inr {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (κ ⊕ κ) (κ ⊕ κ) (A N)) (u : A N) (p : κ ⊕ κ) (q : κ) :
    (X * dblH κ u) p (Sum.inr q) = X p (Sum.inl q) - u * X p (Sum.inr q) := by
  simp [dblH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm, sub_eq_add_neg]

/-- Doubling the length of a witness whose index set is a sum `κ ⊕ κ`.


-/
theorem Wit.double {N l : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (κ ⊕ κ) (κ ⊕ κ) (A N)} (h : Wit l X) (hN : 2 * l ≤ N) :
    Wit (2 * l) (X * dblH κ (mono ((l : ℕ) : ZMod N))) := by
  refine ⟨?_, ?_⟩
  · intro p q
    have hN' : l + l ≤ N := by omega
    rw [two_mul]
    rcases q with q | q
    · rw [mul_dblH_inl]
      exact sig_join_add (h.1 _ _) (h.1 _ _) hN'
    · rw [mul_dblH_inr]
      exact sig_join_sub (h.1 _ _) (h.1 _ _) hN'
  · rw [gram_mul h.2 (dblH_gram κ (mono_mul_inv_mono _))]
    congr 1
    push_cast
    ring

/-- (C2) Doubling in the family, at width exponent at least `1`.

-/
theorem KLen.double {e l : ℕ} (h : KLen (e + 1) l) : KLen (e + 1) (2 * l) := by
  intro N _ hN
  have hc : Fintype.card (Fin (2 ^ e) ⊕ Fin (2 ^ e)) = 2 ^ (e + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two]
  obtain ⟨X, hX⟩ := h.exists_on (Fin (2 ^ e) ⊕ Fin (2 ^ e)) hc N (by omega)
  exact ⟨_, inferInstance, inferInstance, _, hc, hX.double hN⟩

/-- Iterated doubling.
 -/
theorem KLen.two_pow_mul {e l : ℕ} (h : KLen (e + 1) l) (j : ℕ) : KLen (e + 1) (2 ^ j * l) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h2 : 2 ^ (j + 1) * l = 2 * (2 ^ j * l) := by ring
    rw [h2]
    exact ih.double

/-- Every power of two is a length at width exponent at least `1`.
 -/
theorem klen_two_pow (e j : ℕ) : KLen (e + 1) (2 ^ j) := by
  simpa using (klen_one (e + 1)).two_pow_mul j

/-- Non-vacuity: length `2` at width `2`.
 -/
example : KLen 1 2 := by
  simpa using klen_two_pow 0 1

end

end Sub
end HC
