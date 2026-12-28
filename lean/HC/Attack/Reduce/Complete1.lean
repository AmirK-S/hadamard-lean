/-
Completing the last row (known mathematics, formalised here).

If `n - 1` pairwise orthogonal rows of `1, -1` and length `n` exist, a Hadamard matrix of order `n` exists.
Proof: `M = n I - Aᵀ A` satisfies `A M = 0`, `M = Mᵀ`, `M M = n M`, `M j j = 1`; its entries are odd, and each
row has sum of squares `n`, so its entries are `1, -1`. Any row of `M` is the missing row.
-/
import HC.SkewGoethalsSeidel

open Matrix

namespace HC

namespace Reduce

/-- A sum of `±1` terms has the parity of the number of terms. -/
theorem two_dvd_sum_sub_card {ι : Type*} [Fintype ι] (f : ι → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (2 : ℤ) ∣ ∑ i, f i - (Fintype.card ι : ℤ) := by
  have h : ∑ i, f i - (Fintype.card ι : ℤ) = ∑ i, (f i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [h]
  refine Finset.dvd_sum fun i _ => ?_
  rcases hf i with h | h <;> rw [h] <;> norm_num

theorem pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']

theorem pm_mul_self {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with h | h <;> simp [h]

section core
variable {m : ℕ}

/-- `m ≥ 1` orthogonal `±1` rows of length `m + 1` force `m + 1` even. -/
theorem even_length (A : Matrix (Fin m) (Fin (m + 1)) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = ((m + 1 : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) (hm : 0 < m) :
    (2 : ℤ) ∣ (m : ℤ) + 1 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    norm_num
  · have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have e := congrFun (congrFun hA ⟨0, by omega⟩) ⟨1, by omega⟩
    rw [Matrix.smul_apply, Matrix.one_apply_ne h01, smul_zero, Matrix.mul_apply] at e
    have d := two_dvd_sum_sub_card
      (fun k => A ⟨0, by omega⟩ k * Aᵀ k ⟨1, by omega⟩) (fun k => pm_mul (hpm _ _) (hpm _ _))
    rw [e, Fintype.card_fin] at d
    push_cast at d
    omega

/-- The missing row. -/
theorem exists_last_row (A : Matrix (Fin m) (Fin (m + 1)) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = ((m + 1 : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ z : Fin (m + 1) → ℤ, (∀ k, z k = 1 ∨ z k = -1) ∧ ∀ i, ∑ k, A i k * z k = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      M = ((m + 1 : ℕ) : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) - Aᵀ * A := ⟨_, rfl⟩
  have hAM : A * M = 0 := by
    rw [hM, Matrix.mul_sub, ← Matrix.mul_assoc, hA, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have hsymm : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_mul, transpose_smul, transpose_one, transpose_transpose]
  have hMM : M * M = ((m + 1 : ℕ) : ℤ) • M := by
    conv_lhs => enter [1]; rw [hM]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hAM]; simp
  have hs : ∀ j k, M j k = M k j := fun j k => congrFun (congrFun hsymm k) j
  have hdiag : M 0 0 = 1 := by
    have : ∑ i, A i 0 * A i 0 = (m : ℤ) := by
      simp [fun i => pm_mul_self (hpm i 0)]
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [transpose_apply]
    rw [this]; simp
  have hsq : ∑ k, M 0 k * M 0 k = (m : ℤ) + 1 := by
    have e := congrFun (congrFun hMM 0) 0
    rw [Matrix.mul_apply, Matrix.smul_apply, hdiag] at e
    simp only [fun k => hs k 0] at e
    simpa using e
  have hge : ∀ k, 0 ≤ M 0 k * M 0 k - 1 := by
    intro k
    by_cases hk : k = 0
    · subst hk; rw [hdiag]; norm_num
    · have hm : 0 < m := by
        have := Fin.val_ne_of_ne hk
        have := k.isLt
        simp at *; omega
      have h2 := even_length A hpm hA hm
      have hd := two_dvd_sum_sub_card (fun i => A i 0 * A i k) (fun i => pm_mul (hpm _ _) (hpm _ _))
      have he : M 0 k = - ∑ i, A i 0 * A i k := by
        rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hk),
          Matrix.mul_apply]
        simp
      rw [Fintype.card_fin] at hd
      have hne : M 0 k ≠ 0 := by omega
      have := mul_self_pos.mpr hne
      omega
  have hzero : ∑ k, (M 0 k * M 0 k - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsq]; simp
  have hone := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hge k)).mp hzero
  refine ⟨fun k => M 0 k, fun k => ?_, fun i => ?_⟩
  · exact mul_self_eq_one_iff.mp (sub_eq_zero.mp (hone k (Finset.mem_univ k)))
  · have e := congrFun (congrFun hAM i) 0
    rw [Matrix.mul_apply] at e
    simp only [fun k => hs k 0] at e
    simpa using e

end core

end Reduce

open Reduce

/-- **R1a.** `n - 1` orthogonal `±1` rows of length `n` can be completed to a Hadamard matrix.
`Even n` is not assumed: for odd `n ≥ 3` the hypothesis is contradictory, and `n = 1` is trivial. -/
theorem hasOrder_of_hasPartial_pred {n : ℕ} (h0 : 0 < n) (h : HasPartial (n - 1) n) :
    HasOrder n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨A, hpm, hA⟩ := h
  obtain ⟨z, hz, hAz⟩ := exists_last_row A hpm hA
  have hrow : ∀ i j, ∑ k, A i k * A j k = if i = j then (m : ℤ) + 1 else 0 := by
    intro i j
    have e := congrFun (congrFun hA i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simpa using e
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Fin.cons z A
  have hH0 : ∀ k, H 0 k = z k := fun _ => rfl
  have hHs : ∀ (i : Fin m) k, H i.succ k = A i k := fun _ _ => rfl
  refine hasOrder_of_isHadamard (isHadamard_of_pm H (fun i j => ?_) ?_) (Fintype.card_fin _)
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact hz j
    · exact hpm i j
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    simp only [transpose_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hH0, fun k => pm_mul_self (hz k)]
    · simp only [hH0, hHs]
      rw [ite_eq_right (Fin.succ_ne_zero j).symm, smul_zero, ← hAz j]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp only [hH0, hHs]
      rw [ite_eq_right (Fin.succ_ne_zero i), smul_zero, hAz i]
    · simp only [hHs]
      rw [hrow]; simp [Fin.succ_inj]

/-- Keeping the first `r` rows of a Hadamard matrix of order `n`. -/
theorem hasPartial_of_hasOrder {r n : ℕ} (hr : r ≤ n) (h : HasOrder n) : HasPartial r n := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.submatrix (Fin.castLE hr) id, fun i j => ?_, ?_⟩
  · exact Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem _ _)
  · ext i j
    have e := congrFun (congrFun hH.mul_conjTranspose (Fin.castLE hr i)) (Fin.castLE hr j)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin] at e
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simpa [Fin.ext_iff] using e

/-- **R1b.** The Hadamard conjecture is equivalent to the existence, for every `k > 0`, of `4k - 1`
orthogonal `±1` rows of length `4k`. -/
theorem conjecture_iff_partial_pred :
    Conjecture ↔ ∀ k : ℕ, 0 < k → HasPartial (4 * k - 1) (4 * k) :=
  ⟨fun h k hk => hasPartial_of_hasOrder (Nat.sub_le _ _) (h k hk),
    fun h k hk => hasOrder_of_hasPartial_pred (by omega) (h k hk)⟩

/-- Non-vacuity: one row of length 2 satisfies the hypothesis of R1a. -/
example : HasPartial (2 - 1) 2 :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩

end HC

/-- info: 'HC.hasOrder_of_hasPartial_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasOrder_of_hasPartial_pred

/-- info: 'HC.conjecture_iff_partial_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.conjecture_iff_partial_pred
