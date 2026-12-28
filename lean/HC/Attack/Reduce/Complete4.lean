/-
Completing the last four rows (known mathematics, formalised here).

General step, `r` missing rows: `M = n I - Aᵀ A` satisfies `A M = 0`, `M M = n M`, diagonal `r`. If `4 ∣ n` and two
columns of `A` have inner product `r - 2` or `-(r - 2)`, then `M j k = e (r - 2)` with `e = 1, -1`, and
`z = (M j - e M k) / 2` has odd entries with `∑ z² = n`, so it is a `±1` row orthogonal to `A`.

Four missing rows, `4 ∣ n`: `M` has even entries, diagonal 4, and entries between -4 and 4.
Case A: some entry is `2` or `-2`; the step applies. Case B: all entries are `0, 4, -4`. Take a largest set `J` of
columns with `M a b = 0` for `a ≠ b` in `J`; every row of `M` has exactly one non-zero entry in `J`, so
`(∑ a ∈ J, M a) / 4` is a `±1` row orthogonal to `A`. This gives `n - 3` rows; `Complete3` gives the last three.
-/
import HC.Attack.Reduce.Complete3

open Matrix

namespace HC

namespace Reduce

/-- The matrix `M = n I - Aᵀ A` attached to `m = n - r` orthogonal `±1` rows, with its properties. -/
theorem exists_gram {m n r : ℕ} (hmr : m + r = n) (A : Matrix (Fin m) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, ∑ l, A i l * M j l = 0) ∧ (∀ j k, M j k = M k j) ∧
      (∀ j, M j j = r) ∧ (∀ j k, j ≠ k → M j k = - ∑ i, A i j * A i k) ∧
      ∀ j k, ∑ l, M j l * M k l = (n : ℤ) * M j k := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℤ,
      M = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Aᵀ * A := ⟨_, rfl⟩
  have hAM : A * M = 0 := by
    rw [hM, Matrix.mul_sub, ← Matrix.mul_assoc, hA, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have hsymm : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_mul, transpose_smul, transpose_one, transpose_transpose]
  have hMM : M * M = (n : ℤ) • M := by
    conv_lhs => enter [1]; rw [hM]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hAM]; simp
  have hs : ∀ j k, M j k = M k j := fun j k => congrFun (congrFun hsymm k) j
  refine ⟨M, fun i j => ?_, hs, fun j => ?_, fun j k hjk => ?_, fun j k => ?_⟩
  · have e := congrFun (congrFun hAM i) j
    rw [Matrix.mul_apply] at e
    simp only [fun l => hs l j] at e
    simpa using e
  · have h1 : ∑ i, A i j * A i j = (m : ℤ) := by
      simp [fun i => pm_mul_self (hpm i j)]
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [transpose_apply]
    rw [h1, smul_eq_mul, mul_one]
    omega
  · rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjk, Matrix.mul_apply]
    simp
  · have e := congrFun (congrFun hMM j) k
    rw [Matrix.mul_apply, Matrix.smul_apply] at e
    simp only [fun l => hs l k] at e
    rw [hs j k]
    simpa using e

end Reduce

open Reduce

/-- **General step.** `m = n - r` orthogonal `±1` rows of length `n`, `4 ∣ n`. If two distinct columns have
inner product `r - 2` or `-(r - 2)`, there is one more `±1` row orthogonal to all the given ones. -/
theorem exists_row_of_close_columns {m n r : ℕ} (hmr : m + r = n) (h4 : 4 ∣ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) (j k : Fin n) (hjk : j ≠ k)
    (hclose : (∑ i, A i j * A i k = (r : ℤ) - 2) ∨ (∑ i, A i j * A i k = -((r : ℤ) - 2))) :
    ∃ z : Fin n → ℤ, (∀ c, z c = 1 ∨ z c = -1) ∧ ∀ i, ∑ c, A i c * z c = 0 := by
  obtain ⟨M, hAM, hs, hdiag, hoff, hMM⟩ := exists_gram hmr A hpm hA
  have hjkM := hoff j k hjk
  obtain ⟨e, he, hM⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ M j k = e * ((r : ℤ) - 2) := by
    rcases hclose with h | h
    · exact ⟨-1, Or.inr rfl, by rw [hjkM, h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [hjkM, h]; ring⟩
  have hz : ∀ i, ∃ t, M j i - e * M k i = 2 * t ∧ t % 2 = 1 := by
    intro i
    by_cases hij : i = j
    · refine ⟨1, ?_, by norm_num⟩
      rw [hij, hdiag, hs k j, hM]
      rcases he with h | h <;> rw [h] <;> ring
    · by_cases hik : i = k
      · refine ⟨-e, ?_, by rcases he with h | h <;> omega⟩
        rw [hik, hdiag, hM]; ring
      · have h3 := four_dvd_three_products (fun r => A r i) (fun r => A r j) (fun r => A r k)
          (fun r => hpm r i) (fun r => hpm r j) (fun r => hpm r k)
        have h2 := two_dvd_sum_sub_card (fun r => A r i * A r j) (fun r => pm_mul (hpm _ _) (hpm _ _))
        rw [Fintype.card_fin] at h2
        have h5 := hoff i j hij
        have h6 := hoff i k hik
        rw [hs j i, hs k i]
        rcases he with h | h <;> rw [h] at hM ⊢
        · exact ⟨(M i j - 1 * M i k) / 2, by omega, by omega⟩
        · exact ⟨(M i j - -1 * M i k) / 2, by omega, by omega⟩
  choose z hz hzo using hz
  have hzsq : ∑ i, z i * z i = (n : ℤ) := by
    have e1 : ∀ i, 4 * (z i * z i)
        = M j i * M j i + e * e * (M k i * M k i) - 2 * e * (M j i * M k i) := by
      intro i
      have : 4 * (z i * z i) = (2 * z i) * (2 * z i) := by ring
      rw [this, ← hz i]; ring
    have e2 : 4 * ∑ i, z i * z i = 4 * (n : ℤ) := by
      rw [Finset.mul_sum]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hMM, hdiag, hM]
      rcases he with h | h <;> rw [h] <;> ring
    omega
  have hge : ∀ i, 0 ≤ z i * z i - 1 := fun i => by
    have h0 : z i ≠ 0 := by have := hzo i; omega
    have := mul_self_pos.mpr h0
    omega
  have hzero : ∑ i, (z i * z i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hzsq]; simp
  have hone := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hge i)).mp hzero
  refine ⟨z, fun i => mul_self_eq_one_iff.mp (sub_eq_zero.mp (hone i (Finset.mem_univ i))),
    fun i => ?_⟩
  have e3 : 2 * ∑ l, A i l * z l = ∑ l, A i l * M j l - e * ∑ l, A i l * M k l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : 2 * (A i l * z l) = A i l * (2 * z l) := by ring
    rw [this, ← hz l]; ring
  rw [hAM, hAM] at e3
  omega

namespace Reduce

/-- Case B: a symmetric `M` with `M M = n M`, diagonal 4 and entries `0, 4, -4` has a set `J` of rows whose
sum is 4 times a `±1` vector. -/
theorem exists_block_rows {n : ℕ} (h0 : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ j k, M j k = M k j) (hdiag : ∀ j, M j j = 4)
    (hquad : ∀ i a b (s t : ℤ), ∑ l, (M i l - s * M a l - t * M b l) * (M i l - s * M a l - t * M b l)
      = (n : ℤ) * (4 + s * s * 4 + t * t * 4 - 2 * s * M i a - 2 * t * M i b + 2 * s * t * M a b))
    (hval : ∀ j k, M j k = 0 ∨ M j k = 4 ∨ M j k = -4) :
    ∃ J : Finset (Fin n), ∀ i, ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ ∑ a ∈ J, M a i = 4 * t := by
  classical
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter fun J => ∀ a ∈ J, ∀ b ∈ J, a ≠ b → M a b = 0)
    Finset.card ⟨∅, by simp⟩
  have hJ0 := (Finset.mem_filter.mp hJ).2
  refine ⟨J, fun i => ?_⟩
  -- at least one non-zero entry, by maximality
  obtain ⟨a, haJ, ha⟩ : ∃ a ∈ J, M a i ≠ 0 := by
    by_contra hno
    push Not at hno
    have hiJ : i ∉ J := fun hi => by
      have h1 := hno i hi
      rw [hdiag] at h1
      omega
    have hins := hmax (insert i J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h1 | h1 <;> rcases Finset.mem_insert.mp hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1, hs]; exact hno b h2
      · rw [h2]; exact hno a h1
      · exact hJ0 a h1 b h2 hab⟩)
    rw [Finset.card_insert_of_notMem hiJ] at hins
    omega
  -- at most one: otherwise an integer vector has squared norm `-4 n`
  have huniq : ∀ b ∈ J, b ≠ a → M b i = 0 := by
    intro b hbJ hba
    by_contra hb
    have hab := hJ0 a haJ b hbJ (Ne.symm hba)
    have key : ∀ s t : ℤ, s * s = 1 → t * t = 1 → M i a = 4 * s → M i b = 4 * t → False := by
      intro s t hs1 ht1 h1 h2
      have hq := hquad i a b s t
      have hnn : 0 ≤ ∑ l, (M i l - s * M a l - t * M b l) * (M i l - s * M a l - t * M b l) :=
        Finset.sum_nonneg fun l _ => mul_self_nonneg _
      have e : 4 + s * s * 4 + t * t * 4 - 2 * s * M i a - 2 * t * M i b + 2 * s * t * M a b = -4 := by
        rw [h1, h2, hab]; linear_combination (-4) * hs1 + (-4) * ht1
      rw [hq, e] at hnn
      omega
    have h1 := (hval a i).resolve_left ha
    have h2 := (hval b i).resolve_left hb
    rw [hs a i] at h1
    rw [hs b i] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact key 1 1 (by norm_num) (by norm_num) (by omega) (by omega)
    · exact key 1 (-1) (by norm_num) (by norm_num) (by omega) (by omega)
    · exact key (-1) 1 (by norm_num) (by norm_num) (by omega) (by omega)
    · exact key (-1) (-1) (by norm_num) (by norm_num) (by omega) (by omega)
  rw [Finset.sum_eq_single a huniq (fun h => absurd haJ h)]
  rcases (hval a i).resolve_left ha with h | h
  · exact ⟨1, Or.inl rfl, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega⟩

/-- A `±1` row orthogonal to `m = n - 4` given rows of length `n`, when `4 ∣ n`. -/
theorem exists_row_of_four_missing {m n : ℕ} (hmr : m + 4 = n) (h4 : 4 ∣ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ z : Fin n → ℤ, (∀ c, z c = 1 ∨ z c = -1) ∧ ∀ i, ∑ c, A i c * z c = 0 := by
  obtain ⟨M, hAM, hs, hdiag', hoff, hMM⟩ := exists_gram hmr A hpm hA
  have hdiag : ∀ j, M j j = 4 := fun j => by rw [hdiag']; norm_num
  have hn : (0 : ℤ) < n := by omega
  by_cases hA2 : ∃ j k, j ≠ k ∧ (M j k = 2 ∨ M j k = -2)
  · obtain ⟨j, k, hjk, h⟩ := hA2
    have h1 := hoff j k hjk
    refine exists_row_of_close_columns hmr h4 A hpm hA j k hjk ?_
    rcases h with h | h
    · right; push_cast; omega
    · left; push_cast; omega
  · have hquad : ∀ i a b (s t : ℤ),
        ∑ l, (M i l - s * M a l - t * M b l) * (M i l - s * M a l - t * M b l)
        = (n : ℤ) * (4 + s * s * 4 + t * t * 4 - 2 * s * M i a - 2 * t * M i b + 2 * s * t * M a b) := by
      intro i a b s t
      have e : ∀ l, (M i l - s * M a l - t * M b l) * (M i l - s * M a l - t * M b l)
          = M i l * M i l + s * s * (M a l * M a l) + t * t * (M b l * M b l)
            - 2 * s * (M i l * M a l) - 2 * t * (M i l * M b l) + 2 * s * t * (M a l * M b l) :=
        fun l => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hMM, hdiag]
      ring
    have hbound : ∀ j k (s : ℤ), 0 ≤ 4 + s * s * 4 - 2 * s * M j k := by
      intro j k s
      have h1 : 0 ≤ ∑ l, (M j l - s * M k l - 0 * M k l) * (M j l - s * M k l - 0 * M k l) :=
        Finset.sum_nonneg fun l _ => mul_self_nonneg _
      rw [hquad] at h1
      have h2 := nonneg_of_mul_nonneg_right h1 hn
      linarith
    have hval : ∀ j k, M j k = 0 ∨ M j k = 4 ∨ M j k = -4 := by
      intro j k
      by_cases hjk : j = k
      · rw [hjk, hdiag]; norm_num
      · have hd := two_dvd_sum_sub_card (fun i => A i j * A i k) (fun i => pm_mul (hpm _ _) (hpm _ _))
        rw [Fintype.card_fin] at hd
        have he := hoff j k hjk
        have h1 := hbound j k 1
        have h2 := hbound j k (-1)
        have h3 : ¬ (M j k = 2 ∨ M j k = -2) := fun h => hA2 ⟨j, k, hjk, h⟩
        omega
    obtain ⟨J, hJ⟩ := exists_block_rows (by omega) M hs hdiag hquad hval
    choose z hz hJz using hJ
    refine ⟨z, hz, fun i => ?_⟩
    have e : 4 * ∑ l, A i l * z l = 0 := by
      calc 4 * ∑ l, A i l * z l = ∑ l, ∑ a ∈ J, A i l * M a l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, hJz]; ring
        _ = ∑ a ∈ J, ∑ l, A i l * M a l := Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun a _ => hAM i a
    omega

end Reduce

/-- **R4a.** For `4 ∣ n`, `n > 0`, `n - 4` orthogonal `±1` rows of length `n` can be completed to a Hadamard
matrix. (`4 ∣ n` cannot be weakened to `Even n`, see `n = 6` below.) -/
theorem hasOrder_of_hasPartial_sub_four {n : ℕ} (hn : 4 ∣ n) (h0 : 0 < n)
    (h : HasPartial (n - 4) n) : HasOrder n := by
  obtain ⟨A, hpm, hA⟩ := h
  obtain ⟨z, hz, hAz⟩ := exists_row_of_four_missing (by omega) hn A hpm hA
  have h3 := hasPartial_succ A hpm hA z hz hAz
  rw [show n - 4 + 1 = n - 3 by omega] at h3
  exact hasOrder_of_hasPartial_sub_three (even_iff_two_dvd.mpr (by omega)) h0 h3

/-- **R4b.** The Hadamard conjecture is equivalent to the existence, for every `k > 0`, of `4k - 4`
orthogonal `±1` rows of length `4k`. -/
theorem conjecture_iff_partial_sub_four :
    Conjecture ↔ ∀ k : ℕ, 0 < k → HasPartial (4 * k - 4) (4 * k) :=
  ⟨fun h k hk => hasPartial_of_hasOrder (Nat.sub_le _ _) (h k hk),
    fun h k hk => hasOrder_of_hasPartial_sub_four ⟨k, rfl⟩ (by omega) (h k hk)⟩

/-- Non-vacuity: four rows of length 8 satisfy the hypothesis of R4a. -/
example : HasPartial (8 - 4) 8 :=
  ⟨!![1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, -1, -1, -1, -1;
      1, 1, -1, -1, 1, 1, -1, -1; 1, -1, 1, -1, 1, -1, 1, -1],
    fun i j => by fin_cases i <;> fin_cases j <;> simp, by decide⟩

/-- `4 ∣ n` cannot be weakened to `Even n`: for `n = 6` two orthogonal rows exist, but there is no Hadamard
matrix of order 6. -/
example : HasPartial (6 - 4) 6 ∧ ¬ HasOrder 6 := by
  refine ⟨⟨!![1, 1, 1, 1, 1, 1; 1, 1, 1, -1, -1, -1],
    fun i j => by fin_cases i <;> fin_cases j <;> simp, by decide⟩, fun ⟨H, hH⟩ => ?_⟩
  have h := hH.four_dvd_card (by simp)
  rw [Fintype.card_fin] at h
  omega

end HC

/-- info: 'HC.exists_row_of_close_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.exists_row_of_close_columns

/-- info: 'HC.hasOrder_of_hasPartial_sub_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasOrder_of_hasPartial_sub_four

/-- info: 'HC.conjecture_iff_partial_sub_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.conjecture_iff_partial_sub_four
