/-
Completing the last two rows (known mathematics, formalised here).

For even `n > 0`, `n - 2` orthogonal rows of `1, -1` and length `n` can be completed to a Hadamard matrix.
Proof: `M = n I - Aᵀ A` has even entries, diagonal 2, `A M = 0`, `M M = n M`. Write `M = 2 N`, `n = 2 h`. Then
`∑ (N j l ∓ N k l)² = 2 h (1 ∓ N j k)`, so the entries of `N` are `0, 1, -1`, and two rows `j, k` of `N` with
`N j k ≠ 0` are equal up to sign. Take row `0` and a row `k` with `N 0 k = 0`: their supports are disjoint, of
size `h` each, so their sum is a `±1` row orthogonal to `A`. This gives `n - 1` rows; `Complete1` gives the last one.
-/
import HC.Attack.Reduce.Complete1

open Matrix

namespace HC

namespace Reduce

/-- Add one orthogonal `±1` row. -/
theorem hasPartial_succ {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) (z : Fin n → ℤ)
    (hz : ∀ k, z k = 1 ∨ z k = -1) (hAz : ∀ i, ∑ k, A i k * z k = 0) : HasPartial (r + 1) n := by
  have hrow : ∀ i j, ∑ k, A i k * A j k = if i = j then (n : ℤ) else 0 := by
    intro i j
    have e := congrFun (congrFun hA i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simpa using e
  let H : Matrix (Fin (r + 1)) (Fin n) ℤ := Fin.cons z A
  have hH0 : ∀ k, H 0 k = z k := fun _ => rfl
  have hHs : ∀ (i : Fin r) k, H i.succ k = A i k := fun _ _ => rfl
  refine ⟨H, fun i j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact hz j
    · exact hpm i j
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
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

/-- The combinatorial heart: a symmetric integer matrix `N` of order `2 h` with diagonal 1 and
`N Nᵀ = h N` has two rows whose sum is a `±1` vector. -/
theorem exists_two_rows {n h : ℕ} [NeZero n] (hn : n = 2 * h) (N : Fin n → Fin n → ℤ)
    (hs : ∀ j k, N j k = N k j) (hd : ∀ j, N j j = 1)
    (hNN : ∀ j k, ∑ l, N j l * N k l = h * N j k) :
    ∃ j k, ∀ l, N j l + N k l = 1 ∨ N j l + N k l = -1 := by
  have hpos : (0 : ℤ) < h := by have := NeZero.ne n; omega
  have hsub : ∀ j k, ∑ l, (N j l - N k l) * (N j l - N k l) = 2 * h * (1 - N j k) := by
    intro j k
    have e : ∀ l, (N j l - N k l) * (N j l - N k l)
        = N j l * N j l + N k l * N k l - 2 * (N j l * N k l) := fun l => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hNN, hd]
    ring
  have hadd : ∀ j k, ∑ l, (N j l + N k l) * (N j l + N k l) = 2 * h * (1 + N j k) := by
    intro j k
    have e : ∀ l, (N j l + N k l) * (N j l + N k l)
        = N j l * N j l + N k l * N k l + 2 * (N j l * N k l) := fun l => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hNN, hd]
    ring
  have hle : ∀ j k, N j k ≤ 1 := by
    intro j k
    have h1 : 0 ≤ 2 * (h : ℤ) * (1 - N j k) :=
      hsub j k ▸ Finset.sum_nonneg fun l _ => mul_self_nonneg _
    have := nonneg_of_mul_nonneg_right h1 (by omega)
    omega
  have hge : ∀ j k, -1 ≤ N j k := by
    intro j k
    have h1 : 0 ≤ 2 * (h : ℤ) * (1 + N j k) :=
      hadd j k ▸ Finset.sum_nonneg fun l _ => mul_self_nonneg _
    have := nonneg_of_mul_nonneg_right h1 (by omega)
    omega
  -- a non-zero entry `N j k` forces the zeros of rows `j` and `k` to agree
  have hsupp : ∀ j k l, N j k ≠ 0 → N j l = 0 → N k l = 0 := by
    intro j k l hjk hjl
    have h1 := hle j k
    have h2 := hge j k
    rcases (by omega : N j k = 1 ∨ N j k = -1) with h3 | h3
    · have e := hsub j k
      rw [h3, sub_self, mul_zero] at e
      have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _).mp e l
        (Finset.mem_univ l)
      have := mul_self_eq_zero.mp e2
      omega
    · have e := hadd j k
      rw [h3, add_neg_cancel, mul_zero] at e
      have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _).mp e l
        (Finset.mem_univ l)
      have := mul_self_eq_zero.mp e2
      omega
  have hcases : ∀ j k, N j k = 0 ∨ N j k = 1 ∨ N j k = -1 := fun j k => by
    have h1 := hle j k
    have h2 := hge j k
    omega
  -- row 0 has a zero
  obtain ⟨k, hk⟩ : ∃ k, N 0 k = 0 := by
    by_contra hno
    push Not at hno
    have e := hNN 0 0
    have : ∀ l, N 0 l * N 0 l = 1 := fun l => pm_mul_self ((hcases 0 l).resolve_left (hno l))
    simp only [this, hd] at e
    simp at e
    omega
  have hdisj : ∀ l, N 0 l = 0 ∨ N k l = 0 := by
    intro l
    by_cases h0 : N 0 l = 0
    · exact Or.inl h0
    · exact Or.inr (hs k l ▸ hsupp 0 l k h0 hk)
  have hnn : ∀ l, 0 ≤ 1 - (N 0 l * N 0 l + N k l * N k l) := by
    intro l
    rcases hdisj l with h0 | h0 <;> rw [h0]
    · rcases hcases k l with h1 | h1 | h1 <;> rw [h1] <;> norm_num
    · rcases hcases 0 l with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have hsum : ∑ l, (1 - (N 0 l * N 0 l + N k l * N k l)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hNN, hNN, hd, hd]
    simp; omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn l).mp hsum
  refine ⟨0, k, fun l => ?_⟩
  have e : 1 - (N 0 l * N 0 l + N k l * N k l) = 0 := hall l (Finset.mem_univ l)
  rcases hdisj l with h0 | h0 <;> rw [h0] at e ⊢
  · rcases hcases k l with h1 | h1 | h1 <;> rw [h1] at e ⊢ <;> simp at e ⊢
  · rcases hcases 0 l with h1 | h1 | h1 <;> rw [h1] at e ⊢ <;> simp at e ⊢

/-- A `±1` row orthogonal to `m` given rows of length `m + 2`, `m` even. -/
theorem exists_row_of_two_missing {m : ℕ} (hm : Even m) (A : Matrix (Fin m) (Fin (m + 2)) ℤ)
    (hpm : PM A) (hA : A * Aᵀ = ((m + 2 : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ z : Fin (m + 2) → ℤ, (∀ k, z k = 1 ∨ z k = -1) ∧ ∀ i, ∑ k, A i k * z k = 0 := by
  obtain ⟨r, hr⟩ := hm
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ,
      M = ((m + 2 : ℕ) : ℤ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) - Aᵀ * A := ⟨_, rfl⟩
  have hAM : A * M = 0 := by
    rw [hM, Matrix.mul_sub, ← Matrix.mul_assoc, hA, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have hsymm : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_mul, transpose_smul, transpose_one, transpose_transpose]
  have hMM : M * M = ((m + 2 : ℕ) : ℤ) • M := by
    conv_lhs => enter [1]; rw [hM]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hAM]; simp
  have hs : ∀ j k, M j k = M k j := fun j k => congrFun (congrFun hsymm k) j
  have hdiag : ∀ j, M j j = 2 := by
    intro j
    have : ∑ i, A i j * A i j = (m : ℤ) := by
      simp [fun i => pm_mul_self (hpm i j)]
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [transpose_apply]
    rw [this]; simp
  have heven : ∀ j k, ∃ t, M j k = 2 * t := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; exact ⟨1, hdiag j⟩
    · have hd := two_dvd_sum_sub_card (fun i => A i j * A i k) (fun i => pm_mul (hpm _ _) (hpm _ _))
      have he : M j k = - ∑ i, A i j * A i k := by
        rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjk, Matrix.mul_apply]
        simp
      rw [Fintype.card_fin] at hd
      have : (2 : ℤ) ∣ M j k := by omega
      exact this
  choose N hN using heven
  have hNN : ∀ j k, ∑ l, N j l * N k l = ((r + 1 : ℕ) : ℤ) * N j k := by
    intro j k
    have e := congrFun (congrFun hMM j) k
    rw [Matrix.mul_apply, Matrix.smul_apply] at e
    simp only [fun l => hs l k] at e
    simp only [hN] at e
    have e2 : ∑ l, 2 * N j l * (2 * N k l) = 4 * ∑ l, N j l * N k l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e3 : ((m + 2 : ℕ) : ℤ) = 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [e2, e3, smul_eq_mul] at e
    have hc : N j k = N k j := by have := hs j k; rw [hN, hN] at this; omega
    rw [hc]
    linarith
  obtain ⟨j, k, hjk⟩ := exists_two_rows (h := r + 1) (by omega) N
    (fun j k => by have := hs j k; rw [hN, hN] at this; omega)
    (fun j => by have := hdiag j; rw [hN] at this; omega) hNN
  have hAN : ∀ i j, ∑ l, A i l * N j l = 0 := by
    intro i j
    have e := congrFun (congrFun hAM i) j
    rw [Matrix.mul_apply] at e
    simp only [fun l => hs l j] at e
    simp only [hN] at e
    have e2 : ∑ l, A i l * (2 * N j l) = 2 * ∑ l, A i l * N j l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e2] at e
    simpa using e
  refine ⟨fun l => N j l + N k l, hjk, fun i => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, hAN, add_zero]

end Reduce

open Reduce

/-- **R2a.** For even `n > 0`, `n - 2` orthogonal `±1` rows of length `n` can be completed to a
Hadamard matrix. (`4 ∣ n` is not assumed; `Even n` cannot be dropped, see `n = 3` below.) -/
theorem hasOrder_of_hasPartial_sub_two {n : ℕ} (hn : Even n) (h0 : 0 < n)
    (h : HasPartial (n - 2) n) : HasOrder n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by obtain ⟨r, hr⟩ := hn; omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨A, hpm, hA⟩ := h
  obtain ⟨z, hz, hAz⟩ := exists_row_of_two_missing (by simpa [Nat.even_add] using hn) A hpm hA
  exact hasOrder_of_hasPartial_pred h0 (hasPartial_succ A hpm hA z hz hAz)

/-- **R2b.** The Hadamard conjecture is equivalent to the existence, for every `k > 0`, of `4k - 2`
orthogonal `±1` rows of length `4k`. -/
theorem conjecture_iff_partial_sub_two :
    Conjecture ↔ ∀ k : ℕ, 0 < k → HasPartial (4 * k - 2) (4 * k) :=
  ⟨fun h k hk => hasPartial_of_hasOrder (Nat.sub_le _ _) (h k hk),
    fun h k hk => hasOrder_of_hasPartial_sub_two ⟨2 * k, by ring⟩ (by omega) (h k hk)⟩

/-- Non-vacuity: two rows of length 4 satisfy the hypothesis of R2a. -/
example : HasPartial (4 - 2) 4 :=
  ⟨!![1, 1, 1, 1; 1, 1, -1, -1], fun i j => by fin_cases i <;> fin_cases j <;> simp, by decide⟩

/-- `Even n` is needed: for `n = 3` one row exists, but there is no Hadamard matrix of order 3. -/
example : HasPartial (3 - 2) 3 ∧ ¬ HasOrder 3 := by
  refine ⟨⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩, fun ⟨H, hH⟩ => ?_⟩
  have := hH.four_dvd_card (by simp)
  simp at this

end HC

/-- info: 'HC.hasOrder_of_hasPartial_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasOrder_of_hasPartial_sub_two

/-- info: 'HC.conjecture_iff_partial_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.conjecture_iff_partial_sub_two
