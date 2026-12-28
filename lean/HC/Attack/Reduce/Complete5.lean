/-
Completing the last five rows (known mathematics, formalised here).

Five missing rows, `4 ∣ n`: `M = n I - Aᵀ A` (`exists_gram`) has diagonal 5, odd entries, between -5 and 5.
Case A: some off-diagonal entry is `3` or `-3`; the general step of Complete4 gives one more row, then four remain.
Case B: all off-diagonal entries are `1, -1, 5, -5`. This is impossible: `M a b + M a c + M b c ≡ 3 (mod 4)` makes
every product `M a b * M a c * M b c` positive, and then `∑ l, M o j * M o l * M j l = n` with `M o j = 1, -1`
has all its `n` terms at least 1 and one of them equal to 5.
-/
import HC.Attack.Reduce.Complete4

open Matrix

namespace HC

namespace Reduce

/-- Case B is impossible: no symmetric `M` with `M M = n M`, diagonal 5, off-diagonal entries `1, -1, 5, -5` and
`M a b + M a c + M b c ≡ 3 (mod 4)` for distinct `a, b, c`. -/
theorem false_of_entries_one_five {n : ℕ} (h0 : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ j k, M j k = M k j) (hdiag : ∀ j, M j j = 5)
    (hMM : ∀ j k, ∑ l, M j l * M k l = (n : ℤ) * M j k)
    (h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (4 : ℤ) ∣ M a b + M a c + M b c - 3)
    (hval : ∀ j k, j ≠ k → M j k = 1 ∨ M j k = -1 ∨ M j k = 5 ∨ M j k = -5) : False := by
  obtain ⟨o⟩ : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  -- row `o` has an entry `1` or `-1`, otherwise its squared norm is `25 n`, not `5 n`
  obtain ⟨j, hj, h1⟩ : ∃ j, o ≠ j ∧ (M o j = 1 ∨ M o j = -1) := by
    by_contra hno
    have h25 : ∀ k, M o k * M o k = 25 := by
      intro k
      by_cases hk : o = k
      · rw [← hk, hdiag]; norm_num
      · have h2 : ¬ (M o k = 1 ∨ M o k = -1) := fun h => hno ⟨k, hk, h⟩
        rcases hval o k hk with h | h | h | h
        · exact absurd (Or.inl h) h2
        · exact absurd (Or.inr h) h2
        · rw [h]; norm_num
        · rw [h]; norm_num
    have e := hMM o o
    simp only [h25, hdiag] at e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    omega
  have hsum : ∑ l, M o j * (M o l * M j l) = (n : ℤ) := by
    rw [← Finset.mul_sum, hMM]
    rcases h1 with h | h <;> rw [h] <;> ring
  have ho : M o j * (M o o * M j o) = 5 := by
    rw [hdiag, hs j o]
    rcases h1 with h | h <;> rw [h] <;> norm_num
  have hge : ∀ l, 1 ≤ M o j * (M o l * M j l) := by
    intro l
    by_cases hlo : o = l
    · rw [← hlo, ho]; norm_num
    · by_cases hlj : j = l
      · rw [← hlj, hdiag]
        rcases h1 with h | h <;> rw [h] <;> norm_num
      · have hd := h3 o j l hj hlo hlj
        rcases h1 with a | a <;> rcases hval o l hlo with b | b | b | b <;>
          rcases hval j l hlj with c | c | c | c <;> rw [a, b, c] at hd ⊢ <;> omega
  have hlt : ∑ _l : Fin n, (1 : ℤ) < ∑ l, M o j * (M o l * M j l) :=
    Finset.sum_lt_sum (fun l _ => hge l) ⟨o, Finset.mem_univ o, by rw [ho]; norm_num⟩
  rw [hsum] at hlt
  simp at hlt

/-- A `±1` row orthogonal to `m = n - 5` given rows of length `n`, when `4 ∣ n`. -/
theorem exists_row_of_five_missing {m n : ℕ} (hmr : m + 5 = n) (h4 : 4 ∣ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ z : Fin n → ℤ, (∀ c, z c = 1 ∨ z c = -1) ∧ ∀ i, ∑ c, A i c * z c = 0 := by
  obtain ⟨M, _, hs, hdiag', hoff, hMM⟩ := exists_gram hmr A hpm hA
  have hdiag : ∀ j, M j j = 5 := fun j => by rw [hdiag']; norm_num
  have hn : (0 : ℤ) < n := by omega
  by_cases hA3 : ∃ j k, j ≠ k ∧ (M j k = 3 ∨ M j k = -3)
  · obtain ⟨j, k, hjk, h⟩ := hA3
    have h1 := hoff j k hjk
    refine exists_row_of_close_columns hmr h4 A hpm hA j k hjk ?_
    rcases h with h | h
    · right; push_cast; omega
    · left; push_cast; omega
  · exfalso
    have hbound : ∀ j k (s : ℤ), 0 ≤ 5 + s * s * 5 - 2 * s * M j k := by
      intro j k s
      have h1 : 0 ≤ ∑ l, (M j l - s * M k l) * (M j l - s * M k l) :=
        Finset.sum_nonneg fun l _ => mul_self_nonneg _
      have e : ∀ l, (M j l - s * M k l) * (M j l - s * M k l)
          = M j l * M j l + s * s * (M k l * M k l) - 2 * s * (M j l * M k l) := fun l => by ring
      have e2 : ∑ l, (M j l - s * M k l) * (M j l - s * M k l)
          = (n : ℤ) * (5 + s * s * 5 - 2 * s * M j k) := by
        simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hMM, hdiag]
        ring
      rw [e2] at h1
      exact nonneg_of_mul_nonneg_right h1 hn
    refine false_of_entries_one_five (by omega) M hs hdiag hMM ?_ ?_
    · intro a b c hab hac hbc
      have h1 := four_dvd_three_products (fun i => A i a) (fun i => A i b) (fun i => A i c)
        (fun i => hpm i a) (fun i => hpm i b) (fun i => hpm i c)
      have h2 := hoff a b hab
      have h3 := hoff a c hac
      have h5 := hoff b c hbc
      omega
    · intro j k hjk
      have hd := two_dvd_sum_sub_card (fun i => A i j * A i k) (fun i => pm_mul (hpm _ _) (hpm _ _))
      rw [Fintype.card_fin] at hd
      have he := hoff j k hjk
      have h1 := hbound j k 1
      have h2 := hbound j k (-1)
      have h3 : ¬ (M j k = 3 ∨ M j k = -3) := fun h => hA3 ⟨j, k, hjk, h⟩
      omega

end Reduce

open Reduce

/-- **R5a.** For `4 ∣ n`, `n > 0`, `n - 5` orthogonal `±1` rows of length `n` can be completed to a Hadamard
matrix. (For `n = 4` the subtraction gives zero rows. `4 ∣ n` cannot be weakened to `Even n`, see `n = 6` below.) -/
theorem hasOrder_of_hasPartial_sub_five {n : ℕ} (hn : 4 ∣ n) (h0 : 0 < n)
    (h : HasPartial (n - 5) n) : HasOrder n := by
  by_cases h4 : n = 4
  · subst h4
    exact hasOrder_of_hasPartial_sub_four hn h0 h
  · obtain ⟨A, hpm, hA⟩ := h
    obtain ⟨z, hz, hAz⟩ := exists_row_of_five_missing (by omega) hn A hpm hA
    have h5 := hasPartial_succ A hpm hA z hz hAz
    rw [show n - 5 + 1 = n - 4 by omega] at h5
    exact hasOrder_of_hasPartial_sub_four hn h0 h5

/-- **R5b.** The Hadamard conjecture is equivalent to the existence, for every `k > 0`, of `4k - 5`
orthogonal `±1` rows of length `4k` (zero rows when `k = 1`). -/
theorem conjecture_iff_partial_sub_five :
    Conjecture ↔ ∀ k : ℕ, 0 < k → HasPartial (4 * k - 5) (4 * k) :=
  ⟨fun h k hk => hasPartial_of_hasOrder (Nat.sub_le _ _) (h k hk),
    fun h k hk => hasOrder_of_hasPartial_sub_five ⟨k, rfl⟩ (by omega) (h k hk)⟩

/-- Non-vacuity: three rows of length 8 satisfy the hypothesis of R5a. -/
example : HasPartial (8 - 5) 8 :=
  ⟨!![1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, -1, -1, -1, -1; 1, 1, -1, -1, 1, 1, -1, -1],
    fun i j => by fin_cases i <;> fin_cases j <;> simp, by decide⟩

/-- `4 ∣ n` cannot be weakened to `Even n`: for `n = 6` one row exists, but there is no Hadamard matrix of
order 6. -/
example : HasPartial (6 - 5) 6 ∧ ¬ HasOrder 6 := by
  refine ⟨⟨!![1, 1, 1, 1, 1, 1], fun i j => by fin_cases i; fin_cases j <;> simp, by decide⟩,
    fun ⟨H, hH⟩ => ?_⟩
  have h := hH.four_dvd_card (by simp)
  rw [Fintype.card_fin] at h
  omega

end HC

/-- info: 'HC.hasOrder_of_hasPartial_sub_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasOrder_of_hasPartial_sub_five

/-- info: 'HC.conjecture_iff_partial_sub_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.conjecture_iff_partial_sub_five
