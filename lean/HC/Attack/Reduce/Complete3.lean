/-
Completing the last three rows (known mathematics, formalised here).

For even `n > 0`, `n - 3` orthogonal rows of `1, -1` and length `n` can be completed to a Hadamard matrix.
Proof: for `n ≥ 6` three rows exist, which forces `4 ∣ n`. `M = n I - Aᵀ A` has odd entries, diagonal 3,
`A M = 0`, `M M = n M`. Row `0` has sum of squares `3 n`, so some entry `e = M 0 k` is `1` or `-1` (otherwise
all squares are at least 9). Then `z = (M 0 - e M k) / 2` is an integer vector with `A z = 0` and
`∑ z² = n`; a count mod 4 shows that all its entries are odd, so they are `1, -1`. This gives `n - 2` rows;
`Complete2` gives the last two.
-/
import HC.Attack.Reduce.Complete2

open Matrix

namespace HC

namespace Reduce

/-- Three orthogonal `±1` rows of length `n` force `4 ∣ n`. -/
theorem four_dvd_of_three_rows {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (hpm : PM A)
    (hA : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)) (hr : 3 ≤ r) : 4 ∣ n := by
  have hrow : ∀ i j, ∑ k, A i k * A j k = if i = j then (n : ℤ) else 0 := by
    intro i j
    have e := congrFun (congrFun hA i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simpa using e
  obtain ⟨a, ha⟩ : ∃ a : Fin r, a.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin r, b.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin r, c.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hac : a ≠ c := fun h => by rw [h] at ha; omega
  have hba : b ≠ a := fun h => by rw [h] at hb; omega
  have hbc : b ≠ c := fun h => by rw [h] at hb; omega
  have hsum : ∑ k, (A a k + A b k) * (A a k + A c k) = (n : ℤ) := by
    have e : ∀ k, (A a k + A b k) * (A a k + A c k)
        = A a k * A a k + A a k * A c k + A b k * A a k + A b k * A c k := fun k => by ring
    simp only [e, Finset.sum_add_distrib, hrow]
    simp [hac, hba, hbc]
  have hd : (4 : ℤ) ∣ ∑ k, (A a k + A b k) * (A a k + A c k) := by
    refine Finset.dvd_sum fun k _ => ?_
    rcases hpm a k with h1 | h1 <;> rcases hpm b k with h2 | h2 <;> rcases hpm c k with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num
  rw [hsum] at hd
  exact_mod_cast hd

/-- For three `±1` vectors of length `m`, the pairwise products add up to `3 m` mod 4. -/
theorem four_dvd_three_products {m : ℕ} (x y w : Fin m → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    (4 : ℤ) ∣ ∑ i, x i * y i + ∑ i, x i * w i + ∑ i, y i * w i - 3 * m := by
  have h : ∑ i, x i * y i + ∑ i, x i * w i + ∑ i, y i * w i - 3 * (m : ℤ)
      = ∑ i, (x i * y i + x i * w i + y i * w i - 3) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm]
  rw [h]
  refine Finset.dvd_sum fun i _ => ?_
  rcases hx i with h1 | h1 <;> rcases hy i with h2 | h2 <;> rcases hw i with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

/-- A `±1` row orthogonal to `m` given rows of length `m + 3`, when `4 ∣ m + 3`. -/
theorem exists_row_of_three_missing {m : ℕ} (hm : 4 ∣ m + 3) (A : Matrix (Fin m) (Fin (m + 3)) ℤ)
    (hpm : PM A) (hA : A * Aᵀ = ((m + 3 : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ z : Fin (m + 3) → ℤ, (∀ k, z k = 1 ∨ z k = -1) ∧ ∀ i, ∑ k, A i k * z k = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ,
      M = ((m + 3 : ℕ) : ℤ) • (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ) - Aᵀ * A := ⟨_, rfl⟩
  have hAM : A * M = 0 := by
    rw [hM, Matrix.mul_sub, ← Matrix.mul_assoc, hA, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self]
  have hsymm : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_mul, transpose_smul, transpose_one, transpose_transpose]
  have hMM : M * M = ((m + 3 : ℕ) : ℤ) • M := by
    conv_lhs => enter [1]; rw [hM]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hAM]; simp
  have hs : ∀ j k, M j k = M k j := fun j k => congrFun (congrFun hsymm k) j
  have hdiag : ∀ j, M j j = 3 := by
    intro j
    have : ∑ i, A i j * A i j = (m : ℤ) := by
      simp [fun i => pm_mul_self (hpm i j)]
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [transpose_apply]
    rw [this]; simp
  have hoff : ∀ j k, j ≠ k → M j k = - ∑ i, A i j * A i k := by
    intro j k hjk
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjk, Matrix.mul_apply]
    simp
  have hodd : ∀ j k, ∃ t, M j k = 2 * t + 1 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; exact ⟨1, hdiag j⟩
    · have hd := two_dvd_sum_sub_card (fun i => A i j * A i k) (fun i => pm_mul (hpm _ _) (hpm _ _))
      rw [Fintype.card_fin] at hd
      have he := hoff j k hjk
      exact ⟨(M j k - 1) / 2, by omega⟩
  have hthree : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (4 : ℤ) ∣ M j i + M k i + M j k - 1 := by
    intro i j k hij hik hjk
    have hd := four_dvd_three_products (fun r => A r i) (fun r => A r j) (fun r => A r k)
      (fun r => hpm r i) (fun r => hpm r j) (fun r => hpm r k)
    have h1 := hoff i j hij
    have h2 := hoff i k hik
    have h3 := hoff j k hjk
    rw [hs j i, hs k i]
    omega
  have hNN : ∀ j k, ∑ l, M j l * M k l = ((m : ℤ) + 3) * M j k := by
    intro j k
    have e := congrFun (congrFun hMM j) k
    rw [Matrix.mul_apply, Matrix.smul_apply] at e
    simp only [fun l => hs l k] at e
    rw [hs j k]
    simpa using e
  -- row 0 has an entry `1` or `-1`
  obtain ⟨k, hk⟩ : ∃ k, M 0 k = 1 ∨ M 0 k = -1 := by
    by_contra hno
    push Not at hno
    have h9 : ∀ l, 0 ≤ M 0 l * M 0 l - 9 := by
      intro l
      obtain ⟨t, ht⟩ := hodd 0 l
      obtain ⟨h1, h2⟩ := hno l
      rcases (by omega : 3 ≤ M 0 l ∨ M 0 l ≤ -3) with h | h <;> nlinarith
    have hsum := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => h9 l
    rw [Finset.sum_sub_distrib, hNN, hdiag] at hsum
    simp at hsum
    omega
  have h0k : (0 : Fin (m + 3)) ≠ k := by
    rintro rfl
    rw [hdiag] at hk; omega
  obtain ⟨e, he⟩ : ∃ e, e = M 0 k := ⟨_, rfl⟩
  rw [← he] at hk
  have hz : ∀ i, ∃ t, M 0 i - e * M k i = 2 * t := by
    intro i
    obtain ⟨a, ha⟩ := hodd 0 i
    obtain ⟨b, hb⟩ := hodd k i
    rcases hk with h | h <;> rw [h, ha, hb]
    · exact ⟨a - b, by ring⟩
    · exact ⟨a + b + 1, by ring⟩
  choose z hz using hz
  have hzodd : ∀ i, z i ≠ 0 := by
    intro i h0
    have h1 := hz i
    rw [h0] at h1
    by_cases hi0 : i = 0
    · subst hi0
      rw [hdiag, hs k 0, ← he] at h1
      rcases hk with h | h <;> rw [h] at h1 <;> omega
    · by_cases hik : i = k
      · subst hik
        rw [hdiag, ← he] at h1
        rcases hk with h | h <;> rw [h] at h1 <;> omega
      · have h4 := hthree i 0 k hi0 hik h0k
        obtain ⟨a, ha⟩ := hodd 0 i
        obtain ⟨b, hb⟩ := hodd k i
        rw [← he] at h4
        rcases hk with h | h <;> rw [h] at h1 h4 <;> omega
  have hzsq : ∑ i, z i * z i = (m : ℤ) + 3 := by
    have e1 : ∀ i, 4 * (z i * z i)
        = M 0 i * M 0 i + e * e * (M k i * M k i) - 2 * e * (M 0 i * M k i) := by
      intro i
      have : 4 * (z i * z i) = (2 * z i) * (2 * z i) := by ring
      rw [this, ← hz i]; ring
    have e2 : 4 * ∑ i, z i * z i = 4 * ((m : ℤ) + 3) := by
      rw [Finset.mul_sum]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hNN, hdiag,
        ← he]
      rcases hk with h | h <;> rw [h] <;> ring
    omega
  have hge : ∀ i, 0 ≤ z i * z i - 1 := fun i => by
    have := mul_self_pos.mpr (hzodd i)
    omega
  have hzero : ∑ i, (z i * z i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hzsq]; simp
  have hone := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hge i)).mp hzero
  refine ⟨z, fun i => mul_self_eq_one_iff.mp (sub_eq_zero.mp (hone i (Finset.mem_univ i))),
    fun i => ?_⟩
  have hAN : ∀ j, ∑ l, A i l * M j l = 0 := by
    intro j
    have e := congrFun (congrFun hAM i) j
    rw [Matrix.mul_apply] at e
    simp only [fun l => hs l j] at e
    simpa using e
  have e3 : 2 * ∑ l, A i l * z l = ∑ l, A i l * M 0 l - e * ∑ l, A i l * M k l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : 2 * (A i l * z l) = A i l * (2 * z l) := by ring
    rw [this, ← hz l]; ring
  rw [hAN, hAN] at e3
  omega

end Reduce

open Reduce

/-- **R3a.** For even `n > 0`, `n - 3` orthogonal `±1` rows of length `n` can be completed to a
Hadamard matrix. (`4 ∣ n` is not assumed: three rows force it when `n ≥ 6`, and order 2 exists.
`Even n` cannot be dropped, see `n = 3` below.) -/
theorem hasOrder_of_hasPartial_sub_three {n : ℕ} (hn : Even n) (h0 : 0 < n)
    (h : HasPartial (n - 3) n) : HasOrder n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by obtain ⟨r, hr⟩ := hn; omega
    exact hasOrder_of_hasPartial_pred h0 ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [Nat.add_sub_cancel] at h
    obtain ⟨A, hpm, hA⟩ := h
    have h4 : 4 ∣ m + 3 := by
      rcases Nat.lt_or_ge m 3 with hm | hm
      · obtain ⟨r, hr⟩ := hn; omega
      · exact four_dvd_of_three_rows A hpm hA hm
    obtain ⟨z, hz, hAz⟩ := exists_row_of_three_missing h4 A hpm hA
    exact hasOrder_of_hasPartial_sub_two hn h0 (hasPartial_succ A hpm hA z hz hAz)

/-- **R3b.** The Hadamard conjecture is equivalent to the existence, for every `k > 0`, of `4k - 3`
orthogonal `±1` rows of length `4k`. -/
theorem conjecture_iff_partial_sub_three :
    Conjecture ↔ ∀ k : ℕ, 0 < k → HasPartial (4 * k - 3) (4 * k) :=
  ⟨fun h k hk => hasPartial_of_hasOrder (Nat.sub_le _ _) (h k hk),
    fun h k hk => hasOrder_of_hasPartial_sub_three ⟨2 * k, by ring⟩ (by omega) (h k hk)⟩

/-- Non-vacuity: one row of length 4 satisfies the hypothesis of R3a. -/
example : HasPartial (4 - 3) 4 :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩

/-- `Even n` is needed: for `n = 3` the hypothesis holds (no row), but no Hadamard matrix of order 3
exists. -/
example : HasPartial (3 - 3) 3 ∧ ¬ HasOrder 3 := by
  refine ⟨⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩, fun ⟨H, hH⟩ => ?_⟩
  have := hH.four_dvd_card (by simp)
  simp at this

end HC

/-- info: 'HC.hasOrder_of_hasPartial_sub_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasOrder_of_hasPartial_sub_three

/-- info: 'HC.conjecture_iff_partial_sub_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.conjecture_iff_partial_sub_three
