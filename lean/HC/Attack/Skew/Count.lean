/-
Every natural number is a sum of `O(sqrt(log x))` members of `KLen 3`.
Natural numbers only. `SumOf` is `HC.Asym.SumOf` (a list of at most `r`
terms; the term `0` is allowed, as `KLen e 0` holds).
Depends on: HC.Sub.Greedy (`Dense`, `dense_level`, `greedy`), HC.Sub.Final (`klen_closed`).
-/
import HC.Sub.Greedy
import HC.Sub.Final

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Skew

open Asym (SumOf)

/-- Greedy from a start: `r` more terms reach `r * J` more bits above the threshold `T`. -/
theorem greedy_from {K : ℕ → ℕ → Prop} {e T J n : ℕ} (hD : Sub.Dense K e T J)
    (h0 : ∀ y : ℕ, y < 2 ^ T → SumOf (K e) n y) :
    ∀ r x : ℕ, x < 2 ^ (T + r * J) → SumOf (K e) (n + r) x := by
  intro r
  induction r with
  | zero =>
    intro x hx
    exact h0 x (by simpa using hx)
  | succ r ih =>
    intro x hx
    by_cases hT : x < 2 ^ T
    · exact (h0 x hT).mono_r (Nat.le_add_right n (r + 1))
    · obtain ⟨u, hu, ρ, h1, h2⟩ := hD x 1 Nat.one_pos (by rw [mul_one]; exact not_lt.mp hT)
      rw [mul_one] at h1
      have h3 : ρ * 2 ^ J < 2 ^ (T + r * J) * 2 ^ J := by
        rw [← pow_add, add_assoc, ← Nat.succ_mul]
        exact lt_of_le_of_lt h2 hx
      have h4 := (ih ρ (Nat.lt_of_mul_lt_mul_right h3)).add (Sub.sumOf_one hu)
      have h5 : ρ + u = x := by omega
      rwa [h5, add_assoc] at h4

/-- For every `B ≥ 4`, every `x < 2 ^ (2 * B ^ 2)` is a sum of at most `5 * B + 12` members of `KLen 3`. -/
theorem sumOf_klen_three_of_lt {B : ℕ} (hB : 4 ≤ B) :
    ∀ x : ℕ, x < 2 ^ (2 * B ^ 2) → SumOf (Sub.KLen 3) (5 * B + 12) x := by
  induction B, hB using Nat.le_induction with
  | base =>
    intro x hx
    exact Sub.greedy Sub.klen_closed (le_refl 4) 1 x hx
  | succ B hB ih =>
    intro x hx
    have hD : Sub.Dense Sub.KLen 3 (2 * B ^ 2) B := by
      have h := Sub.dense_level Sub.klen_closed hB 1
      have hT : Sub.lvT B 1 = 2 * B ^ 2 := by
        unfold Sub.lvT
        ring
      have hJ : Sub.lvJ B 1 = B := pow_one B
      rw [hT, hJ] at h
      exact h
    have hle : 2 * (B + 1) ^ 2 ≤ 2 * B ^ 2 + 5 * B := by nlinarith
    exact (greedy_from hD ih 5 x
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hle))).mono_r (by omega)

/-- Every natural number is a sum of at most `5 * √(log₂ x / 2) + 32` members of `KLen 3`
(integer square root, integer logarithm, integer division). -/
theorem sumOf_klen_three (x : ℕ) : SumOf (Sub.KLen 3) (5 * Nat.sqrt (Nat.log 2 x / 2) + 32) x := by
  have hx : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hs : Nat.log 2 x / 2 < (Nat.sqrt (Nat.log 2 x / 2) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  generalize Nat.sqrt (Nat.log 2 x / 2) = s at hs ⊢
  have hle : Nat.log 2 x + 1 ≤ 2 * (s + 4) ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ (s + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact (sumOf_klen_three_of_lt (Nat.le_add_left 4 s) x
    (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hle))).mono_r (by omega)

/-- The same with the terms indexed by `Fin n`. -/
theorem sumOf_klen_three_le (x : ℕ) : ∃ n, n ≤ 5 * Nat.sqrt (Nat.log 2 x / 2) + 32 ∧
    ∃ u : Fin n → ℕ, (∀ j, Sub.KLen 3 (u j)) ∧ ∑ j, u j = x := by
  obtain ⟨ws, hl, hs, hR⟩ := sumOf_klen_three x
  exact ⟨ws.length, hl, ws.get, fun j => hR _ (List.get_mem ws j), by
    rw [← hs, ← List.sum_ofFn, List.ofFn_get]⟩

/-- Negative control: the number of terms matters. `1` is not a sum of zero members of `KLen 3`. -/
example : ¬ SumOf (Sub.KLen 3) 0 1 := by
  rintro ⟨ws, hl, hs, -⟩
  have h : ws = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  subst h
  simp at hs

/-- info: 'HC.Skew.sumOf_klen_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_klen_three

/-- info: 'HC.Skew.sumOf_klen_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_klen_three_le

end Skew
end HC
