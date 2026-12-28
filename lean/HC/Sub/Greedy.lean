/-
Lemma G: every `x < 2 ^ T_i` is a sum of at most `b² i (i+1)` members of `K (lvE i)`.
Natural numbers only.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Levels, HC.Asym.Main.
-/
import HC.Sub.Levels
import HC.Asym.Main

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

/-- Zero is the empty sum.
 -/
theorem sumOf_zero (R : ℕ → Prop) (r : ℕ) : Asym.SumOf R r 0 := by
  exact ⟨[], by simp, by simp, by simp⟩

/-- One term.
 -/
theorem sumOf_one {R : ℕ → Prop} {w : ℕ} (hw : R w) : Asym.SumOf R 1 w := by
  exact ⟨[w], by simp, by simp, by simpa using hw⟩

/-- A weaker predicate on the terms.
 -/
theorem sumOf_imp {R R' : ℕ → Prop} {r x : ℕ} (h : ∀ w : ℕ, R w → R' w) (hx : Asym.SumOf R r x) :
    Asym.SumOf R' r x := by
  obtain ⟨ws, hl, hs, hR⟩ := hx
  exact ⟨ws, hl, hs, fun w hw => h w (hR w hw)⟩

/-- Non-vacuity of `Asym.SumOf`: `3` is a sum of at most two terms `1` or `2`.
 -/
example : Asym.SumOf (fun w => w = 1 ∨ w = 2) 2 3 := by
  exact ⟨[1, 2], by simp, by simp, by simp⟩

/-- Negative control: the number of terms counts. `3` is not a sum of at most two
terms `1`.
 -/
example : ¬ Asym.SumOf (fun w => w = 1) 2 3 := by
  rintro ⟨ws, hl, hs, h⟩
  have h1 : ws = List.replicate ws.length 1 := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [h1, List.sum_replicate, smul_eq_mul, mul_one] at hs
  omega

/-- The inner claim `I(r)` of section 2.10: `r` more terms reach `r * J` more bits.




-/
theorem greedy_inner {K : ℕ → ℕ → Prop} {e T J n : ℕ} (hD : Dense K e T J)
    (h0 : ∀ x : ℕ, x < 2 ^ T → Asym.SumOf (K e) n x) :
    ∀ r x : ℕ, x < 2 ^ (r * J) → Asym.SumOf (K e) (n + r) x := by
  intro r
  induction r with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact sumOf_zero _ _
  | succ r ih =>
    intro x hx
    by_cases hT : x < 2 ^ T
    · exact (h0 x hT).mono_r (Nat.le_add_right n (r + 1))
    · obtain ⟨u, hu, ρ, h1, h2⟩ := hD x 1 Nat.one_pos (by rw [mul_one]; exact not_lt.mp hT)
      rw [mul_one] at h1
      have h3 : ρ * 2 ^ J < 2 ^ (r * J) * 2 ^ J := by
        rw [← pow_add, ← Nat.succ_mul]
        exact lt_of_le_of_lt h2 hx
      have h4 := (ih ρ (Nat.lt_of_mul_lt_mul_right h3)).add (sumOf_one hu)
      have h5 : ρ + u = x := by omega
      rwa [h5, add_assoc] at h4

/-- (G) Every `x < 2 ^ T_i` is a sum of at most `b ^ 2 * i * (i + 1)` members of `K (lvE i)`.



-/
theorem greedy {K : ℕ → ℕ → Prop} (hK : Closed K) {b : ℕ} (hb : 4 ≤ b) :
    ∀ i x : ℕ, x < 2 ^ lvT b i → Asym.SumOf (K (lvE i)) (b ^ 2 * i * (i + 1)) x := by
  intro i
  induction i with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa [lvT] using hx
    subst hx0
    exact sumOf_zero _ _
  | succ i ih =>
    intro x hx
    have hT : lvT b (i + 1) = 2 * (i + 1) * b ^ 2 * lvJ b i := by
      unfold lvT lvJ
      ring
    have hn : b ^ 2 * i * (i + 1) + 2 * (i + 1) * b ^ 2 = b ^ 2 * (i + 1) * (i + 1 + 1) := by ring
    rw [hT] at hx
    have h := greedy_inner (dense_level hK hb i) ih _ x hx
    rw [hn] at h
    exact sumOf_imp (fun _ hw => hK.of_le (lvE_le_succ i) hw) h

end Sub
end HC
