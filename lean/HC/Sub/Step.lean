/-
Lemma: from `Dense K e' T' J'` to `Dense K (2e'+1) (b·c) (b·J')`.
Natural numbers only.



The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Dense.
-/
import HC.Sub.Dense

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

/-- The claim `P(k)` of section 2.8: a length `ell` of `K e`, a split `s + d = B` of the top exponent
with `s ≤ k * c`, and a residual `ρ` that is already small enough or has shrunk `k` times. -/
def St (K : ℕ → ℕ → Prop) (e J J' c B p q k : ℕ) : Prop :=
  ∃ ell s d ρ : ℕ, K e ell ∧ 0 < ell ∧ s ≤ k * c ∧ s + d = B ∧ ell * 2 ^ d * q + ρ = p ∧
    (ρ * 2 ^ J ≤ p ∨ ρ * 2 ^ (k * J') ≤ 2 ^ B * q)

/-- `P(0)`: start from the leading power of two.

-/
theorem st_zero {K : ℕ → ℕ → Prop} (hK : Closed K) (e J J' c : ℕ) {B p q : ℕ}
    (h1 : 2 ^ B * q ≤ p) (h2 : p < 2 ^ (B + 1) * q) : St K e J J' c B p q 0 := by
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨1, 0, B, ρ, hK.one e, Nat.one_pos, Nat.zero_le _, Nat.zero_add B, ?_, Or.inr ?_⟩
  · rw [one_mul]
    exact hρ.symm
  · have h3 : 2 ^ (B + 1) * q = 2 * (2 ^ B * q) := by ring
    rw [Nat.zero_mul, pow_zero, mul_one]
    omega

/-- Step (a): the target of the inner approximation is above its threshold.
 -/
theorem corr_scale {u q ρ p J T' : ℕ} (h : u * q + ρ = p) (hlt : p < ρ * 2 ^ J) :
    2 ^ T' * (u * q) ≤ 2 ^ (T' + J) * ρ := by
  have h1 : u * q ≤ 2 ^ J * ρ := by
    rw [mul_comm (2 ^ J) ρ]
    omega
  calc 2 ^ T' * (u * q) ≤ 2 ^ T' * (2 ^ J * ρ) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (T' + J) * ρ := by rw [pow_add, mul_assoc]

/-- Step (f): the corrected length `u'` is still below the target, and the new residual is `ρ₂ / 2 ^ α`.



-/
theorem corr_resid {u u' q ρ ρ₂ p g α : ℕ} (h : u * q + ρ = p)
    (hg : g * (u * q) + ρ₂ = 2 ^ α * ρ) (hu' : u' * 2 ^ α = u * (2 ^ α + g)) :
    ∃ ρ' : ℕ, u' * q + ρ' = p ∧ ρ₂ = 2 ^ α * ρ' := by
  have hpos : 0 < 2 ^ α := Nat.two_pow_pos α
  have key : 2 ^ α * p = 2 ^ α * (u' * q) + ρ₂ := by
    calc 2 ^ α * p = 2 ^ α * (u * q) + 2 ^ α * ρ := by rw [← h, mul_add]
      _ = 2 ^ α * (u * q) + (g * (u * q) + ρ₂) := by rw [hg]
      _ = u * (2 ^ α + g) * q + ρ₂ := by ring
      _ = u' * 2 ^ α * q + ρ₂ := by rw [hu']
      _ = 2 ^ α * (u' * q) + ρ₂ := by ring
  have hle : u' * q ≤ p := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    rw [key]
    exact Nat.le_add_right _ _
  obtain ⟨ρ', hρ'⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨ρ', hρ'.symm, ?_⟩
  rw [hρ', mul_add] at key
  exact (Nat.add_left_cancel key).symm

/-- Step (g): the residual shrinks by the factor `2 ^ J'`.
 -/
theorem corr_contract {ρ ρ' ρ₂ α J' : ℕ} (h1 : ρ₂ = 2 ^ α * ρ') (h2 : ρ₂ * 2 ^ J' ≤ 2 ^ α * ρ) :
    ρ' * 2 ^ J' ≤ ρ := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos α)
  rw [← mul_assoc, ← h1]
  exact h2

/-- Step (c): the corrected length is in the family.

-/
theorem corr_mem {K : ℕ → ℕ → Prop} (hK : Closed K) (α : ℕ) {e' ell g : ℕ} (he' : 0 < e')
    (hell : K (2 * e' + 1) ell) (hg : K e' g) :
    K (2 * e' + 1) (2 ^ (2 * e' + 1) * ell * (2 ^ α + g)) := by
  obtain ⟨e'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero he'.ne'
  exact hK.mul hell (hK.add (hK.two_pow e'' α) hg)

/-- Step (d): the shift budget.

-/
theorem corr_exp {s d k c e α B : ℕ} (hs : s ≤ k * c) (hsd : s + d = B) (hc : c = e + α)
    (hB : (k + 1) * c ≤ B) : ∃ d' : ℕ, s + c ≤ (k + 1) * c ∧ s + c + d' = B ∧ d = d' + e + α := by
  have h1 : (k + 1) * c = k * c + c := Nat.succ_mul k c
  have h2 : s + c ≤ (k + 1) * c := by omega
  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (le_trans h2 hB)
  exact ⟨d', h2, hd'.symm, by omega⟩

/-- Step (e): the powers of two of the corrected length.
 -/
theorem corr_pow (ell g e α d' : ℕ) :
    2 ^ e * ell * (2 ^ α + g) * 2 ^ d' * 2 ^ α = ell * 2 ^ (d' + e + α) * (2 ^ α + g) := by
  rw [pow_add, pow_add]
  ring

/-- One correction: from a state at `k` whose residual is still too large to `P(k + 1)`.



-/
theorem st_correct {K : ℕ → ℕ → Prop} (hK : Closed K) {e' T' J' J c B p q k ell s d ρ : ℕ}
    (he' : 0 < e') (hD : Dense K e' T' J') (hc : c = 2 * e' + 1 + (T' + J)) (hB : (k + 1) * c ≤ B)
    (hq : 0 < q) (hell : K (2 * e' + 1) ell) (hpos : 0 < ell) (hs : s ≤ k * c) (hsd : s + d = B)
    (hp : ell * 2 ^ d * q + ρ = p) (hlt : p < ρ * 2 ^ J) (hρ : ρ * 2 ^ (k * J') ≤ 2 ^ B * q) :
    St K (2 * e' + 1) J J' c B p q (k + 1) := by
  have hu0 : 0 < ell * 2 ^ d := Nat.mul_pos hpos (Nat.two_pow_pos d)
  obtain ⟨g, hg, ρ₂, hg1, hg2⟩ := hD (2 ^ (T' + J) * ρ) (ell * 2 ^ d * q) (Nat.mul_pos hu0 hq)
    (corr_scale hp hlt)
  obtain ⟨d', hs', hsd', hd⟩ := corr_exp hs hsd hc hB
  have hu' : 2 ^ (2 * e' + 1) * ell * (2 ^ (T' + J) + g) * 2 ^ d' * 2 ^ (T' + J)
      = ell * 2 ^ d * (2 ^ (T' + J) + g) := by
    rw [hd]
    exact corr_pow ell g (2 * e' + 1) (T' + J) d'
  obtain ⟨ρ', hρ', hρ₂⟩ := corr_resid hp hg1 hu'
  have hcon : ρ' * 2 ^ J' ≤ ρ := corr_contract hρ₂ hg2
  refine ⟨2 ^ (2 * e' + 1) * ell * (2 ^ (T' + J) + g), s + c, d', ρ',
    corr_mem hK (T' + J) he' hell hg, ?_, hs', hsd', hρ', Or.inr ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hpos)
      (Nat.add_pos_left (Nat.two_pow_pos _) g)
  · calc ρ' * 2 ^ ((k + 1) * J') = ρ' * 2 ^ J' * 2 ^ (k * J') := by
          rw [Nat.succ_mul, pow_add]
          ring
      _ ≤ ρ * 2 ^ (k * J') := Nat.mul_le_mul_right _ hcon
      _ ≤ 2 ^ B * q := hρ

/-- `P(k)` implies `P(k + 1)`.

-/
theorem st_succ {K : ℕ → ℕ → Prop} (hK : Closed K) {e' T' J' J c B p q k : ℕ}
    (he' : 0 < e') (hD : Dense K e' T' J') (hc : c = 2 * e' + 1 + (T' + J)) (hB : (k + 1) * c ≤ B)
    (hq : 0 < q) (h : St K (2 * e' + 1) J J' c B p q k) : St K (2 * e' + 1) J J' c B p q (k + 1) := by
  obtain ⟨ell, s, d, ρ, hell, hpos, hs, hsd, hp, hor⟩ := h
  by_cases hsmall : ρ * 2 ^ J ≤ p
  · exact ⟨ell, s, d, ρ, hell, hpos,
      le_trans hs (Nat.mul_le_mul_right c (Nat.le_succ k)), hsd, hp, Or.inl hsmall⟩
  · exact st_correct hK he' hD hc hB hq hell hpos hs hsd hp (Nat.lt_of_not_le hsmall)
      (hor.resolve_left hsmall)

/-- `P(k)` for every `k ≤ b`.

-/
theorem st_all {K : ℕ → ℕ → Prop} (hK : Closed K) {e' T' J' c B p q : ℕ} (b : ℕ)
    (he' : 0 < e') (hD : Dense K e' T' J') (hc : c = 2 * e' + 1 + (T' + b * J')) (hB : b * c ≤ B)
    (hq : 0 < q) (h1 : 2 ^ B * q ≤ p) (h2 : p < 2 ^ (B + 1) * q) :
    ∀ k : ℕ, k ≤ b → St K (2 * e' + 1) (b * J') J' c B p q k := by
  intro k
  induction k with
  | zero => exact fun _ => st_zero hK _ _ _ _ h1 h2
  | succ k ih =>
    intro hk
    exact st_succ hK he' hD hc (le_trans (Nat.mul_le_mul_right c hk) hB) hq
      (ih (Nat.le_of_succ_le hk))

/-- The step of the approximation lemma.




-/
theorem dense_step {K : ℕ → ℕ → Prop} (hK : Closed K) {e' T' J' : ℕ} (he' : 0 < e')
    (hD : Dense K e' T' J') (b : ℕ) :
    Dense K (2 * e' + 1) (b * (2 * e' + 1 + (T' + b * J'))) (b * J') := by
  intro p q hq hp
  have hqp : q ≤ p := le_trans (Nat.le_mul_of_pos_left q (Nat.two_pow_pos _)) hp
  obtain ⟨B, h1, h2⟩ := exists_top hq hqp
  have hB : b * (2 * e' + 1 + (T' + b * J')) ≤ B := by
    have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hp h2)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h3)
  obtain ⟨ell, s, d, ρ, hell, -, -, -, hpe, hor⟩ :=
    st_all hK b he' hD rfl hB hq h1 h2 b le_rfl
  refine ⟨2 ^ d * ell, hK.two_pow_mul hell d, ρ, ?_, ?_⟩
  · rw [mul_comm (2 ^ d) ell]
    exact hpe
  · exact hor.elim id fun h => le_trans h h1

/-- Non-vacuity: one step from level `0` with `b = 2` gives width exponent `3`, threshold
`10 = 2 * (3 + (0 + 2 * 1))`, precision `2`.
 -/
example {K : ℕ → ℕ → Prop} (hK : Closed K) : Dense K 3 10 2 := by
  exact dense_step hK Nat.one_pos (dense_zero hK 0) 2

end Sub
end HC
