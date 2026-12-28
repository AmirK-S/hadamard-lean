/-
The six closure rules as an interface, and the notion of approximation.
Natural numbers only.



The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: Mathlib.
-/
import Mathlib

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

/-- The six closure rules that the arithmetic uses. -/
structure Closed (K : ℕ → ℕ → Prop) : Prop where
  zero : ∀ e : ℕ, K e 0
  one : ∀ e : ℕ, K e 1
  of_le : ∀ {e e' l : ℕ}, e ≤ e' → K e l → K e' l
  double : ∀ {e l : ℕ}, K (e + 1) l → K (e + 1) (2 * l)
  add : ∀ {e a b : ℕ}, K e a → K e b → K (2 * e + 1) (a + b)
  mul : ∀ {e l n : ℕ}, K e l → K e n → K e (2 ^ e * l * n)

/-- Non-vacuity: the rules can be met (by the family of all numbers). The real instance is
`klen_closed` (FN3).
 -/
example : Closed (fun _ _ => True) := by
  constructor <;> intros <;> trivial

/-- Negative control: the rules are not free. The family of the lengths `0` and `1`
is not closed under doubling.
 -/
example : ¬ Closed (fun _ l => l ≤ 1) := by
  intro h
  have h1 : 2 * 1 ≤ 1 := h.double (e := 0) (l := 1) le_rfl
  omega

/-- Iterated doubling.
 -/
theorem Closed.two_pow_mul {K : ℕ → ℕ → Prop} (hK : Closed K) {e l : ℕ} (h : K (e + 1) l) (j : ℕ) :
    K (e + 1) (2 ^ j * l) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h2 := hK.double ih
    have h3 : 2 ^ (j + 1) * l = 2 * (2 ^ j * l) := by ring
    rw [h3]
    exact h2

/-- Powers of two, at width exponent at least `1`.
 -/
theorem Closed.two_pow {K : ℕ → ℕ → Prop} (hK : Closed K) (e j : ℕ) : K (e + 1) (2 ^ j) := by
  have h := hK.two_pow_mul (hK.one (e + 1)) j
  rwa [mul_one] at h

/-- `Apx J p q u`: `u ≤ p / q` and the relative error is at most `2 ^ (-J)`: there is `ρ` with
`u * q + ρ = p` and `ρ * 2 ^ J ≤ p`. -/
def Apx (J p q u : ℕ) : Prop := ∃ ρ : ℕ, u * q + ρ = p ∧ ρ * 2 ^ J ≤ p

/-- `Dense K e T J`: every rational `p / q ≥ 2 ^ T` is approximated from below within `2 ^ (-J)` by a
member of `K e`. -/
def Dense (K : ℕ → ℕ → Prop) (e T J : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < q → 2 ^ T * q ≤ p → ∃ u : ℕ, K e u ∧ Apx J p q u

/-- A larger threshold is a weaker statement.
 -/
theorem Dense.mono_T {K : ℕ → ℕ → Prop} {e T T' J : ℕ} (hT : T ≤ T') (h : Dense K e T J) :
    Dense K e T' J := by
  intro p q hq hp
  exact h p q hq (le_trans (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) hT)) hp)

/-- The leading power of two of `p / q`.


-/
theorem exists_top {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ B : ℕ, 2 ^ B * q ≤ p ∧ p < 2 ^ (B + 1) * q := by
  have h0 : p / q ≠ 0 := (Nat.div_pos hqp hq).ne'
  refine ⟨Nat.log 2 (p / q), ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le hq).1 (Nat.pow_log_le_self 2 h0)
  · exact (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_pow_succ_log_self (by norm_num) (p / q))

/-- Powers of two approximate within a factor `2`.

-/
theorem dense_zero {K : ℕ → ℕ → Prop} (hK : Closed K) (e : ℕ) : Dense K (e + 1) 0 1 := by
  intro p q hq hp
  obtain ⟨B, h1, h2⟩ := exists_top hq (by simpa using hp)
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨2 ^ B, hK.two_pow e B, ρ, hρ.symm, ?_⟩
  have h3 : 2 ^ (B + 1) * q = 2 * (2 ^ B * q) := by ring
  omega

/-- Non-vacuity: `4` approximates `7 / 1` within `1 / 2` (residual `3`).
 -/
example : Apx 1 7 1 4 := by
  exact ⟨3, by norm_num, by norm_num⟩

/-- Negative control: `4` does not approximate `7 / 1` within `1 / 4`.
 -/
example : ¬ Apx 2 7 1 4 := by
  rintro ⟨ρ, h1, h2⟩
  omega


/-- Negative control: the family that contains only `0` is not dense.
 -/
theorem not_dense_zero_only : ¬ Dense (fun _ l => l = 0) 1 0 1 := by
  intro h
  obtain ⟨u, hu, ρ, h1, h2⟩ := h 1 1 (by norm_num) (by norm_num)
  have hu' : u = 0 := hu
  subst hu'
  omega

/-- Negative control: the threshold `T` matters. Even the family of all numbers
does not reach the precision `1 / 4` at every `p / q ≥ 1`.
 -/
theorem not_dense_low_threshold : ¬ Dense (fun _ _ => True) 1 0 2 := by
  intro h
  obtain ⟨u, -, ρ, h1, h2⟩ := h 3 2 (by norm_num) (by norm_num)
  omega

end Sub
end HC
