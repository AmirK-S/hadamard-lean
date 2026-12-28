/-
The levels `e_i = 2^(i+1) - 1`, `T_i = 2 i b^(i+1)`, `J_i = b^i`, and `Dense` at every level.
Natural numbers only.



The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Step.
-/
import HC.Sub.Step

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

/-- Width exponent of level `i`: `2 ^ (i + 1) - 1`, written without subtraction. -/
def lvE : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * lvE i + 1

/-- Threshold exponent of level `i` for the base `b`. -/
def lvT (b i : ℕ) : ℕ := 2 * i * b ^ (i + 1)

/-- Precision exponent of level `i` for the base `b`. -/
def lvJ (b i : ℕ) : ℕ := b ^ i

/-- Closed form of the width exponent: `lvE i + 1 = 2 ^ (i + 1)`.
 -/
theorem lvE_add_one (i : ℕ) : lvE i + 1 = 2 ^ (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : lvE (i + 1) = 2 * lvE i + 1 := rfl
    rw [h, pow_succ, ← ih]
    ring

/-- The width exponent of a level is positive (needed because doubling fails at width exponent `0`).
 -/
theorem lvE_pos (i : ℕ) : 0 < lvE i := by
  cases i with
  | zero => exact Nat.one_pos
  | succ i => exact Nat.succ_pos _

/-- The width exponents grow from one level to the next.
 -/
theorem lvE_le_succ (i : ℕ) : lvE i ≤ lvE (i + 1) := by
  have h : lvE (i + 1) = 2 * lvE i + 1 := rfl
  omega

/-- Values: `e_2 = 7`, and for the base `4`, `T_1 = 32`, `J_1 = 4`.
 -/
example : lvE 2 = 7 ∧ lvT 4 1 = 32 ∧ lvJ 4 1 = 4 := by
  decide

/-- The threshold produced by one step fits under the closed form of the next level.



-/
theorem lv_budget {b : ℕ} (hb : 4 ≤ b) (i : ℕ) :
    b * (2 * lvE i + 1 + (lvT b i + b * lvJ b i)) ≤ lvT b (i + 1) := by
  have hE : 2 * lvE i + 1 ≤ b ^ (i + 1) := by
    have h1 : lvE i + 1 = 2 ^ (i + 1) := lvE_add_one i
    have h2 : 2 * 2 ^ (i + 1) ≤ 4 ^ (i + 1) := by
      have h3 : (4 : ℕ) ^ (i + 1) = 2 ^ (i + 1) * 2 ^ (i + 1) := by
        rw [← mul_pow]
        norm_num
      have h4 : 2 ≤ 2 ^ (i + 1) := by
        rw [← h1]
        have := lvE_pos i
        omega
      rw [h3]
      exact Nat.mul_le_mul_right _ h4
    have h5 : 4 ^ (i + 1) ≤ b ^ (i + 1) := Nat.pow_le_pow_left hb (i + 1)
    omega
  have hJ : b * lvJ b i = b ^ (i + 1) := by
    unfold lvJ
    ring
  rw [hJ]
  calc b * (2 * lvE i + 1 + (lvT b i + b ^ (i + 1)))
      ≤ b * (b ^ (i + 1) + (lvT b i + b ^ (i + 1))) :=
        Nat.mul_le_mul_left b (Nat.add_le_add_right hE _)
    _ = lvT b (i + 1) := by
        unfold lvT
        ring

/-- Negative control: the budget fails for the base `b = 1` (`4 ≤ 2` is false), so
a lower bound on `b` is needed.
 -/
example : ¬ (1 * (2 * lvE 0 + 1 + (lvT 1 0 + 1 * lvJ 1 0)) ≤ lvT 1 (0 + 1)) := by
  decide

/-- (LV) `Dense` holds at every level, for every base `b ≥ 4`.


-/
theorem dense_level {K : ℕ → ℕ → Prop} (hK : Closed K) {b : ℕ} (hb : 4 ≤ b) (i : ℕ) :
    Dense K (lvE i) (lvT b i) (lvJ b i) := by
  induction i with
  | zero => simpa [lvE, lvT, lvJ] using dense_zero hK 0
  | succ i ih =>
    have h := (dense_step hK (lvE_pos i) ih b).mono_T (lv_budget hb i)
    have hJ : lvJ b (i + 1) = b * lvJ b i := by
      unfold lvJ
      ring
    rw [hJ]
    exact h

end Sub
end HC
