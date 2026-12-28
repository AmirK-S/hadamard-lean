/-
A bounded table only needs the orders 4q, q odd (and the skew analogue).




Background: for odd q > 1, the order 4q is never a
nontrivial Kronecker product (4 = 2 ⊗ 2 is the only exception, q = 1). So products do not shrink the list
of sporadic orders, and the table proof uses doubling only. This background remark is not formalised:
the proof does not need it.
-/
import HC.Reductions
import HC.T3.Doubling

namespace HC
namespace T3

/-- A skew Hadamard matrix is a Hadamard matrix. Declared at `HC.HasSkewOrder.toHasOrder`
for dot notation. -/
theorem _root_.HC.HasSkewOrder.toHasOrder {n : ℕ} (h : HasSkewOrder n) : HasOrder n := by
  obtain ⟨H, hH, _⟩ := h
  exact ⟨H, hH⟩

/-- Bounded reduction to odd q: if every order `4q` with `q` odd and `4q ≤ N` exists, then
every order `4k` with `k ≥ 1` and `4k ≤ N` exists.

-/
theorem table_of_odd (N : ℕ) (h : ∀ q : ℕ, Odd q → 4 * q ≤ N → HasOrder (4 * q)) :
    ∀ k : ℕ, 0 < k → 4 * k ≤ N → HasOrder (4 * k) := by
  intro k hk hN
  obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hle : 4 * q ≤ 4 * (2 ^ a * q) := by
    have := Nat.one_le_two_pow (n := a)
    nlinarith
  have := (h q hq (le_trans hle hN)).two_pow_mul a
  rwa [mul_left_comm] at this

/-- Skew version, through skew doubling. -/
theorem skew_table_of_odd (N : ℕ) (h : ∀ q : ℕ, Odd q → 4 * q ≤ N → HasSkewOrder (4 * q)) :
    ∀ k : ℕ, 0 < k → 4 * k ≤ N → HasSkewOrder (4 * k) := by
  intro k hk hN
  obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hle : 4 * q ≤ 4 * (2 ^ a * q) := by
    have := Nat.one_le_two_pow (n := a)
    nlinarith
  have := (h q hq (le_trans hle hN)).two_pow_mul a
  rwa [mul_left_comm] at this

/-
Type traps:
* k = 0 is excluded by `0 < k`: `HasOrder 0` holds vacuously (Fin 0 matrices), so dropping it would be
  harmless but would hide a bug in the other direction; kept for the same shape as `HC.Conjecture`.
* `4 * k` is a `ℕ` product, no coercion; `N` is a plain `ℕ` parameter, instantiated by a numeral.
* No `Nat` subtraction in these statements.
-/

end T3
end HC
