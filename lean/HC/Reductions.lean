/-
Reductions of the Hadamard conjecture. These links of the proof tree are proved here.

* `HasOrder.mul`: orders multiply (Kronecker product, from Mathlib's `IsHadamard.kronecker`).
* `hasOrder_two`, `HasOrder.two_pow_mul`: doubling.
* `conjecture_iff_odd`: the conjecture is equivalent to "order 4q exists for every odd q".
* `conjecture_iff_boundedExponent`: the conjecture is `BoundedExponent 2`.
-/
import HC.Statements

open Matrix

namespace HC

/-- The 2 × 2 Hadamard matrix `[[1, 1], [1, -1]]`. -/
def H2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

theorem H2_isHadamard : H2.IsHadamard := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases j <;> simp [H2]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

theorem hasOrder_two : HasOrder 2 := ⟨H2, H2_isHadamard⟩

theorem hasOrder_one : HasOrder 1 := by
  refine ⟨!![1], ⟨fun i j => ?_, ?_, ?_⟩⟩
  · simp
  all_goals
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]

/-- Orders multiply: Kronecker product, reindexed by `Fin a × Fin b ≃ Fin (a * b)`. -/
theorem HasOrder.mul {a b : ℕ} (ha : HasOrder a) (hb : HasOrder b) : HasOrder (a * b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  exact ⟨_, (hA.kronecker hB).reindex finProdFinEquiv finProdFinEquiv⟩

theorem HasOrder.two_pow_mul {n : ℕ} (h : HasOrder n) (t : ℕ) : HasOrder (2 ^ t * n) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have := hasOrder_two.mul ih
    rwa [← mul_assoc, ← pow_succ'] at this

/-- The conjecture only needs the orders `4q` with `q` odd. -/
theorem conjecture_iff_odd : Conjecture ↔ ∀ q : ℕ, Odd q → HasOrder (4 * q) := by
  constructor
  · intro h q hq
    exact h q hq.pos
  · intro h k hk
    obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    have := (h q hq).two_pow_mul a
    rwa [mul_left_comm] at this

/-- The conjecture is exactly bounded exponent with constant 2. -/
theorem conjecture_iff_boundedExponent : Conjecture ↔ BoundedExponent 2 := by
  constructor
  · intro h q t hq ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hpos : 0 < 2 ^ s * q := Nat.mul_pos (Nat.two_pow_pos s) hq.pos
    have := h _ hpos
    rwa [show 4 * (2 ^ s * q) = 2 ^ (2 + s) * q by rw [pow_add]; ring] at this
  · intro h k hk
    obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    have := h q (a + 2) hq (by omega)
    rwa [show 2 ^ (a + 2) * q = 4 * (2 ^ a * q) by rw [pow_add]; ring] at this

/-- Weakening: a larger exponent constant is a weaker statement. -/
theorem BoundedExponent.mono {c d : ℕ} (hcd : c ≤ d) (h : BoundedExponent c) : BoundedExponent d :=
  fun q t hq ht => h q t hq (le_trans hcd ht)

end HC
