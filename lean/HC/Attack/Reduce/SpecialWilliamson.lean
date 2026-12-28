/-
A small obstruction.

Four integer matrices of odd order `n` with `∑ Xi Xiᵀ = 4n I` and the three relations
`X1 X2ᵀ + X3 X4ᵀ = 0`, `X1 X3ᵀ + X2 X4ᵀ = 0`, `X1 X4ᵀ + X2 X3ᵀ = 0` exist only if `n` is a perfect square.
Proof: `S = X1 + X2 + X3 + X4` satisfies `S Sᵀ = 4n I`; take determinants.
-/
import HC.Statements

open Matrix

namespace HC

/-- If `c ^ n` is a square in `ℤ` for an odd `n` and `c = 4 n`, then `n` is a square. -/
theorem isSquare_of_sq_eq_four_mul_pow {n : ℕ} (hn : Odd n) (d : ℤ)
    (h : d ^ 2 = (4 * n : ℤ) ^ n) : IsSquare n := by
  obtain ⟨r, hr⟩ := hn
  have hn0 : (4 * n : ℤ) ≠ 0 := by omega
  have ha : ((4 * n : ℤ) ^ r) ≠ 0 := pow_ne_zero _ hn0
  have h1 : d ^ 2 = ((4 * n : ℤ) ^ r) ^ 2 * (4 * n) := by
    rw [h, ← pow_mul, ← pow_succ]; congr 1; omega
  have hdvd : (4 * n : ℤ) ^ r ∣ d := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, h1⟩
  obtain ⟨e, rfl⟩ := hdvd
  have he : e ^ 2 = 4 * n := by
    rw [mul_pow] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) h1
  have h2 : (2 : ℤ) ∣ e :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * n, by rw [he]; ring⟩
  obtain ⟨f, rfl⟩ := h2
  refine ⟨f.natAbs, ?_⟩
  have hf : f * f = n := by nlinarith
  zify
  rw [abs_mul_abs_self, hf]

/-- For odd `n`, four integer matrices of order `n` with `∑ Xi Xiᵀ = 4n I` and the three
special relations exist only if `n` is a perfect square.

Hypotheses of the intended setting that the proof does not need, so they are not assumed:
the entries being `±1`, and the six amicability relations `Xi Xjᵀ = Xj Xiᵀ`
(the cross terms of `S Sᵀ` not covered by a relation are covered by its transpose). -/
theorem special_williamson_odd_isSquare {n : ℕ} (hn : Odd n)
    (X1 X2 X3 X4 : Matrix (Fin n) (Fin n) ℤ)
    (hsum : X1 * X1ᵀ + X2 * X2ᵀ + X3 * X3ᵀ + X4 * X4ᵀ
      = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (h12 : X1 * X2ᵀ + X3 * X4ᵀ = 0) (h13 : X1 * X3ᵀ + X2 * X4ᵀ = 0)
    (h14 : X1 * X4ᵀ + X2 * X3ᵀ = 0) : IsSquare n := by
  have t12 : X2 * X1ᵀ + X4 * X3ᵀ = 0 := by simpa using congrArg transpose h12
  have t13 : X3 * X1ᵀ + X4 * X2ᵀ = 0 := by simpa using congrArg transpose h13
  have t14 : X4 * X1ᵀ + X3 * X2ᵀ = 0 := by simpa using congrArg transpose h14
  have hS : (X1 + X2 + X3 + X4) * (X1 + X2 + X3 + X4)ᵀ
      = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    calc (X1 + X2 + X3 + X4) * (X1 + X2 + X3 + X4)ᵀ
        = (X1 * X1ᵀ + X2 * X2ᵀ + X3 * X3ᵀ + X4 * X4ᵀ)
          + (X1 * X2ᵀ + X3 * X4ᵀ) + (X1 * X3ᵀ + X2 * X4ᵀ) + (X1 * X4ᵀ + X2 * X3ᵀ)
          + (X2 * X1ᵀ + X4 * X3ᵀ) + (X3 * X1ᵀ + X4 * X2ᵀ) + (X4 * X1ᵀ + X3 * X2ᵀ) := by
          simp only [transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
      _ = _ := by rw [hsum, h12, h13, h14, t12, t13, t14]; simp
  have hdet := congrArg det hS
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin, ← sq] at hdet
  exact isSquare_of_sq_eq_four_mul_pow hn _ hdet

/-- Non-vacuity: `n = 1`, `X = (1), (1), (1), (-1)` satisfies every hypothesis of that theorem, and also the
two that were dropped (entries `±1`, pairwise amicable). -/
example : ∃ X1 X2 X3 X4 : Matrix (Fin 1) (Fin 1) ℤ,
    (PM X1 ∧ PM X2 ∧ PM X3 ∧ PM X4) ∧
    (X1 * X2ᵀ = X2 * X1ᵀ ∧ X1 * X3ᵀ = X3 * X1ᵀ ∧ X1 * X4ᵀ = X4 * X1ᵀ ∧
      X2 * X3ᵀ = X3 * X2ᵀ ∧ X2 * X4ᵀ = X4 * X2ᵀ ∧ X3 * X4ᵀ = X4 * X3ᵀ) ∧
    X1 * X1ᵀ + X2 * X2ᵀ + X3 * X3ᵀ + X4 * X4ᵀ
      = (4 * (1 : ℕ) : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) ∧
    X1 * X2ᵀ + X3 * X4ᵀ = 0 ∧ X1 * X3ᵀ + X2 * X4ᵀ = 0 ∧ X1 * X4ᵀ + X2 * X3ᵀ = 0 := by
  refine ⟨!![1], !![1], !![1], !![-1], ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    first | decide | (intro i j; fin_cases i; fin_cases j; simp)

end HC

/-- info: 'HC.special_williamson_odd_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.special_williamson_odd_isSquare
