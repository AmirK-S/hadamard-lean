/-







Headline: `HC.ThreeSq.sum_three_squares` (Gauss-Legendre, hard direction). Its statement uses no definition of ours and is
the body of `HC.Obst2.ThreeSquares` (lean/HC/Obst2/ExactTest.lean) word for word; the link is in Glue.lean.
This file imports nothing from HC.Obst2.

The namespace is `HC.ThreeSq`, not `Tern`: write `Tern.PD`, `A.Rep`, `Tern.eval`. A bare `Rep` is Mathlib's.
Depends on: HC.ThreeSq.Reduce, HC.ThreeSq.Arith.

-/
import Mathlib
import HC.ThreeSq.Reduce
import HC.ThreeSq.Arith

namespace HC.ThreeSq

/-! ### Theorem B -/

/-- Theorem B: integers with `d ≥ 1`, `d n - 1 ≥ 1` and `x² + d = y (d n - 1)` make `n` a sum of three squares
of integers.


-/
theorem exists_int_of_aux {n d x y : ℤ} (hd : 0 < d) (hm : 0 < d * n - 1)
    (h : x ^ 2 + d = y * (d * n - 1)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = n := by
  have hy : 0 < y := by
    have h1 : 0 < y * (d * n - 1) := by
      have := sq_nonneg x
      linarith
    exact pos_of_mul_pos_left h1 hm.le
  have hPD : (⟨y, x, 1, d * n - 1, 0, n⟩ : Tern).PD := by
    refine ⟨hy, ?_, ?_⟩
    · show 0 < y * (d * n - 1) - x ^ 2
      linarith
    · simp only [Tern.det]
      linear_combination (-n) * h
  obtain ⟨u, v, w, e⟩ := hPD.rep 0 0 1
  exact ⟨u, v, w, by rw [e]; simp [Tern.eval]⟩

/-! ### Assembly -/

/-- From integers to natural numbers: a natural number that is a sum of three squares of integers is a sum of
three squares of natural numbers.

-/
theorem nat_of_int {n : ℕ} (h : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = (n : ℤ)) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨u, v, w, h⟩ := h
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
  zify
  simpa only [sq_abs] using h

/-- Every `n ≡ 1 (mod 4)`, `n ≡ 2 (mod 4)` or `n ≡ 3 (mod 8)` is a sum of three squares.
 -/
theorem sum_three_squares_of_class {n : ℕ} (hn : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨d, x, y, hd, hm, h⟩ := exists_aux hn
  exact nat_of_int (exists_int_of_aux hd hm h)

/-- If `4 ∣ n` and `n` is not of the form `4^a (8b + 7)`, then `n / 4` is not of that form.

-/
theorem not_exc_div_four {n : ℕ} (h4 : 4 ∣ n) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ¬ ∃ a b : ℕ, n / 4 = 4 ^ a * (8 * b + 7) := by
  obtain ⟨c, rfl⟩ := h4
  rw [Nat.mul_div_cancel_left c (by norm_num)]
  rintro ⟨a, b, hc⟩
  exact h ⟨a + 1, b, by rw [hc]; ring⟩

/-- The three-square theorem of Gauss and Legendre, hard direction: every natural number that is not
of the form `4^a (8b + 7)` is a sum of three squares of natural numbers.


-/
theorem sum_three_squares :
    ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨0, 0, 0, by rw [h0]; norm_num⟩
    · by_cases h4 : 4 ∣ n
      · obtain ⟨x, y, z, h⟩ :=
          ih (n / 4) (Nat.div_lt_self hpos (by norm_num)) (not_exc_div_four h4 hn)
        refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
        have h1 : (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
        rw [h1, h]
        exact Nat.mul_div_cancel' h4
      · have h7 : n % 8 ≠ 7 := by
          intro h7
          refine hn ⟨0, n / 8, ?_⟩
          rw [pow_zero, one_mul]
          omega
        exact sum_three_squares_of_class (by omega)

/-! ### The converse and the iff -/

/-- Theorem E, the easy direction: `4^a (8b + 7)` is not a sum of three squares.

-/
theorem not_sum_three_squares (a b : ℕ) :
    ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    rintro ⟨x, y, z, h⟩
    have h8 : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by rw [h]; omega
    have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
      have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases x % 8 <;> simp
    have hy : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
      have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases y % 8 <;> simp
    have hz : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
      have : z % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases z % 8 <;> simp
    omega
  | succ a ih =>
    rintro ⟨x, y, z, h⟩
    have h4 : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (4 ^ a * (8 * b + 7)) := by rw [h]; ring
    have key : ∀ t : ℕ, (∃ s, t = 2 * s ∧ t ^ 2 = 4 * s ^ 2) ∨ t ^ 2 % 4 = 1 := by
      intro t
      rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
      · exact Or.inl ⟨s, rfl, by ring⟩
      · right
        have : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        omega
    rcases key x with ⟨x', -, hx⟩ | hx <;> rcases key y with ⟨y', -, hy⟩ | hy <;>
      rcases key z with ⟨z', -, hz⟩ | hz
    · exact ih ⟨x', y', z', by omega⟩
    all_goals omega

/-- The three-square theorem: a natural number is a sum of three squares if and only if it is not of
the form `4^a (8b + 7)`.
 -/
theorem sum_three_squares_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, h⟩ ⟨a, b, rfl⟩
    exact not_sum_three_squares a b ⟨x, y, z, h⟩
  · exact sum_three_squares n

/-! ### Checks

"Through": the example goes through the theorem above.
"Own": it does not. -/

-- Headline, non-vacuity at 11 (through): the hypothesis is provable.
example : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 11 := sum_three_squares 11 (by
  rintro ⟨a, b, h⟩
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at h
    omega
  | succ a =>
    have h4 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
    rw [h4] at h
    omega)

-- Headline at `n = 0` (through): 0 is not exceptional.
example : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 0 := sum_three_squares 0 (by
  rintro ⟨a, b, h⟩
  have h0 : 0 < 4 ^ a * (8 * b + 7) := by positivity
  exact h0.ne h)

-- The numbers 7 and 28 are of the excluded form (own), and are not sums of three squares (through), so the hypothesis of
-- the headline cannot be dropped (7), and the factor `4 ^ a` matters (28 is 4 modulo 8).
example : (∃ a b : ℕ, 7 = 4 ^ a * (8 * b + 7)) ∧ ∃ a b : ℕ, 28 = 4 ^ a * (8 * b + 7) :=
  ⟨⟨0, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩⟩


example : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 7 := fun ⟨x, y, z, h⟩ =>
  not_sum_three_squares 0 0 ⟨x, y, z, h.trans (by norm_num)⟩

example : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 28 := fun ⟨x, y, z, h⟩ =>
  not_sum_three_squares 1 0 ⟨x, y, z, h.trans (by norm_num)⟩

-- The control at 7 once more, by a finite search (own).
example : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 7 := by
  rintro ⟨x, y, z, h⟩
  have key : ∀ t : ℕ, t ^ 2 ≤ 7 → t < 3 := by
    intro t ht
    by_contra hc
    have h1 := Nat.pow_le_pow_left (show 3 ≤ t by omega) 2
    omega
  have hx : x < 3 := key x (by omega)
  have hy : y < 3 := key y (by omega)
  have hz : z < 3 := key z (by omega)
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

-- Theorem B at `n = 3` (through), with explicit witnesses.
example : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 3 :=
  exists_int_of_aux (n := 3) (d := 9) (x := 15) (y := 9) (by norm_num) (by norm_num) (by norm_num)

-- negative control (own): `0 < d * n - 1` cannot be dropped (`n = -1`, `d = 1`, `x = 1`, `y = -1`).
example : (1 : ℤ) ^ 2 + 1 = -1 * (1 * (-1) - 1) ∧ ¬ ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = -1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨u, v, w, h⟩
  linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]

-- Theorem C, negative control (through): no `d, x, y` exist for `n = 7`, so its class hypothesis matters.
example : ¬ ∃ d x y : ℤ, 0 < d ∧ 0 < d * ((7 : ℕ) : ℤ) - 1 ∧ x ^ 2 + d = y * (d * ((7 : ℕ) : ℤ) - 1) := by
  rintro ⟨d, x, y, hd, hm, h⟩
  obtain ⟨a, b, c, e⟩ := nat_of_int (n := 7) (exists_int_of_aux hd hm h)
  exact not_sum_three_squares 0 0 ⟨a, b, c, e.trans (by norm_num)⟩

-- negative control (own): `4 ∣ n` cannot be dropped. 29 is not exceptional, but `29 / 4 = 7` is.
example : (¬ ∃ a b : ℕ, 29 = 4 ^ a * (8 * b + 7)) ∧ ∃ a b : ℕ, 29 / 4 = 4 ^ a * (8 * b + 7) := by
  refine ⟨?_, 0, 0, by norm_num⟩
  rintro ⟨a, b, h⟩
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at h
    omega
  | succ a =>
    have h4 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
    rw [h4] at h
    omega

-- Theorem A (`Tern.PD.rep`), negative control (through): `det = 1` cannot be dropped. The form (1, 0, 0, 1, 0, 2) has
-- a11 > 0, m22 > 0, det = 2, and takes the value 7 at (1, 2, 1).
example : 0 < (⟨1, 0, 0, 1, 0, 2⟩ : Tern).a11 ∧ 0 < (⟨1, 0, 0, 1, 0, 2⟩ : Tern).m22 ∧
    (⟨1, 0, 0, 1, 0, 2⟩ : Tern).det = 2 := by
  norm_num [Tern.m22, Tern.det]

example : ¬ (⟨1, 0, 0, 1, 0, 2⟩ : Tern).Rep := by
  intro h
  obtain ⟨u, v, w, e⟩ := h 1 2 1
  obtain ⟨x, y, z, hx⟩ := nat_of_int (n := 7) ⟨u, v, w, by rw [e]; norm_num [Tern.eval]⟩
  exact not_sum_three_squares 0 0 ⟨x, y, z, hx.trans (by norm_num)⟩

end HC.ThreeSq
