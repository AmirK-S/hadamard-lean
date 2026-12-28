/-
The sub-power bound and slope zero.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Final, HC.Sub.Greedy, HC.Sub.Tree, HC.Exponent.
-/
import HC.Sub.Final
import HC.Sub.Greedy
import HC.Sub.Tree
import HC.Exponent

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC

/-- The explicit bound `2 ^ (4 * ⌊√⌊log₂ ⌊log₂ m⌋⌋⌋ + 8)`. -/
def klineBound (m : ℕ) : ℕ := 2 ^ (4 * Nat.sqrt (Nat.log 2 (Nat.log 2 m)) + 8)

namespace Sub

/-- `j (j + 1) ≤ 2 ^ (j + 1)` for every natural `j`.


-/
theorem mul_succ_le_two_pow (j : ℕ) : j * (j + 1) ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have h3 : 2 ^ (j + 1 + 1) = 2 * (2 * 2 ^ j) := by ring
    have h4 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
    rw [h3, h4]
    rw [h2] at ih
    omega

/-- `m` is below the threshold of level `s + 1` for the base `2 ^ (s + 2)`.



-/
theorem param_T_aux {m L lam s : ℕ} (hm : m < 2 ^ (L + 1)) (hL : L < 2 ^ (lam + 1))
    (hs : lam < (s + 1) ^ 2) : m < 2 ^ lvT (2 ^ (s + 1 + 1)) (s + 1) := by
  have h1 : lam + 1 ≤ (s + 1 + 1) * (s + 1 + 1) := by nlinarith
  have h2 : L + 1 ≤ 2 ^ ((s + 1 + 1) * (s + 1 + 1)) :=
    le_trans hL (Nat.pow_le_pow_right Nat.two_pos h1)
  have h3 : L + 1 ≤ lvT (2 ^ (s + 1 + 1)) (s + 1) := by
    unfold lvT
    rw [← pow_mul]
    exact le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.two_pos h3)

/-- The same with `L = ⌊log₂ m⌋`, `lam = ⌊log₂ L⌋`, `s = ⌊√lam⌋`.


-/
theorem param_T (m : ℕ) :
    m < 2 ^ lvT (2 ^ (Nat.sqrt (Nat.log 2 (Nat.log 2 m)) + 1 + 1))
      (Nat.sqrt (Nat.log 2 (Nat.log 2 m)) + 1) := by
  exact param_T_aux (Nat.lt_pow_succ_log_self one_lt_two m) (Nat.lt_pow_succ_log_self one_lt_two _)
    (Nat.lt_succ_sqrt' _)

/-- The number of summands is at most `2 ^ (3 k + 3)`.

-/
theorem param_n (k : ℕ) : (2 ^ (k + 1)) ^ 2 * k * (k + 1) ≤ 2 ^ (3 * k + 3) := by
  have h1 : (2 ^ (k + 1)) ^ 2 * k * (k + 1) = 2 ^ (2 * k + 2) * (k * (k + 1)) := by ring
  have h2 : 2 ^ (3 * k + 3) = 2 ^ (2 * k + 2) * 2 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2]
  exact Nat.mul_le_mul_left _ (mul_succ_le_two_pow k)

/-- The final width exponent.
 -/
theorem param_E (k : ℕ) : treeE (3 * k + 3) (lvE k) + 1 = 2 ^ (4 * k + 4) := by
  rw [treeE_add_one, lvE_add_one, ← pow_add]
  congr 1
  omega

/-- (2.12, steps 1 to 3) Every `m` is in a closed family at width exponent `klineBound m - 1`.



-/
theorem closed_main {K : ℕ → ℕ → Prop} (hK : Closed K) (m : ℕ) :
    ∃ E : ℕ, E + 1 = klineBound m ∧ K E m := by
  have hT := param_T m
  unfold klineBound
  generalize Nat.sqrt (Nat.log 2 (Nat.log 2 m)) = s at hT ⊢
  have hb : 4 ≤ 2 ^ (s + 1 + 1) := by
    have h1 : 0 < 2 ^ s := Nat.two_pow_pos s
    have h2 : 2 ^ (s + 1 + 1) = 4 * 2 ^ s := by ring
    omega
  refine ⟨treeE (3 * (s + 1) + 3) (lvE (s + 1)), ?_, ?_⟩
  · rw [param_E]
    congr 1
  · exact sumOf_tree hK ((greedy hK hb (s + 1) m hT).mono_r (param_n (s + 1)))

/-- (2.13) The arithmetic of slope zero, without `Nat.sqrt` and `Nat.log`.




-/
theorem slope_arith_aux {b s lam L : ℕ} (hb : 0 < b) (hs : s ^ 2 ≤ lam) (hL : lam ≠ 0 → 2 ^ lam ≤ L) :
    2 ^ (4 * s + 8) ≤ L / b + 2 ^ (4 * b + 28) := by
  by_cases h : s ≤ b + 5
  · exact le_trans (Nat.pow_le_pow_right Nat.two_pos (by omega)) (Nat.le_add_left _ _)
  · have h1 : b + 6 ≤ s := by omega
    have h2 : 4 * s + 8 + b ≤ s ^ 2 := by nlinarith
    have h3 : 2 ^ lam ≤ L := hL (by omega)
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [Nat.le_div_iff_mul_le hb]
    calc 2 ^ (4 * s + 8) * b ≤ 2 ^ (4 * s + 8) * 2 ^ b :=
          Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (4 * s + 8 + b) := (pow_add 2 (4 * s + 8) b).symm
      _ ≤ 2 ^ lam := Nat.pow_le_pow_right Nat.two_pos (h2.trans hs)
      _ ≤ L := h3

/-- (2.13) The bound is below every slope `1 / b`, up to the constant `2 ^ (4 b + 28)`.


-/
theorem slope_arith (b m : ℕ) (hb : 0 < b) : klineBound m ≤ Nat.log 2 m / b + 2 ^ (4 * b + 28) := by
  unfold klineBound
  refine slope_arith_aux hb (Nat.sqrt_le' _) fun h => Nat.pow_log_le_self 2 fun h0 => h ?_
  rw [h0, Nat.log_zero_right]

end Sub


/-- (Theorem A) For every `m ≥ 1` and every `t ≥ klineBound m` there is a Hadamard matrix of
order `2 ^ t * m`. No oddness needed.



-/
theorem hasOrder_of_klineBound (m t : ℕ) (hm : 0 < m) (ht : klineBound m ≤ t) : HasOrder (2 ^ t * m) := by
  obtain ⟨E, hE, hKE⟩ := Sub.closed_main Sub.klen_closed m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show E ≤ t by omega)
  have h := (Sub.hasOrder_of_klen hKE hm).two_pow_mul d
  have h1 : 2 ^ (E + d) * m = 2 ^ d * (2 ^ E * m) := by ring
  rw [h1]
  exact h

/-- The same in the form of the other exponent statements.

-/
theorem subpower_bound : ∀ m t : ℕ, Odd m → klineBound m ≤ t → HasOrder (2 ^ t * m) := by
  exact fun m t hm ht => hasOrder_of_klineBound m t hm.pos ht

/-- The bound has the shape `2 ^ (C * √(log log m))` with `C = 12`, for `m ≥ 4`.


-/
theorem klineBound_le (m : ℕ) (hm : 4 ≤ m) :
    klineBound m ≤ 2 ^ (12 * Nat.sqrt (Nat.log 2 (Nat.log 2 m))) := by
  have h1 : 2 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two (by omega)
  have h2 : 1 ≤ Nat.log 2 (Nat.log 2 m) := Nat.le_log_of_pow_le one_lt_two (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.log 2 (Nat.log 2 m)) := Nat.le_sqrt'.2 (by omega)
  unfold klineBound
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- The same for every `m`, with `+ 1` inside.
 -/
theorem klineBound_le' (m : ℕ) :
    klineBound m ≤ 2 ^ (8 * (Nat.sqrt (Nat.log 2 (Nat.log 2 m)) + 1)) := by
  unfold klineBound
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- (Theorem B) Slope zero: every slope `1 / b` works, with a constant that depends on `b`.
Proved from the sub-power bound above.

-/
theorem slope_zero : ∀ b : ℕ, 0 < b → ∃ c : ℕ, AsymptoticBound 1 b c := by
  intro b hb
  refine ⟨2 ^ (4 * b + 28), fun m t hm ht => hasOrder_of_klineBound m t hm.pos ?_⟩
  rw [one_mul] at ht
  exact (Sub.slope_arith b m hb).trans ht

/-- Type trap made explicit: `Nat.log 2 1 = 0`, so the bound at `m = 1` is `2 ^ 8`.
 -/
example : klineBound 1 = 256 := by
  simp [klineBound]

/-- Value of the bound at the first `m` where the square root is applied to `2`:
`⌊log₂ 16⌋ = 4`, `⌊log₂ 4⌋ = 2`, `⌊√2⌋ = 1`, so the bound is `2 ^ 12`.
 -/
example : klineBound 16 = 4096 := by
  norm_num [klineBound]

/-- Negative control: `klineBound_le` is false at `m = 3` (`256 ≤ 1`), so `4 ≤ m`
is needed.
 -/
example : ¬ (klineBound 3 ≤ 2 ^ (12 * Nat.sqrt (Nat.log 2 (Nat.log 2 3)))) := by
  norm_num [klineBound]

/-- The arithmetic half applied to the real family, at `m = 7`.
 -/
example : ∃ E : ℕ, E + 1 = klineBound 7 ∧ Sub.KLen E 7 := by
  exact Sub.closed_main Sub.klen_closed 7


/-- The headline at `m = 1`, `t = 256`.

-/
example : HasOrder (2 ^ 256 * 1) := by
  exact hasOrder_of_klineBound 1 256 Nat.one_pos (by simp [klineBound])

/-- Slope zero at `b = 7`.
 -/
example : ∃ c : ℕ, AsymptoticBound 1 7 c := by
  exact slope_zero 7 (by norm_num)

/-- The statement of slope zero, unfolded (regression on the reused definition).
 -/
example (b c : ℕ) : AsymptoticBound 1 b c ↔
    ∀ m t : ℕ, Odd m → 1 * (Nat.log 2 m / b) + c ≤ t → HasOrder (2 ^ t * m) := by
  exact Iff.rfl

end HC
