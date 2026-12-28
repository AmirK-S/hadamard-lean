/-
The binary-digit bound, and its minimum with the headline of Main.lean. The bound of `hasSkewOrder_of_binary`
is the skew part of H. Verma, arXiv:2612.27940, Theorem 1.1.

-/
import HC.Attack.Skew.Main

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Skew

/-- The binary digit sum: last digit plus the digit sum of the half. -/
theorem digits_two_sum (a : ℕ) :
    (Nat.digits 2 a).sum = a % 2 + (Nat.digits 2 (a / 2)).sum := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

/-- `2 ^ (j + 1) * b` is a sum of packets of width `2`, one for each binary digit `1` of `b`. -/
theorem exists_list_binary (b : ℕ) : ∀ j : ℕ, ∃ L : List (ℕ × ℕ),
    (∀ p ∈ L, Sub.KLen p.1 p.2) ∧ (L.map fun p => 2 ^ p.1 * p.2).sum = 2 ^ (j + 1) * b ∧
      (L.map fun p => 2 ^ p.1).sum = 2 * (Nat.digits 2 b).sum := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro j
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨L, hL, hs, hc⟩ := ih (b / 2) (by omega) (j + 1)
    have hd := digits_two_sum b
    have hb2 := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · refine ⟨L, hL, ?_, by omega⟩
      rw [hs, pow_succ 2 (j + 1), mul_assoc]
      congr 1
      omega
    · refine ⟨(1, 2 ^ j) :: L, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Sub.klen_two_pow 0 j
        · exact hL p hp
      · rw [List.map_cons, List.sum_cons, hs]
        rw [h] at hb2
        calc 2 ^ 1 * 2 ^ j + 2 ^ (j + 1 + 1) * (b / 2) = 2 ^ (j + 1) * (2 * (b / 2) + 1) := by ring
          _ = 2 ^ (j + 1) * b := by rw [hb2]
      · rw [List.map_cons, List.sum_cons, hc, pow_one]
        omega

end Skew

/-- **Cor V (binary digits).** There is a skew Hadamard matrix of order `2 ^ t * (2 a + 1)` for every
`t ≥ 8 wt(a) - 4 (a mod 2)`, where `wt` is the binary digit sum. The subtraction never truncates: an odd `a`
has `wt(a) ≥ 1`. -/
theorem hasSkewOrder_of_binary (a t : ℕ) (ht : 8 * (Nat.digits 2 a).sum - 4 * (a % 2) ≤ t) :
    HasSkewOrder (2 ^ t * (2 * a + 1)) := by
  obtain ⟨L, hL, hs, hc⟩ := Skew.exists_list_binary (a / 2) 0
  have hd := Skew.digits_two_sum a
  rw [zero_add, pow_one] at hs
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · exact Skew.hasSkewOrder_of_list L hL (by omega) (by omega)
  · refine Skew.hasSkewOrder_of_list ((0, 1) :: L) ?_ ?_ ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Sub.klen_zero_one
      · exact hL p hp
    · rw [List.map_cons, List.sum_cons, hs]
      norm_num
      omega
    · rw [List.map_cons, List.sum_cons, hc]
      norm_num
      omega

/-- **Both bounds together.** For odd `q = 2 a + 1` (so `a = q / 2`), the smaller of the binary-digit bound
and the bound of `hasSkewOrder_of_sqrt_log` suffices. -/
theorem hasSkewOrder_of_min (q t : ℕ) (hq : Odd q)
    (ht : min (8 * (Nat.digits 2 (q / 2)).sum - 4 * ((q / 2) % 2))
      (160 * Nat.sqrt (Nat.log 2 q / 2) + 1052) ≤ t) : HasSkewOrder (2 ^ t * q) := by
  rcases min_le_iff.1 ht with h | h
  · have h1 := hasSkewOrder_of_binary (q / 2) t h
    rwa [Nat.two_mul_div_two_add_one_of_odd hq] at h1
  · exact hasSkewOrder_of_sqrt_log q t hq h

/-- `a = 1`: digit sum `1`, odd, so `t = 4`. -/
example : HasSkewOrder (2 ^ 4 * 3) := hasSkewOrder_of_binary 1 4 (by norm_num)

/-- `a = 2`: digit sum `1`, even, so `t = 8`. -/
example : HasSkewOrder (2 ^ 8 * 5) := hasSkewOrder_of_binary 2 8 (by norm_num)

/-- `a = 4`: digit sum `1`, even, so `t = 8`; through the minimum. -/
example : HasSkewOrder (2 ^ 8 * 9) :=
  hasSkewOrder_of_min 9 8 (by decide) (min_le_iff.2 (Or.inl (by norm_num)))

end HC

/-- info: 'HC.hasSkewOrder_of_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_binary

/-- info: 'HC.hasSkewOrder_of_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_min
