/-
Digit table of base 32 and headline: `HC.asymptoticBound_six_five_seven : AsymptoticBound 6 5 7`, against the
definition in `HC/Exponent.lean`:




    `AsymptoticBound a b c := ∀ m t, Odd m → a * (Nat.log 2 m / b) + c ≤ t → HasOrder (2 ^ t * m)`.
The s-form `AsymptoticBoundS 6 5 7` is not claimed and does not follow.

The data checks use the kernel evaluator (`decide +kernel`), not the native one.


Depends on: HC.Asym5.Lengths (D), HC.Asym5.Cover (C; it imports HC.Asym.Main, with `HC.hasOrder_of_golay_list`).
-/
import HC.Asym5.Lengths
import HC.Asym5.Cover

namespace HC

namespace Asym5

/-! ### Three lengths per digit of base 32 -/

/-- Row `d` (for `d = 1 .. 31`) is a list of at most 3 elements of `base5` with sum `d`; row 0 is empty. -/
def tab5 : List (List ℕ) :=
  [[], [1], [2], [2, 1], [4], [4, 1], [4, 2], [4, 2, 1], [8], [8, 1], [10], [10, 1], [10, 2], [10, 2, 1], [10, 4],
   [10, 4, 1], [16], [16, 1], [16, 2], [16, 2, 1], [20], [20, 1], [20, 2], [20, 2, 1], [20, 4], [20, 4, 1], [16, 10],
   [16, 10, 1], [20, 8], [20, 8, 1], [20, 10], [20, 10, 1]]

/-- The 31 rows `1 .. 31` of `tab5` pass the row check with 3 terms. -/
theorem tab5_ok : ∀ d < 32, 0 < d → RowOK base5 3 d (tab5.getD d []) := by
  decide +kernel

/-- Lemma 5: every digit `0 < d < 32` is a sum of at most 3 lengths of the ladder.
 -/
theorem digits5 (d : ℕ) (h0 : 0 < d) (h : d < 2 ^ 5) : Asym.SumOf Len 3 d :=
  sumOf_of_table len_base5 tab5 tab5_ok d h0 (by norm_num at h; exact h)

end Asym5

/-! ### Theorem A -/

/-- Theorem A without oddness: for every `m > 0` and every `t ≥ 6 ⌊⌊log₂ m⌋ / 5⌋ + 7` there is a Hadamard
matrix of order `2^t m`.

-/
theorem hasOrder_of_log5 (m t : ℕ) (hm : 0 < m) (ht : 6 * (Nat.log 2 m / 5) + 7 ≤ t) : HasOrder (2 ^ t * m) :=
  hasOrder_of_digits (R := Asym5.Len) (c0 := 1) (b := 5) (r := 3)
    (fun ws hne h => hasOrder_of_golay_list ws hne h) (fun _ hx => Asym5.Len.double hx) (by norm_num)
    Asym5.digits5 hm (by omega)

/-- Headline: for every odd `m` and every `t ≥ 6 ⌊⌊log₂ m⌋ / 5⌋ + 7` there is a Hadamard matrix
of order `2^t m`.
 -/
theorem asymptoticBound_six_five_seven : AsymptoticBound 6 5 7 :=
  fun m t hm ht => hasOrder_of_log5 m t hm.pos ht

/-! ### Non-vacuity, regression and negative controls -/

/-- What the headline says, with the project definitions unfolded (`Matrix.IsHadamard` is Mathlib's). -/
example : AsymptoticBound 6 5 7 ↔ ∀ m t : ℕ, Odd m → 6 * (Nat.log 2 m / 5) + 7 ≤ t →
    ∃ H : Matrix (Fin (2 ^ t * m)) (Fin (2 ^ t * m)) ℤ, H.IsHadamard := Iff.rfl



/-- The bound at both sides of the jumps: `m = 1, 31` give 7, `m = 32, 1023` give 13, `m = 1024, 1025` give 19. -/
example : 6 * (Nat.log 2 1 / 5) + 7 = 7 ∧ 6 * (Nat.log 2 31 / 5) + 7 = 7 ∧ 6 * (Nat.log 2 32 / 5) + 7 = 13 ∧
    6 * (Nat.log 2 1023 / 5) + 7 = 13 ∧ 6 * (Nat.log 2 1024 / 5) + 7 = 19 ∧ 6 * (Nat.log 2 1025 / 5) + 7 = 19 := by
  first
  | decide +kernel
  | norm_num


/-- Non-vacuity of the structural theorem at the new length 10: order 80. -/
example : HasOrder (2 ^ 3 * 10) := by
  simpa using hasOrder_of_golay_list [10] (by simp)
    (fun l hl => by simp at hl; subst hl; exact Asym5.len_ten)

/-- Headline at `m = 31` (one digit, 3 terms): order 3968. -/
example : HasOrder (2 ^ 7 * 31) :=
  asymptoticBound_six_five_seven 31 7 (by decide) (by first | decide | norm_num)

/-- Headline at `m = 33` (two digits). -/
example : HasOrder (2 ^ 13 * 33) :=
  asymptoticBound_six_five_seven 33 13 (by decide) (by first | decide | norm_num)

/-- Headline at `m = 1025` (three digits); the bound `(2, 1, 3)` asks exponent 23 here. -/
example : HasOrder (2 ^ 19 * 1025) :=
  asymptoticBound_six_five_seven 1025 19 (by decide) (by first | decide | norm_num)

/-- Even `m`: the theorem does not ask oddness. -/
example : HasOrder (2 ^ 13 * 32) := hasOrder_of_log5 32 13 (by norm_num) (by first | decide | norm_num)



/-- Regression: the general rule with `b = 1`, `r = 1`, `c0 = 1` gives back the bound `(2, 1, 3)`. -/
example : AsymptoticBound 2 1 3 := by
  have hd : ∀ d, 0 < d → d < 2 ^ 1 → Asym.SumOf Asym5.Len 1 d := by
    intro d hd1 hd2
    have h1 : d = 1 := by rw [pow_one] at hd2; omega
    subst h1
    exact ⟨[1], by simp, by simp, fun w hw => by simp at hw; subst hw; simpa using Asym5.len_two_pow 0⟩
  exact asymptoticBound_of_digits (R := Asym5.Len) (c0 := 1) (b := 1) (r := 1)
    (fun ws hne h => hasOrder_of_golay_list ws hne h) (fun _ hx => Asym5.Len.double hx) Nat.one_pos hd

/-- Negative control: three terms are not two. -/
example : ¬ Asym5.RowOK Asym5.base5 2 7 [4, 2, 1] := by decide +kernel

/-- Negative control: 26 is not a length used here. -/
example : ¬ Asym5.RowOK Asym5.base5 3 31 [26, 4, 1] := by decide +kernel

/-- Negative control: a row with the wrong sum is refused (`4 + 2 + 2 = 8`, not 7). -/
example : ¬ Asym5.RowOK Asym5.base5 3 7 [4, 2, 2] := by decide +kernel

/-- Negative control: the whole table does not pass with 2 terms per digit. -/
example : ¬ ∀ d < 32, 0 < d → Asym5.RowOK Asym5.base5 2 d (Asym5.tab5.getD d []) := by decide +kernel

/-- Negative control: digit 7 is not a sum of at most two entries of `base5`, so `r = 3` is needed with these lengths. -/
example : ¬ ∃ a ∈ (0 :: Asym5.base5), ∃ b ∈ (0 :: Asym5.base5), a + b = 7 := by decide +kernel

end HC
