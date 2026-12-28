/-
The Golay lengths used here (2^a and 10 * 2^a), with the data pair of length 10. A pair of length 26 is also
given; the headline does not use it.

Source of the two pairs: Du-Jiang, arXiv:2401.15381 v1, Section II-A, eq. (11) and (12).
Correctness does not rest on the source: Lean decides the condition.





Depends on: HC.Asym5.Bridge.
-/
import HC.Asym5.Bridge

namespace HC

namespace Asym5

/-! ### The pair of length 10 -/

/-- First sequence of the Golay pair of length 10: Du-Jiang, arXiv:2401.15381 v1, eq. (11); also the
abstract of Golay 1961. -/
def g10a : List ℤ := [1, -1, -1, 1, -1, 1, -1, -1, -1, 1]

/-- Second sequence of the Golay pair of length 10 (same source). -/
def g10b : List ℤ := [1, -1, -1, -1, -1, -1, -1, 1, 1, -1]

/-- `(g10a, g10b)` passes the data check of length 10: ten signs each, and the autocorrelations add up to
`(20, 0, ..., 0)`. -/
theorem g10_data : GolayData 10 g10a g10b := by
  decide +kernel

end Asym5

/-- 10 is a Golay length. -/
theorem golayLen_ten : GolayLen 10 := by
  exact golayLen_of_data Asym5.g10_data

/-- Lemma 4: Golay lengths double.
 -/
theorem GolayLen.double {l : ℕ} (h : GolayLen l) : GolayLen (2 * l) := by
  intro n _ hn
  obtain ⟨E, F, hEF⟩ := h n (by omega)
  exact ⟨_, _, hEF.double hn⟩

namespace Asym5

/-! ### The lengths of the ladder -/

/-- The lengths of the ladder: positive Golay lengths. A plain `def`, so that dot notation finds
`Len.double`. It unfolds to the condition that `HC.hasOrder_of_golay_list` puts on each term. -/
def Len (x : ℕ) : Prop := 0 < x ∧ GolayLen x

/-- The lengths of the ladder are closed under doubling.
 -/
theorem Len.double {x : ℕ} (h : Len x) : Len (2 * x) := by
  exact ⟨by have := h.1; omega, h.2.double⟩

/-- Every power of two is a length of the ladder. -/
theorem len_two_pow (j : ℕ) : Len (2 ^ j) := by
  exact ⟨by positivity, golayLen_two_pow j⟩

/-- 10 is a length of the ladder. -/
theorem len_ten : Len 10 := by
  exact ⟨by norm_num, golayLen_ten⟩

/-- The lengths used for the digits of base 32. -/
def base5 : List ℕ := [1, 2, 4, 8, 16, 10, 20]

/-- Every entry of `base5` is a length of the ladder.


-/
theorem len_base5 : ∀ x ∈ base5, Len x := by
  intro x hx
  simp only [base5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using len_two_pow 0
  · simpa using len_two_pow 1
  · simpa using len_two_pow 2
  · simpa using len_two_pow 3
  · simpa using len_two_pow 4
  · exact len_ten
  · exact len_ten.double

/-! ### Optional: the pair of length 26 (not used by the headline) -/

/-- First sequence of the Golay pair of length 26: Du-Jiang, arXiv:2401.15381 v1, eq. (12).
Not used by the headline. -/
def g26a : List ℤ :=
  [-1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1]

/-- Second sequence of the Golay pair of length 26 (same source). -/
def g26b : List ℤ :=
  [-1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1]

/-- `(g26a, g26b)` passes the data check of length 26.
 -/
theorem g26_data : GolayData 26 g26a g26b := by
  decide +kernel

end Asym5

/-- 26 is a Golay length. -/
theorem golayLen_twentysix : GolayLen 26 := by
  exact golayLen_of_data Asym5.g26_data

namespace Asym5

/-! ### Non-vacuity and negative controls -/

/-- Control data: `g10a` with its 4th sign flipped. -/
def g10bad : List ℤ := [1, -1, -1, -1, -1, 1, -1, -1, -1, 1]

/-- Negative control: one flipped sign breaks the data check. -/
example : ¬ GolayData 10 g10bad g10b := by decide +kernel

/-- Negative control: `(1, 1), (1, 1)` is not a pair (`c₁` sums to 2). -/
example : ¬ GolayData 2 [1, 1] [1, 1] := by decide +kernel

/-- Type trap: there is no data of length 0 (`l - 1` is a natural subtraction). -/
example : ¬ GolayData 0 [] [] := by decide +kernel

/-- Negative control: the length is part of the check (lists of length 2, claimed length 3). -/
example : ¬ GolayData 3 [1, 1] [1, -1] := by decide +kernel

/-- `acorr` on the data. -/
example : acorr g10a = [10, -3, 0, -1, 0, 1, 2, -1, -2, 1] ∧ acorr g10b = [10, 3, 0, 1, 0, -1, -2, 1, 2, -1] := by
  decide +kernel

/-- `acorr` against the direct formula `c_s = ∑_{i < l - s} e_i e_{i+s}`, on `g10a`. -/
example : acorr g10a = (List.range 10).map (fun s =>
    ((List.range (10 - s)).map (fun i => g10a.getD i 0 * g10a.getD (i + s) 0)).sum) := by
  decide +kernel

/-- Non-vacuity of B5 in the wrap-around range: `n = 16 < 2 * 10 - 1`. -/
example : Asym.IsGolay 10 (seqA 16 g10a) (seqA 16 g10b) := isGolay_seqA g10_data (by norm_num)

/-- Non-vacuity: 20 is a Golay length. -/
example : GolayLen 20 := by simpa using golayLen_ten.double

end Asym5

end HC
