/-
The headline with the cell of order 256: a witness of width `2 ^ w` and length `a` gives an amicable pair, hence a
skew Hadamard matrix, of order `2 ^ (4 + 8 w) (2 a + 1)` (Main.lean: `4 + 11 w`).
Credit: the construction and the transfer are Puniru's, "Real Hadamard orders with a prescribed odd part", working
paper v1.0, Part IV; `U, P, C, F` are of H. Verma's type, arXiv:2612.27940.
The cell of order 256 is a variant used here, not the cell of order 2048 of that part.
The last corollary uses the packets of J. Kline ("A subpower bound on the doublings needed for Hadamard orders")
formalised in HC.Sub.
-/
import HC.Attack.SkewLinear.Cell256

namespace HC

/-- A witness of width `2 ^ w` and length `a` gives an amicable pair of order `2 ^ (4 + 8 w) (2 a + 1)`. -/
theorem hasAmicableOrder_of_klen_eight {w a : ℕ} (h : Sub.KLen w a) :
    SkewLinear.HasAmicableOrder (2 ^ (4 + 8 * w) * (2 * a + 1)) := by
  have h1 := SkewLinear.hasAmicableOrder_of_cell SkewLinear.cell256 h
  rwa [show 16 * 256 ^ w = 2 ^ (4 + 8 * w) by rw [pow_add, pow_mul]; norm_num] at h1

/-- The skew exponent `4 + 8 w`. -/
theorem hasSkewOrder_of_klen_eight {w a : ℕ} (h : Sub.KLen w a) :
    HasSkewOrder (2 ^ (4 + 8 * w) * (2 * a + 1)) :=
  (hasAmicableOrder_of_klen_eight h).hasSkewOrder (by positivity)

/-- With the packets of J. Kline: every odd `q`, every `t ≥ 8 klineBound (q / 2) - 4`. -/
theorem hasSkewOrder_of_klineBound_eight (q t : ℕ) (hq : Odd q) (ht : 8 * klineBound (q / 2) ≤ t + 4) :
    HasSkewOrder (2 ^ t * q) := by
  obtain ⟨a, rfl⟩ := hq
  rw [show (2 * a + 1) / 2 = a by omega] at ht
  obtain ⟨E, hE, hKE⟩ := Sub.closed_main Sub.klen_closed a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 + 8 * E ≤ t by omega)
  have h := (hasSkewOrder_of_klen_eight hKE).two_pow_mul d
  rwa [← mul_assoc, ← pow_add, add_comm d] at h

/-- Non-vacuity with one real use of the cell: width `2`, length `2`, order `2 ^ 12 * 5`. -/
example : HasSkewOrder (2 ^ 12 * 5) := hasSkewOrder_of_klen_eight (w := 1) (a := 2) (Sub.klen_two_pow 0 1)

end HC

/-- info: 'HC.hasAmicableOrder_of_klen_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasAmicableOrder_of_klen_eight

/-- info: 'HC.hasSkewOrder_of_klen_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_klen_eight

/-- info: 'HC.hasSkewOrder_of_klineBound_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_klineBound_eight
