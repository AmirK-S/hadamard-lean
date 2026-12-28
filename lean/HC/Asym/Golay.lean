/-
Golay pairs of length 2^j, and the definition `GolayLen`.






Depends on: HC.Asym.Sig.
-/
import HC.Asym.Sig

namespace HC
namespace Asym

noncomputable
section

variable {n : ℕ}

/-- The arc `{0, 1, ..., l-1}` of `ZMod n` (image of `range l` under the cast). -/
def arc (l : ℕ) : Finset (ZMod n) := (Finset.range l).image (fun i : ℕ => (i : ZMod n))

/-- A real Golay pair of length `l` in `ℤ[ZMod n]`: `E` and `F` are `±1` on the arc
`[0, l)` and `0` elsewhere, and `E E* + F F* = 2l` (periodic autocorrelations sum to `2l δ`). -/
def IsGolay (l : ℕ) (E F : A n) : Prop :=
  Sig (arc l) E ∧ Sig (arc l) F ∧ E * inv E + F * inv F = ((2 * l : ℕ) : A n)

/-- `arc (l + l') = arc l ∪ (l + arc l')`.
`Finset.range_add` gives `range l ∪ (range l').map (addLeftEmbedding l)`; then
`Finset.map_eq_image`, `Finset.image_union`, `Finset.image_image`, `Nat.cast_add`. -/
theorem arc_add (l l' : ℕ) :
    (arc (l + l') : Finset (ZMod n)) = arc l ∪ (arc l').image ((l : ZMod n) + ·) := by
  ext g
  simp only [arc, Finset.mem_union, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < l
    · exact Or.inl ⟨i, h, rfl⟩
    · refine Or.inr ⟨i - l, by omega, ?_⟩
      rw [Nat.cast_sub (by omega : l ≤ i)]
      ring
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨l + i, by omega, Nat.cast_add l i⟩

/-- If `l + l' ≤ n`, the arc `[0, l)` and the shifted arc `l + [0, l')` are disjoint in
`ZMod n` (no wrap-around).
-/
theorem disjoint_arc_shift {l l' : ℕ} (h : l + l' ≤ n) :
    Disjoint (arc l : Finset (ZMod n)) ((arc l').image ((l : ZMod n) + ·)) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  simp only [arc, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and] at hg1 hg2
  obtain ⟨i, hi, rfl⟩ := hg1
  obtain ⟨j, hj, hij⟩ := hg2
  have hc : ((l + j : ℕ) : ZMod n) = (i : ZMod n) := by push_cast; exact hij
  rw [ZMod.natCast_eq_natCast_iff'] at hc
  have h1 : (l + j) % n = l + j := Nat.mod_eq_of_lt (by omega)
  have h2 : i % n = i := Nat.mod_eq_of_lt (by omega)
  omega

/-- `(1, 1)` is a Golay pair of length 1: `arc 1 = {0}`, `1·1* + 1·1* = 2`.
 -/
theorem isGolay_one : IsGolay 1 (1 : A n) 1 := by
  have h : (arc 1 : Finset (ZMod n)) = {0} := by simp [arc]
  refine ⟨by rw [h]; exact sig_one, by rw [h]; exact sig_one, ?_⟩
  rw [map_one]
  push_cast
  ring

/-- Golay doubling: if `(E, F)` is a pair of length `l` and `2l ≤ n`, then
`(E + T^l F, E - T^l F)` is a pair of length `2l`.
Identity: with `u = T^l`, `u · inv u = 1`,
`(E+uF)(E*+u*F*) + (E-uF)(E*-u*F*) = 2(EE* + FF*)`: `map_add`, `map_sub`, `map_mul`, `linear_combination`. -/
theorem IsGolay.double {l : ℕ} {E F : A n} (h : IsGolay l E F) (hl : 2 * l ≤ n) :
    IsGolay (2 * l) (E + mono (l : ZMod n) * F) (E - mono (l : ZMod n) * F) := by
  obtain ⟨hE, hF, hEF⟩ := h
  have harc : (arc (2 * l) : Finset (ZMod n)) = arc l ∪ (arc l).image ((l : ZMod n) + ·) := by
    rw [two_mul]; exact arc_add l l
  have hd := disjoint_arc_shift (n := n) (l := l) (l' := l) (by omega)
  refine ⟨by rw [harc]; exact hE.add (hF.mono_mul _) hd,
    by rw [harc]; exact hE.sub (hF.mono_mul _) hd, ?_⟩
  have hu := mono_mul_inv_mono (l : ZMod n)
  simp only [map_add, map_sub, map_mul]
  have h4 : ((2 * (2 * l) : ℕ) : A n) = 2 * ((2 * l : ℕ) : A n) := by push_cast; ring
  rw [h4, ← hEF]
  linear_combination (2 * F * inv F) * hu

end

/-! ### Non-vacuity and negative control -/

/-- Non-vacuity: the Golay pair of length 1, in `ℤ[ZMod 4]`. -/
example : IsGolay 1 (1 : A 4) 1 := isGolay_one

/-- Non-vacuity: the Golay pair `(1 + T, 1 - T)` of length 2, in `ℤ[ZMod 4]`, obtained by C3 from C2. -/

example : IsGolay 2 (1 + mono 1 : A 4) (1 - mono 1) := by
  have h := (isGolay_one (n := 4)).double (by norm_num)
  simpa using h

/-- Negative control: `(1 + T, 1 + T)` is not a Golay pair in `ℤ[ZMod 8]`; the
supports are right, but `EE* + FF* = 4 + 2T + 2T⁻¹ ≠ 4`. -/
theorem not_isGolay_two_bad : ¬ IsGolay 2 (1 + mono 1 : A 8) (1 + mono 1) := by
  rintro ⟨-, -, h⟩
  have hinv : inv (1 + mono 1 : A 8) = 1 + mono (-1) := by rw [map_add, map_one, inv_mono]
  have hu := mono_add (n := 8) 1 (-1)
  rw [add_neg_cancel, mono_zero] at hu
  have hX : (1 + mono 1 : A 8) * inv (1 + mono 1) = mono 0 + mono 0 + mono 1 + mono (-1) := by
    rw [hinv, mono_zero]
    linear_combination (-1 : A 8) * hu
  rw [hX] at h
  have h1 := congrArg (fun x : A 8 => x.coeff 1) h
  simp (config := {decide := true}) only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mono,
    coeff_natCast_apply] at h1

end Asym

/-- A length `l` is Golay if, in every cyclic group ring `ℤ[ZMod n]` with
`l ≤ n`, there is a real Golay pair of length `l`. -/
def GolayLen (l : ℕ) : Prop := ∀ (n : ℕ) [NeZero n], l ≤ n → ∃ E F : Asym.A n, Asym.IsGolay l E F

/-- Every power of two is a Golay length.

-/
theorem golayLen_two_pow (j : ℕ) : GolayLen (2 ^ j) := by
  induction j with
  | zero => intro n _ _; exact ⟨1, 1, by rw [pow_zero]; exact Asym.isGolay_one⟩
  | succ j ih =>
    intro n _ hj
    have h2 : 2 ^ j ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)) hj
    obtain ⟨E, F, hEF⟩ := ih n h2
    have hd := hEF.double (by rw [← pow_succ']; exact hj)
    rw [← pow_succ'] at hd
    exact ⟨_, _, hd⟩

/-- Non-vacuity: 1 is a Golay length. -/
example : GolayLen 1 := by simpa using golayLen_two_pow 0

end HC
