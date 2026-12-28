/-
The exponent route as a Lean tree. Open pieces are `def ... : Prop` (statements, not assumed anywhere);
proved links are theorems.

Form used by Du–Jiang (arXiv:2401.15381, Theorem 3): order 2^t m exists for every odd m once
t ≥ a ⌊log₂ m / b⌋ + c. The exponent constant is a / b; the Hadamard conjecture is a = 0, c = 2.
For a positive integer b, ⌊log₂ m / b⌋ = ⌊⌊log₂ m⌋ / b⌋, so `Nat.log 2 m / b` is exact.
-/
import HC.Reductions

namespace HC

/-- Asymptotic existence with constants `(a, b, c)`, stated with the odd part `m`. -/
def AsymptoticBound (a b c : ℕ) : Prop :=
  ∀ m t : ℕ, Odd m → a * (Nat.log 2 m / b) + c ≤ t → HasOrder (2 ^ t * m)

/-- Same, stated with `s` where the odd part is `2s + 1` (form of arXiv:2511.14653, Lemma 5). -/
def AsymptoticBoundS (a b c : ℕ) : Prop :=
  ∀ s t : ℕ, a * (Nat.log 2 s / b) + c ≤ t → HasOrder (2 ^ t * (2 * s + 1))

/-! ### Open statements (nothing below assumes them) -/

/-- Du–Jiang 2024, arXiv:2401.15381 Theorem 3 (preprint, not peer reviewed): exponent 6/40 = 3/20. -/
def DuJiangStatement : Prop := AsymptoticBound 6 40 10

/-- Livinskyi 2012 thesis, as quoted by Du–Jiang: exponent 6/26 = 3/13. The original source was not read. -/
def LivinskyiStatement : Prop := AsymptoticBoundS 6 26 11

/-- Craigen 1995, as quoted in arXiv:2511.14653 (a=4, b=6, c=6): exponent 2/3. The original source was not read. -/
def CraigenStatement : Prop := AsymptoticBoundS 4 6 6

/-! ### Proved links -/

theorem asymptoticBound_zero_iff (b c : ℕ) : AsymptoticBound 0 b c ↔ BoundedExponent c := by
  simp [AsymptoticBound, BoundedExponent]

/-- The top of the tree: exponent constant 0 with additive constant 2 is the conjecture. -/
theorem asymptoticBound_zero_two_iff (b : ℕ) : AsymptoticBound 0 b 2 ↔ Conjecture := by
  rw [asymptoticBound_zero_iff, conjecture_iff_boundedExponent]

/-- Weaker constants follow from stronger ones. -/
theorem AsymptoticBound.mono {a a' b c c' : ℕ} (h : AsymptoticBound a b c) (ha : a ≤ a')
    (hc : c ≤ c') : AsymptoticBound a' b c' := fun m t hm ht =>
  h m t hm (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) hc) ht)

/-- A larger divisor `b` (smaller exponent) gives the stronger statement. -/
theorem AsymptoticBound.of_le_div {a b b' c : ℕ} (h : AsymptoticBound a b' c) (hb : 0 < b)
    (hbb : b ≤ b') : AsymptoticBound a b c := fun m t hm ht =>
  h m t hm (le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.div_le_div_left hbb hb)) _) ht)

/-- The `s`-form implies the `m`-form with the same constants. -/
theorem AsymptoticBoundS.toAsymptoticBound {a b c : ℕ} (h : AsymptoticBoundS a b c) :
    AsymptoticBound a b c := by
  intro m t hm ht
  obtain ⟨s, rfl⟩ := hm
  have hs : Nat.log 2 s ≤ Nat.log 2 (2 * s + 1) := Nat.log_mono_right (by omega)
  have := h s t (le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right hs)) _) ht)
  simpa [add_comm, mul_comm] using this

/-- Any asymptotic bound puts every odd number inside some Hadamard order. -/
theorem AsymptoticBound.exists_order {a b c : ℕ} (h : AsymptoticBound a b c) (m : ℕ) (hm : Odd m) :
    ∃ t, HasOrder (2 ^ t * m) :=
  ⟨_, h m _ hm le_rfl⟩

end HC
