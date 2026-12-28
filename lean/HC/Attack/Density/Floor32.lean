/-
Arithmetic on the parameters of one published lemma.

The parameters are those of Lemma 3.1 of C. Young, "A Positive Lower Density of Real Hadamard Orders",
hexagonmath 2612.08633 v1, p. 3:
`q` an odd prime, `1 ≤ c`, `3 c ≤ l`, `r = l - c`, `N = (q + 1) l - c`,
`a = (q + 1) l - 2 c`, and Hadamard matrices of orders `s l`, `s a`, `s r`, `s c`.
The lemma returns an object of weight `2 s N` and size `4 lcm(c, r)`; once filled it gives a Hadamard matrix of
order `2 s N b`, where `b` is a Hadamard order and a sum of sizes that uses `4 lcm(c, r)`, so `b ≥ 4`.

This file proves ARITHMETIC ONLY, on these parameters: `8 ∣ 2 s N`, so `32 ∣ 2 s N b`.
The lemma of the paper is not formalised here; the link between these hypotheses and that lemma is our reading.
What is used: `1 ≤ c`, `2 c < l` (weaker than the `3 c ≤ l` of the lemma), and the orders `s l` and `s r`.
That `q` is odd is used only in `odd_case` and `a_mod_four`; that `q` is prime is never used.
`2 c < l` cannot be weakened to `2 c ≤ l`: see `sharp_at_two_c`.

-/
import HC.Reductions

namespace HC.Density

/-- A Hadamard order above 2 is a multiple of 4 (Mathlib's `Matrix.IsHadamard.four_dvd_card`). -/
theorem four_dvd_of_hasOrder {n : ℕ} (h : HasOrder n) (hn : 2 < n) : 4 ∣ n := by
  obtain ⟨H, hH⟩ := h
  simpa using hH.four_dvd_card (by simpa using hn)

/-- The weight `2 s N` is a multiple of 8, whatever the parity of `N` and whatever `q`. -/
theorem eight_dvd_weight {q l c s : ℕ} (hc : 0 < c) (hl : 2 * c < l)
    (h1 : HasOrder (s * l)) (h2 : HasOrder (s * (l - c))) :
    8 ∣ 2 * s * ((q + 1) * l - c) := by
  by_cases h4 : 4 ∣ s
  · obtain ⟨u, rfl⟩ := h4
    exact ⟨u * ((q + 1) * l - c), by ring⟩
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h4)
  have hl3 : 3 ≤ l := by omega
  have d1 : 4 ∣ s * l := four_dvd_of_hasOrder h1
    (lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (show 1 ≤ s from hs) hl3))
  rcases Nat.even_or_odd s with ⟨v, rfl⟩ | hs'
  · -- `s = 2 v` with `v` odd: `l` and `l - c` are even, so `c` and `N` are even
    have hv : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have two : ∀ x, 4 ∣ (v + v) * x → 2 ∣ x := fun x hx => by
      have e2 : (v + v) * x = 2 * (v * x) := by ring
      rw [e2] at hx
      exact hv.dvd_of_dvd_mul_left (by omega)
    have hr : 2 ≤ l - c := by omega
    have d2 : 4 ∣ (v + v) * (l - c) := four_dvd_of_hasOrder h2
      (lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by omega : 2 ≤ v + v) hr))
    obtain ⟨x, hx⟩ := two _ d1
    have r2 := two _ d2
    have e1 : (q + 1) * l = 2 * ((q + 1) * x) := by rw [hx]; ring
    obtain ⟨n, hn⟩ : 2 ∣ (q + 1) * l - c := by rw [e1]; omega
    rw [hn]
    exact ⟨v * n, by ring⟩
  · -- `s` odd: `4 ∣ l` and `4 ∣ l - c`, so `4 ∣ c` and `4 ∣ N`
    have hco : Nat.Coprime 4 s := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hs')
    obtain ⟨x, hx⟩ : 4 ∣ l := hco.dvd_of_dvd_mul_left d1
    have hr : 3 ≤ l - c := by omega
    have d2 : 4 ∣ s * (l - c) := four_dvd_of_hasOrder h2
      (lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (show 1 ≤ s from hs) hr))
    have r4 : 4 ∣ l - c := hco.dvd_of_dvd_mul_left d2
    have e1 : (q + 1) * l = 4 * ((q + 1) * x) := by rw [hx]; ring
    obtain ⟨n, hn⟩ : 4 ∣ (q + 1) * l - c := by rw [e1]; omega
    rw [hn]
    exact ⟨s * n, by ring⟩

/-- Every order `2 s N b` reached by filling with a Hadamard matrix of order `b > 2` is a multiple of 32.
In the lemma `b` is a sum of sizes that uses `4 lcm(c, l - c)`, so `b ≥ 4`. -/
theorem thirtytwo_dvd_order {q l c s b : ℕ} (hc : 0 < c) (hl : 2 * c < l)
    (h1 : HasOrder (s * l)) (h2 : HasOrder (s * (l - c))) (hb : HasOrder b) (hb2 : 2 < b) :
    32 ∣ 2 * s * ((q + 1) * l - c) * b := by
  exact mul_dvd_mul (eight_dvd_weight (q := q) hc hl h1 h2) (four_dvd_of_hasOrder hb hb2)

/-- `2 c < l` cannot be weakened to `2 c ≤ l`: at `(q, l, c, s) = (3, 2, 1, 2)` the two orders are `4` and `2`,
and the weight `2 s N` is `28`. -/
theorem sharp_at_two_c :
    HasOrder (2 * 2) ∧ HasOrder (2 * (2 - 1)) ∧ ¬ 8 ∣ 2 * 2 * ((3 + 1) * 2 - 1) := by
  refine ⟨hasOrder_two.mul hasOrder_two, ?_, by norm_num⟩
  simpa using hasOrder_two

/-- When `N` is odd: `c` is odd and `4 ∣ s`. -/
theorem odd_case {q l c s : ℕ} (hq : Odd q) (hl : 2 * c < l) (hN : Odd ((q + 1) * l - c))
    (h1 : HasOrder (s * l)) (h2 : HasOrder (s * (l - c))) :
    Odd c ∧ 4 ∣ s := by
  have hc : Odd c := by
    obtain ⟨k, rfl⟩ := hq
    have e : (2 * k + 1 + 1) * l = 2 * ((k + 1) * l) := by ring
    rw [e] at hN
    rw [Nat.odd_iff] at hN ⊢
    omega
  refine ⟨hc, ?_⟩
  have h8 := eight_dvd_weight (q := q) hc.pos hl h1 h2
  rw [mul_assoc] at h8
  have h4 : 4 ∣ s * ((q + 1) * l - c) := by omega
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left 2 hN.coprime_two_left) h4

/-- With `c` odd, the size `4 lcm(c, l - c)` is four times an odd number exactly when `l` is even. -/
theorem lcm_odd_iff {l c : ℕ} (hc : Odd c) (hcl : c ≤ l) :
    Odd (Nat.lcm c (l - c)) ↔ Even l := by
  have hr : Odd (l - c) ↔ Even l := by
    rw [Nat.odd_iff] at hc ⊢
    rw [Nat.even_iff]
    omega
  rw [← hr]
  exact ⟨fun h => Odd.of_dvd_nat h (Nat.dvd_lcm_right _ _),
    fun h => Odd.of_dvd_nat (hc.mul h) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩

/-- In that case `a = (q + 1) l - 2 c` is `2` modulo `4`: there is no Hadamard matrix of order `a`. -/
theorem a_mod_four {q l c : ℕ} (hq : Odd q) (hc : Odd c) (hl : Even l) (hcl : c ≤ l) :
    ((q + 1) * l - 2 * c) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := hc
  obtain ⟨e, rfl⟩ := hl
  have h : (2 * k + 1 + 1) * (e + e) = 4 * (k * e) + 4 * e := by ring
  rw [h]
  omega

end HC.Density
