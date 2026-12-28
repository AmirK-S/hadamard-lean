/-
Layer C: Theorem 3 and its second remark (general abelian group of odd order, Theorem C).
The free block is block 3 (f_4); by permuting the blocks this is no loss.





-/
import HC.Obst2.Bound

open Finset

namespace HC
namespace Obst2

/-- `q` an odd prime, `a` odd, `a² ≡ 1 (mod 4qᵉ)`: `a ≡ ±1 (mod 2qᵉ)`.

-/
theorem sq_modEq_one_primePow {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {a : ℤ} (ha : Odd a)
    (h : a ^ 2 ≡ 1 [ZMOD 4 * q ^ e]) : a ≡ 1 [ZMOD 2 * q ^ e] ∨ a ≡ -1 [ZMOD 2 * q ^ e] := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcop : IsCoprime (2 : ℤ) ((q : ℤ) ^ e) :=
    (Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))).pow_right
  have hdvd : (q : ℤ) ^ e ∣ (a - 1) * (a + 1) := by
    have h1 : (4 * (q : ℤ) ^ e) ∣ a ^ 2 - 1 := Int.modEq_iff_dvd.mp h.symm
    have h2 : (q : ℤ) ^ e ∣ a ^ 2 - 1 := (Dvd.intro_left _ rfl).trans h1
    have h3 : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    rwa [h3]
  obtain ⟨k, hk⟩ := ha
  have e1 : (2 : ℤ) ∣ a - 1 := ⟨k, by rw [hk]; ring⟩
  have e2 : (2 : ℤ) ∣ a + 1 := ⟨k + 1, by rw [hk]; ring⟩
  by_cases hd : (q : ℤ) ∣ a - 1
  · have hnd : ¬ (q : ℤ) ∣ a + 1 := by
      intro hd'
      have h2 : (q : ℤ) ∣ 2 := by
        have := dvd_sub hd' hd
        have h3 : a + 1 - (a - 1) = 2 := by ring
        rwa [h3] at this
      have h4 : q ∣ 2 := by exact_mod_cast h2
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h4)
    left
    rw [mul_comm] at hdvd
    have h5 := hqZ.pow_dvd_of_dvd_mul_left e hnd hdvd
    exact (Int.modEq_iff_dvd.mpr (hcop.mul_dvd e1 h5)).symm
  · right
    have h5 := hqZ.pow_dvd_of_dvd_mul_left e hd hdvd
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rw [sub_neg_eq_add]
    exact hcop.mul_dvd e2 h5

/-- Helper: `a ≡ ±1 (mod 2h)` written with a sign and a multiplier. -/
theorem exists_sign_of_modEq {a h : ℤ} (ha : a ≡ 1 [ZMOD 2 * h] ∨ a ≡ -1 [ZMOD 2 * h]) :
    ∃ c k : ℤ, (c = 1 ∨ c = -1) ∧ a = c + 2 * h * k := by
  rcases ha with ha | ha
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha.symm
    exact ⟨1, k, Or.inl rfl, by linarith⟩
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha.symm
    exact ⟨-1, k, Or.inr rfl, by linarith⟩

/-- Helper, arithmetic part of Theorem 3, first half: three row sums `±1 (mod 2qᵉ)` and
`∑ aᵢ² = 4 (qᵉ m + 1)` force the fourth one to be `±1 (mod 2qᵉ)`. -/
theorem fourth_of_three {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {m : ℤ} {a : Fin 4 → ℤ}
    (hsum : ∑ i, a i ^ 2 = 4 * ((q : ℤ) ^ e * m + 1))
    (h3 : ∀ i : Fin 4, i ≠ 3 → a i ≡ 1 [ZMOD 2 * q ^ e] ∨ a i ≡ -1 [ZMOD 2 * q ^ e]) :
    a 3 ≡ 1 [ZMOD 2 * q ^ e] ∨ a 3 ≡ -1 [ZMOD 2 * q ^ e] := by
  have key : ∀ i : Fin 4, i ≠ 3 → ∃ t : ℤ, a i ^ 2 = 1 + 4 * (q : ℤ) ^ e * t := by
    intro i hi
    obtain ⟨c, k, hc, hk⟩ := exists_sign_of_modEq (h3 i hi)
    refine ⟨c * k + (q : ℤ) ^ e * k ^ 2, ?_⟩
    rw [hk]
    rcases hc with rfl | rfl <;> ring
  obtain ⟨t0, h0⟩ := key 0 (by decide)
  obtain ⟨t1, h1⟩ := key 1 (by decide)
  obtain ⟨t2, h2⟩ := key 2 (by decide)
  rw [Fin.sum_univ_four, h0, h1, h2] at hsum
  have h4 : a 3 ^ 2 = 1 + 4 * (q : ℤ) ^ e * (m - t0 - t1 - t2) := by linarith
  have hodd : Odd (a 3) := by
    have : Odd (a 3 ^ 2) := ⟨2 * (q : ℤ) ^ e * (m - t0 - t1 - t2), by rw [h4]; ring⟩
    exact (Int.odd_pow' two_ne_zero).mp this
  refine sq_modEq_one_primePow hq hq2 hodd (Int.modEq_iff_dvd.mpr ?_).symm
  exact ⟨m - t0 - t1 - t2, by rw [h4]; ring⟩

/-- Helper, arithmetic part of Theorem 3, second half: four row sums `±1 (mod 2h)`, `h m` even,
`h` odd, `∑ aᵢ² = 4 (h m + 1)` give `h² - h + 1 ≤ h m + 1`. -/
theorem bound_of_four {h m : ℤ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hmev : Even m) {a : Fin 4 → ℤ}
    (hsum : ∑ i, a i ^ 2 = 4 * (h * m + 1))
    (h4 : ∀ i, a i ≡ 1 [ZMOD 2 * h] ∨ a i ≡ -1 [ZMOD 2 * h]) :
    h ^ 2 - h + 1 ≤ h * m + 1 := by
  choose c k hc hk using fun i => exists_sign_of_modEq (h4 i)
  have hs : ∀ i, 2 * k i ≡ m [ZMOD 2] := by
    intro i
    obtain ⟨r, hr⟩ := hmev
    exact Int.modEq_iff_dvd.mpr ⟨r - k i, by rw [hr]; ring⟩
  have hsum' : ∑ i, (h * (2 * k i) ^ 2 + 2 * c i * (2 * k i)) = 4 * m := by
    have h0 : h ≠ 0 := by omega
    apply mul_left_cancel₀ h0
    have h5 : ∀ i, a i ^ 2 = 1 + h * (h * (2 * k i) ^ 2 + 2 * c i * (2 * k i)) := by
      intro i
      rw [hk i]
      rcases hc i with h' | h' <;> rw [h'] <;> ring
    simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast at hsum
    linarith
  have := four_terms_bound hh hm (hmev.mul_left h) c (fun i => 2 * k i) hc hs hsum'
  nlinarith

section core

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {U : Type*} [Group U] [Finite U] [DistribMulAction U G]

/-- Helper: Theorem 3 over a general group; `three_invariant_general` and the `Z_p` forms are
read off from it. -/
theorem three_invariant_core (hodd : Odd (Fintype.card G)) (hn : 1 < Fintype.card G)
    (hsr : Semiregular U G) {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hU : Nat.card U = q ^ e)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i : Fin 4, i ≠ 3 → IsInv U (f i)) :
    (rs (f 3) ≡ 1 [ZMOD 2 * q ^ e] ∨ rs (f 3) ≡ -1 [ZMOD 2 * q ^ e]) ∧
      (q : ℤ) ^ (2 * e) - (q : ℤ) ^ e + 1 ≤ Fintype.card G := by
  obtain ⟨m, hm⟩ := card_eq_mul_add_one hsr
  rw [hU] at hm
  have hqodd : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
  have hmpos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [hm, h0] at hn; simp at hn
    · exact h0
  have hmev : Even m := by
    rw [hm] at hodd
    have h1 : Even (q ^ e * m) := by
      rcases Nat.even_or_odd (q ^ e * m) with h' | h'
      · exact h'
      · exact absurd hodd (Nat.not_odd_iff_even.mpr (h'.add_odd odd_one))
    rcases Nat.even_mul.mp h1 with h' | h'
    · exact absurd hqodd (Nat.not_odd_iff_even.mpr h')
    · exact h'
  have hmZ : (Fintype.card G : ℤ) = (q : ℤ) ^ e * m + 1 := by rw [hm]; push_cast; ring
  have hsum : ∑ i, rs (f i) ^ 2 = 4 * ((q : ℤ) ^ e * m + 1) := by rw [sum_sq_rs hf, hmZ]
  have h3 : ∀ i : Fin 4, i ≠ 3 →
      rs (f i) ≡ 1 [ZMOD 2 * q ^ e] ∨ rs (f i) ≡ -1 [ZMOD 2 * q ^ e] := by
    intro i hi
    have h1 := rowSum_inv_modEq hsr (hf.1 i) (hinv i hi)
    rw [hU, hmZ] at h1
    push_cast at h1
    obtain ⟨r, hr⟩ := hmev
    have h2 : (q : ℤ) ^ e * m + 1 - 1 + f i 0 ≡ f i 0 [ZMOD 2 * q ^ e] :=
      Int.modEq_iff_dvd.mpr ⟨-r, by rw [hr]; push_cast; ring⟩
    have h4 := h1.trans h2
    rcases hf.1 i 0 with h0 | h0 <;> rw [h0] at h4
    · exact Or.inl h4
    · exact Or.inr h4
  have h4 := fourth_of_three hq hq2 (a := fun i => rs (f i)) hsum h3
  refine ⟨h4, ?_⟩
  have hall : ∀ i : Fin 4, rs (f i) ≡ 1 [ZMOD 2 * q ^ e] ∨ rs (f i) ≡ -1 [ZMOD 2 * q ^ e] := by
    intro i
    by_cases hi : i = 3
    · rw [hi]; exact h4
    · exact h3 i hi
  have hq1 : (1 : ℤ) ≤ (q : ℤ) ^ e := by exact_mod_cast hqodd.pos
  have hb := bound_of_four hq1 (by exact_mod_cast hmpos) (by exact_mod_cast hmev)
    (a := fun i => rs (f i)) hsum hall
  rw [hmZ, mul_comm 2 e, pow_mul]
  exact hb

end core

section zmod

variable {p : ℕ} [Fact p.Prime]

/-- `p` an odd prime, `U ≤ (ZMod p)ˣ` of order `qᵉ`, `q` an odd prime;
a GS quadruple over `Z_p` with blocks 0, 1, 2 `U`-invariant and block 3 arbitrary. Then
`a₃ ≡ ±1 (mod 2qᵉ)` as well.
 -/
theorem three_invariant_forces_fourth (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ) {q e : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hU : Nat.card U = q ^ e)
    {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f)
    (hinv : ∀ i : Fin 4, i ≠ 3 → ∀ u ∈ U, ∀ x, f i ((u : ZMod p) * x) = f i x) :
    rs (f 3) ≡ 1 [ZMOD 2 * q ^ e] ∨ rs (f 3) ≡ -1 [ZMOD 2 * q ^ e] := by
  have hpodd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]; exact (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp1 : 1 < Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact (Fact.out : p.Prime).one_lt
  exact (three_invariant_core hpodd hp1 (semiregular_units U) hq hq2 hU hf
    (fun i hi => (isInv_units_iff U (f i)).mpr (hinv i hi))).1

/-- Same hypotheses: `p ≥ q^(2e) - qᵉ + 1`.

-/
theorem three_invariant_bound (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ) {q e : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hU : Nat.card U = q ^ e)
    {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f)
    (hinv : ∀ i : Fin 4, i ≠ 3 → ∀ u ∈ U, ∀ x, f i ((u : ZMod p) * x) = f i x) :
    (q : ℤ) ^ (2 * e) - (q : ℤ) ^ e + 1 ≤ p := by
  have hpodd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]; exact (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp1 : 1 < Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact (Fact.out : p.Prime).one_lt
  have h := (three_invariant_core hpodd hp1 (semiregular_units U) hq hq2 hU hf
    (fun i hi => (isInv_units_iff U (f i)).mpr (hinv i hi))).2
  rwa [ZMod.card] at h

end zmod

section general

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {U : Type*} [Group U] [Finite U] [DistribMulAction U G]

/-- `G` abelian of odd order `n > 1`, `U` semiregular of order `qᵉ`
(`q` an odd prime), three `U`-invariant blocks: the fourth row sum is `±1 (mod 2qᵉ)` and
`n ≥ q^(2e) - qᵉ + 1`.
-/
theorem three_invariant_general (hodd : Odd (Fintype.card G)) (hn : 1 < Fintype.card G)
    (hsr : Semiregular U G) {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hU : Nat.card U = q ^ e)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i : Fin 4, i ≠ 3 → IsInv U (f i)) :
    (rs (f 3) ≡ 1 [ZMOD 2 * q ^ e] ∨ rs (f 3) ≡ -1 [ZMOD 2 * q ^ e]) ∧
      (q : ℤ) ^ (2 * e) - (q : ℤ) ^ e + 1 ≤ Fintype.card G := by
  exact three_invariant_core hodd hn hsr hq hq2 hU hf hinv

end general

end Obst2
end HC
