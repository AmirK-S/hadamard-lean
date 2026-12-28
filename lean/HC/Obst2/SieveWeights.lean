import Mathlib

/-!
Theorem 7(a), sieve input, part 2 of 3: Selberg's Λ² weights for a general `BoundingSieve`.

Mathlib (`Mathlib/NumberTheory/SelbergSieve.lean`) has the set-up of the Selberg sieve: the bound
`siftedSum ≤ totalMass * mainSum + errSum` for upper Moebius weights, the Λ² weights, and the
diagonalisation of their main sum. It stops before choosing weights. This file chooses them and
proves the resulting bound

  `siftedSum ≤ totalMass / U + (#D)² * Bw² * Br`,   `U = ∑_{l ∈ L} ν(l)`,

for a finite set `L` of divisors of `prodPrimes` containing `1`. The weights use `ν` in place of the
Selberg terms `g`; since `ν ≤ g` this loses a constant factor only, and it avoids infinite series.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace HC
namespace Obst2
namespace Sieve

/-- `∑_{e ∣ k} μ(e) = [k = 1]`. -/
theorem sum_moebius_divisors (k : ℕ) : ∑ e ∈ k.divisors, μ e = if k = 1 then 1 else 0 := by
  have h : ((μ * ζ : ArithmeticFunction ℤ)) k = (1 : ArithmeticFunction ℤ) k := by
    rw [moebius_mul_coe_zeta]
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- Dual Moebius sum: for squarefree `m`, `∑_{l ∣ d ∣ m} μ(d) = μ(l) [l = m]`. -/
theorem sum_moebius_dvd {m l : ℕ} (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then μ d else 0) = if l = m then μ l else 0 := by
  by_cases hlm : l ∣ m
  · obtain ⟨k, rfl⟩ := hlm
    have hl0 : l ≠ 0 := fun h => hm.ne_zero (by simp [h])
    have hk0 : k ≠ 0 := fun h => hm.ne_zero (by simp [h])
    have hcop : l.Coprime k := Nat.coprime_of_squarefree_mul hm
    rw [← Finset.sum_filter]
    have himg : (l * k).divisors.filter (fun d => l ∣ d) = k.divisors.image (fun e => l * e) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_image]
      constructor
      · rintro ⟨⟨hd, _⟩, e, rfl⟩
        exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl0)).mp hd, hk0⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left l he, hm.ne_zero⟩, Dvd.intro _ rfl⟩
    rw [himg, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h)]
    have hmul : ∀ e ∈ k.divisors, μ (l * e) = μ l * μ e := by
      intro e he
      exact isMultiplicative_moebius.map_mul_of_coprime
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop)
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, sum_moebius_divisors]
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · have hne : l ≠ l * k := by
        intro h
        apply hk1
        have h2 : l * 1 = l * k := by rw [mul_one]; exact h
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h2).symm
      rw [ite_eq_right hk1, ite_eq_right hne, mul_zero]
  · have h1 : ∀ d ∈ m.divisors, (if l ∣ d then μ d else 0) = 0 := by
      intro d hd
      rw [ite_eq_right]
      exact fun h => hlm (h.trans (Nat.dvd_of_mem_divisors hd))
    rw [Finset.sum_eq_zero h1, ite_eq_right]
    rintro rfl
    exact hlm dvd_rfl

variable (s : BoundingSieve) (L : Finset ℕ)

/-- `U = ∑_{l ∈ L} ν(l)`. -/
noncomputable def selU : ℝ := ∑ l ∈ L, s.nu l

/-- The weights: `w(d) = μ(d) / (ν(d) U) * ∑_{m ∈ L, d ∣ m} ν(m)`. -/
noncomputable def selW (d : ℕ) : ℝ :=
  (μ d : ℝ) / (s.nu d * selU s L) * ∑ m ∈ L, if d ∣ m then s.nu m else 0

section

variable (hL : ∀ l ∈ L, l ∣ s.prodPrimes) (h1 : 1 ∈ L)
include hL h1

theorem selU_pos : 0 < selU s L := by
  unfold selU
  exact Finset.sum_pos (fun l hl => BoundingSieve.nu_pos_of_dvd_prodPrimes (hL l hl)) ⟨1, h1⟩

theorem selW_one : selW s L 1 = 1 := by
  have hU := selU_pos s L hL h1
  unfold selW
  have h : (∑ m ∈ L, if 1 ∣ m then s.nu m else 0) = selU s L := by
    simp [selU]
  rw [h, s.nu_mult.1, moebius_apply_one]
  have hU' : selU s L ≠ 0 := hU.ne'
  push_cast
  field_simp

/-- The diagonal coordinates of the weights. -/
theorem sum_nu_selW {l : ℕ} :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selW s L d else 0) =
      if l ∈ L then (μ l : ℝ) * s.nu l / selU s L else 0 := by
  have hU := selU_pos s L hL h1
  have hU' : selU s L ≠ 0 := hU.ne'
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  have step1 : ∀ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selW s L d else 0) =
      ∑ m ∈ L, s.nu m / selU s L * (if d ∣ m then (if l ∣ d then (μ d : ℝ) else 0) else 0) := by
    intro d hd
    have hnu : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (Nat.dvd_of_mem_divisors hd)
    by_cases hld : l ∣ d
    · rw [ite_eq_left hld]
      have e : s.nu d * selW s L d =
          (μ d : ℝ) / selU s L * ∑ m ∈ L, if d ∣ m then s.nu m else 0 := by
        unfold selW
        field_simp
      rw [e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [ite_eq_left hld]
      split_ifs
      · ring
      · ring
    · rw [ite_eq_right hld]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [ite_eq_right hld]
      simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ m ∈ L, (∑ d ∈ s.prodPrimes.divisors,
      s.nu m / selU s L * (if d ∣ m then (if l ∣ d then (μ d : ℝ) else 0) else 0)) =
        if l = m then s.nu m / selU s L * (μ l : ℝ) else 0 := by
    intro m hm
    rw [← Finset.mul_sum, ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 (hL m hm)]
    have hsq : Squarefree m := Squarefree.squarefree_of_dvd (hL m hm) s.prodPrimes_squarefree
    have h2 : (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℝ) else 0) =
        if l = m then (μ l : ℝ) else 0 := by
      exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) (sum_moebius_dvd (l := l) hsq)
    rw [h2]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl step2, Finset.sum_ite_eq]
  split_ifs
  · ring
  · rfl

/-- The main sum of the Λ² sieve with these weights is at most `1 / U`. -/
theorem mainSum_selW_le :
    s.mainSum (BoundingSieve.lambdaSquared (selW s L)) ≤ 1 / selU s L := by
  have hU := selU_pos s L hL h1
  have hU' : selU s L ≠ 0 := hU.ne'
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selW s L d else 0) ^ 2
        ≤ if l ∈ L then s.nu l / selU s L ^ 2 else 0 := by
    intro l hl
    have hlP := Nat.dvd_of_mem_divisors hl
    rw [sum_nu_selW s L hL h1]
    by_cases hlL : l ∈ L
    · rw [ite_eq_left hlL, ite_eq_left hlL]
      have hnu := BoundingSieve.nu_pos_of_dvd_prodPrimes hlP
      have hg : s.nu l ≤ s.selbergTerms l := by
        rw [BoundingSieve.selbergTerms_apply]
        refine le_mul_of_one_le_right hnu.le (Finset.one_le_prod₀ fun p hp => ?_)
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hlP
        have h0 := s.nu_pos_of_prime p hpp hpd
        have h1' := s.nu_lt_one_of_prime p hpp hpd
        rw [one_le_inv₀ (by linarith)]
        linarith
      have hginv : (s.selbergTerms l)⁻¹ ≤ (s.nu l)⁻¹ := inv_anti₀ hnu hg
      have hmu : ((μ l : ℤ) : ℝ) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact_mod_cast abs_moebius_le_one (n := l)
      have hq : 0 ≤ s.nu l / selU s L ^ 2 := by positivity
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.nu l / selU s L) ^ 2
          ≤ (s.nu l)⁻¹ * ((μ l : ℝ) * s.nu l / selU s L) ^ 2 :=
            mul_le_mul_of_nonneg_right hginv (sq_nonneg _)
        _ = ((μ l : ℤ) : ℝ) ^ 2 * (s.nu l / selU s L ^ 2) := by
            have hnu' : s.nu l ≠ 0 := hnu.ne'
            field_simp
        _ ≤ 1 * (s.nu l / selU s L ^ 2) := mul_le_mul_of_nonneg_right hmu hq
        _ = s.nu l / selU s L ^ 2 := one_mul _
    · rw [ite_eq_right hlL, ite_eq_right hlL]
      simp
  calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selW s L d else 0) ^ 2
      ≤ ∑ l ∈ s.prodPrimes.divisors, if l ∈ L then s.nu l / selU s L ^ 2 else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ l ∈ L, s.nu l / selU s L ^ 2 := by
        rw [← Finset.sum_filter]
        congr 1
        ext l
        simp only [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => h.2, fun h => ⟨⟨hL l h, hP0⟩, h⟩⟩
    _ = 1 / selU s L := by
        rw [← Finset.sum_div]
        change selU s L / selU s L ^ 2 = 1 / selU s L
        field_simp

/-- Trivial bound for the weights: `|w(d)| ≤ 1 / ν(d)`. -/
theorem abs_selW_le {d : ℕ} (hd : d ∣ s.prodPrimes) : |selW s L d| ≤ (s.nu d)⁻¹ := by
  have hU := selU_pos s L hL h1
  have hnu := BoundingSieve.nu_pos_of_dvd_prodPrimes hd
  have hpos : ∀ m ∈ L, 0 ≤ s.nu m := fun m hm =>
    (BoundingSieve.nu_pos_of_dvd_prodPrimes (hL m hm)).le
  have hS0 : 0 ≤ ∑ m ∈ L, if d ∣ m then s.nu m else 0 :=
    Finset.sum_nonneg fun m hm => by
      split_ifs
      · exact hpos m hm
      · exact le_rfl
  have hS1 : (∑ m ∈ L, if d ∣ m then s.nu m else 0) ≤ selU s L :=
    Finset.sum_le_sum fun m hm => by
      split_ifs
      · exact le_rfl
      · exact hpos m hm
  have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have hden : 0 < s.nu d * selU s L := mul_pos hnu hU
  unfold selW
  rw [abs_mul, abs_div, abs_of_pos hden, abs_of_nonneg hS0]
  calc |((μ d : ℤ) : ℝ)| / (s.nu d * selU s L) * ∑ m ∈ L, (if d ∣ m then s.nu m else 0)
      ≤ 1 / (s.nu d * selU s L) * selU s L := by
        apply mul_le_mul _ hS1 hS0 (by positivity)
        exact div_le_div_of_nonneg_right hmu hden.le
    _ = (s.nu d)⁻¹ := by
        have hU' : selU s L ≠ 0 := hU.ne'
        have hnu' : s.nu d ≠ 0 := hnu.ne'
        field_simp

end

theorem selW_eq_zero {d : ℕ} (hd : ∀ m ∈ L, ¬ d ∣ m) : selW s L d = 0 := by
  unfold selW
  rw [Finset.sum_eq_zero (fun m hm => ite_eq_right (hd m hm)), mul_zero]

/-- Error term of a Λ² sieve whose weights live on a finite set `D`. -/
theorem errSum_lambdaSquared_le (w : ℕ → ℝ) (D : Finset ℕ) (Bw Br : ℝ) (hBw : 0 ≤ Bw)
    (hBr : 0 ≤ Br) (hw0 : ∀ d, d ∉ D → w d = 0) (hw : ∀ d ∈ D, |w d| ≤ Bw)
    (hr : ∀ d1 ∈ D, ∀ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| ≤ Br) :
    s.errSum (BoundingSieve.lambdaSquared w) ≤ (D.card : ℝ) ^ 2 * (Bw ^ 2 * Br) := by
  classical
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  -- step 1: expand the absolute value of the Λ² coefficients
  have hA : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
    intro d hd
    have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
      Nat.divisors_subset_of_dvd hP0 (Nat.dvd_of_mem_divisors hd)
    have h1 : |BoundingSieve.lambdaSquared w d| ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
      unfold BoundingSieve.lambdaSquared
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
      split_ifs
      · rw [abs_mul]
      · simp
    have hnn : ∀ d1 d2 : ℕ,
        0 ≤ (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) := by
      intro d1 d2
      split_ifs
      · positivity
      · exact le_rfl
    calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          split_ifs
          · rfl
          · rw [zero_mul]
      _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun d1 _ _ => Finset.sum_nonneg fun d2 _ => hnn d1 d2)
      _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 :=
          Finset.sum_le_sum fun d1 _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d2 _ _ => hnn d1 d2)
  -- step 2: sum over `d` first
  have hB : (∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
      ∑ d2 ∈ s.prodPrimes.divisors,
        if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) ≤
      ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d2 _ => ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  -- step 3: pointwise bound
  have hC : ∀ d1 d2 : ℕ, |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| ≤
      (if d1 ∈ D then (1 : ℝ) else 0) * (if d2 ∈ D then (1 : ℝ) else 0) * (Bw ^ 2 * Br) := by
    intro d1 d2
    by_cases h1 : d1 ∈ D
    · by_cases h2 : d2 ∈ D
      · rw [ite_eq_left h1, ite_eq_left h2, one_mul, one_mul, sq]
        exact mul_le_mul (mul_le_mul (hw d1 h1) (hw d2 h2) (abs_nonneg _) hBw) (hr d1 h1 d2 h2)
          (abs_nonneg _) (mul_nonneg hBw hBw)
      · rw [hw0 d2 h2, ite_eq_right h2]
        simp
    · rw [hw0 d1 h1, ite_eq_right h1]
      simp
  have hcard : ((s.prodPrimes.divisors.filter (· ∈ D)).card : ℝ) ≤ D.card := by
    exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  have hBB : 0 ≤ Bw ^ 2 * Br := by positivity
  calc s.errSum (BoundingSieve.lambdaSquared w)
      = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
          ∑ d2 ∈ s.prodPrimes.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 :=
        Finset.sum_le_sum hA
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := hB
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          (if d1 ∈ D then (1 : ℝ) else 0) * (if d2 ∈ D then (1 : ℝ) else 0) * (Bw ^ 2 * Br) :=
        Finset.sum_le_sum fun d1 _ => Finset.sum_le_sum fun d2 _ => hC d1 d2
    _ = ((s.prodPrimes.divisors.filter (· ∈ D)).card : ℝ) ^ 2 * (Bw ^ 2 * Br) := by
        have hb : (∑ x ∈ s.prodPrimes.divisors, if x ∈ D then (1 : ℝ) else 0) =
            ((s.prodPrimes.divisors.filter (· ∈ D)).card : ℝ) := Finset.sum_boole _ _
        rw [← hb, pow_two (∑ x ∈ s.prodPrimes.divisors, if x ∈ D then (1 : ℝ) else 0),
          Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]
    _ ≤ (D.card : ℝ) ^ 2 * (Bw ^ 2 * Br) := by
        apply mul_le_mul_of_nonneg_right _ hBB
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2

/-- **Selberg's upper bound** with the weights `selW`. -/
theorem selberg_bound (hL : ∀ l ∈ L, l ∣ s.prodPrimes) (h1 : 1 ∈ L) (hX : 0 ≤ s.totalMass)
    (D : Finset ℕ) (Bw Br : ℝ) (hBw : 0 ≤ Bw) (hBr : 0 ≤ Br)
    (hw0 : ∀ d, d ∉ D → selW s L d = 0) (hw : ∀ d ∈ D, |selW s L d| ≤ Bw)
    (hr : ∀ d1 ∈ D, ∀ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| ≤ Br) :
    s.siftedSum ≤ s.totalMass / selU s L + (D.card : ℝ) ^ 2 * (Bw ^ 2 * Br) := by
  have hup := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s)
    (BoundingSieve.lambdaSquared (selW s L))
    (BoundingSieve.upperMoebius_lambdaSquared _ (selW_one s L hL h1))
  have hmain := mainSum_selW_le s L hL h1
  have herr := errSum_lambdaSquared_le s (selW s L) D Bw Br hBw hBr hw0 hw hr
  have h2 : s.totalMass * s.mainSum (BoundingSieve.lambdaSquared (selW s L)) ≤
      s.totalMass / selU s L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hmain hX
  linarith

end Sieve
end Obst2
end HC
