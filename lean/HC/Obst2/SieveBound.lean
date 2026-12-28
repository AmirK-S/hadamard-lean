import HC.Obst2.SieveLocal
import HC.Obst2.SieveWeights

/-!
Theorem 7(a), sieve input, part 3 of 3: the dimension-2 upper sieve bound `UpperSieveTwo`.

Statement: the number of `n ≤ y` such that no prime `3 ≤ r ≤ y^(1/5)` divides `n (n - 1)` is at
most `C y / log² y` for `y ≥ y₀`. Here it is proved with `C = 35840`, `y₀ = 2^32`.

Proof: Selberg's Λ² sieve (`selberg_bound`, file SieveWeights) applied to the sequence `n (n - 1)`,
`1 ≤ n ≤ y`, sifted by the odd primes up to `z = w²`, `w = ⌊y^(1/32)⌋`. The density is
`ν(d) = ρ(d) / d` with `ρ` the local count of file SieveLocal; the remainder is at most `3 d`. For the
main term, `U = ∑_{l ≤ z, l ∣ P} ν(l) = ∑ τ(l) / l ≥ (∑_{a ≤ w odd squarefree} 1/a)² / 2 ≥ log² (w + 1) / 32`.
-/

open Finset

namespace HC
namespace Obst2
namespace Sieve

/-! ### The sieving primes -/

/-- Product of the odd primes up to `z`. -/
def oddPrimorial (z : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, p

theorem oddPrimorial_squarefree (z : ℕ) : Squarefree (oddPrimorial z) := by
  unfold oddPrimorial
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    show IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes hp' hq').mpr hpq
  · exact (Finset.mem_filter.mp hp).2.squarefree

theorem prime_dvd_oddPrimorial {z p : ℕ} (hp : p.Prime) :
    p ∣ oddPrimorial z ↔ 3 ≤ p ∧ p ≤ z := by
  unfold oddPrimorial
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hq' := Finset.mem_filter.mp hq
    have h := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
    rw [h]
    exact Finset.mem_Icc.mp hq'.1
  · rintro ⟨h3, hz⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hz⟩, hp⟩, dvd_rfl⟩

/-- An odd squarefree number up to `z` divides the product of the odd primes up to `z`. -/
theorem dvd_oddPrimorial {z l : ℕ} (hsq : Squarefree l) (hodd : Odd l) (hlz : l ≤ z) :
    l ∣ oddPrimorial z := by
  have key : ∏ p ∈ l.primeFactors, p ∣ oddPrimorial z := by
    unfold oddPrimorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpl := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := hodd.of_dvd_nat hpl
    have h2 := hpp.two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact absurd hpodd (by decide)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, (Nat.le_of_dvd hodd.pos hpl).trans hlz⟩, hpp⟩
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at key

/-! ### The local count on squarefree numbers -/

theorem rho_squarefree {l : ℕ} (hl : Squarefree l) : rho l = l.divisors.card := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    by_cases h1 : l = 1
    · subst h1
      rw [rho_one]
      simp
    · obtain ⟨m, hm⟩ := Nat.minFac_dvd l
      have hp := Nat.minFac_prime h1
      generalize l.minFac = p at hm hp
      subst hm
      have hcop : p.Coprime m := Nat.coprime_of_squarefree_mul hl
      have hm0 : m ≠ 0 := fun h => hl.ne_zero (by rw [h, mul_zero])
      have hlt : m < p * m := by
        have h2 := hp.two_le
        have hmpos := Nat.pos_of_ne_zero hm0
        nlinarith
      rw [rho_mul hp.ne_zero hm0 hcop, hcop.card_divisors_mul, rho_prime hp,
        ih m hlt hl.of_mul_right, hp.divisors, Finset.card_pair hp.one_lt.ne]

/-! ### The sieve for `n (n - 1)` -/

/-- The density `ν(d) = ρ(d) / d`. -/
noncomputable def nuFun : ArithmeticFunction ℝ := ⟨fun d => (rho d : ℝ) / d, by simp⟩

theorem nuFun_apply (d : ℕ) : nuFun d = (rho d : ℝ) / d := rfl

theorem nuFun_mult : nuFun.IsMultiplicative := by
  refine ⟨by rw [nuFun_apply, rho_one]; simp, ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm
    simp
  by_cases hn : n = 0
  · subst hn
    simp
  rw [nuFun_apply, nuFun_apply, nuFun_apply, rho_mul hm hn h]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

/-- The sieve: the numbers `n (n - 1)`, `1 ≤ n ≤ y`, sifted by the odd primes up to `z`. -/
noncomputable def pairSieve (y z : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 y).image (fun n => n * (n - 1))
  prodPrimes := oddPrimorial z
  prodPrimes_squarefree := oddPrimorial_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := y
  nu := nuFun
  nu_mult := nuFun_mult
  nu_pos_of_prime := fun p hp _ => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [nuFun_apply, rho_prime hp]
    positivity
  nu_lt_one_of_prime := fun p hp hdvd => by
    have h3 := ((prime_dvd_oddPrimorial hp).mp hdvd).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [nuFun_apply, rho_prime hp, div_lt_one hp0]
    exact_mod_cast (by omega : 2 < p)

theorem mul_pred_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a * (a - 1) = b * (b - 1)) :
    a = b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel] at h
  rcases Nat.lt_trichotomy a' b' with hlt | heq | hgt
  · exact absurd h (Nat.mul_lt_mul_of_lt_of_le (by omega) hlt.le (by omega)).ne
  · rw [heq]
  · exact absurd h (Nat.mul_lt_mul_of_lt_of_le (by omega) hgt.le (by omega)).ne'

theorem pairSieve_multSum (y z d : ℕ) :
    (pairSieve y z).multSum d =
      (((Finset.Icc 1 y).filter fun n => d ∣ n * (n - 1)).card : ℝ) := by
  show (∑ k ∈ (Finset.Icc 1 y).image (fun n => n * (n - 1)), if d ∣ k then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (fun a ha b hb h =>
    mul_pred_inj (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 h)]
  exact Finset.sum_boole _ _

theorem pairSieve_siftedSum (y z : ℕ) :
    (pairSieve y z).siftedSum =
      (((Finset.Icc 1 y).filter fun n => Nat.Coprime (oddPrimorial z) (n * (n - 1))).card : ℝ) := by
  show (∑ k ∈ (Finset.Icc 1 y).image (fun n => n * (n - 1)),
    if Nat.Coprime (oddPrimorial z) k then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (fun a ha b hb h =>
    mul_pred_inj (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 h)]
  exact Finset.sum_boole _ _

theorem pairSieve_rem_le (y z d : ℕ) (hd : 0 < d) : |(pairSieve y z).rem d| ≤ 3 * d := by
  have h := abs_count_sub_le d y hd
  rw [BoundingSieve.rem, pairSieve_multSum]
  exact h

/-- The support of the weights: divisors of the odd primorial up to `z`. -/
def sieveL (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter (fun l => l ∣ oddPrimorial z)

/-- Selberg's bound for this sieve, with the main term still in the form `y / U`. -/
theorem sifted_le (y z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Icc 1 y).filter fun n => Nat.Coprime (oddPrimorial z) (n * (n - 1))).card : ℝ) ≤
      (y : ℝ) / selU (pairSieve y z) (sieveL z) + 3 * (z : ℝ) ^ 6 := by
  have hL : ∀ l ∈ sieveL z, l ∣ (pairSieve y z).prodPrimes :=
    fun l hl => (Finset.mem_filter.mp hl).2
  have h1 : 1 ∈ sieveL z :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, one_dvd _⟩
  have hLmem : ∀ m ∈ sieveL z, 1 ≤ m ∧ m ≤ z :=
    fun m hm => Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hw0 : ∀ d, d ∉ Finset.Icc 1 z → selW (pairSieve y z) (sieveL z) d = 0 := by
    intro d hd
    apply selW_eq_zero
    intro m hm hdm
    obtain ⟨hm1, hmz⟩ := hLmem m hm
    apply hd
    rw [Finset.mem_Icc]
    have hdle := Nat.le_of_dvd (by omega) hdm
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    omega
  have hw : ∀ d ∈ Finset.Icc 1 z, |selW (pairSieve y z) (sieveL z) d| ≤ (z : ℝ) := by
    intro d hd
    obtain ⟨hd1, hdz⟩ := Finset.mem_Icc.mp hd
    by_cases hdP : d ∣ oddPrimorial z
    · have h := abs_selW_le (pairSieve y z) (sieveL z) hL h1 (d := d) hdP
      have hρ : 1 ≤ rho d := rho_pos (by omega)
      have hnu : ((pairSieve y z).nu d)⁻¹ ≤ (z : ℝ) := by
        show ((rho d : ℝ) / d)⁻¹ ≤ (z : ℝ)
        rw [inv_div]
        have hρ' : (1 : ℝ) ≤ rho d := by exact_mod_cast hρ
        have hd' : (d : ℝ) ≤ z := by exact_mod_cast hdz
        calc (d : ℝ) / rho d ≤ d / 1 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg d) one_pos hρ'
          _ = d := div_one _
          _ ≤ z := hd'
      exact h.trans hnu
    · rw [selW_eq_zero (pairSieve y z) (sieveL z) (fun m hm hdm => hdP (hdm.trans (hL m hm))),
        abs_zero]
      exact hz0
  have hr : ∀ d1 ∈ Finset.Icc 1 z, ∀ d2 ∈ Finset.Icc 1 z,
      |(pairSieve y z).rem (Nat.lcm d1 d2)| ≤ 3 * (z : ℝ) ^ 2 := by
    intro d1 hd1 d2 hd2
    obtain ⟨h11, h1z⟩ := Finset.mem_Icc.mp hd1
    obtain ⟨h21, h2z⟩ := Finset.mem_Icc.mp hd2
    have hpos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos (by omega) (by omega)
    have hle : Nat.lcm d1 d2 ≤ z * z :=
      (show d1 * d2 / Nat.gcd d1 d2 ≤ d1 * d2 from Nat.div_le_self _ _).trans
        (Nat.mul_le_mul h1z h2z)
    have hle' : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hle
    exact (pairSieve_rem_le y z _ hpos).trans (by linarith)
  have h := selberg_bound (pairSieve y z) (sieveL z) hL h1 (Nat.cast_nonneg y) (Finset.Icc 1 z)
    (z : ℝ) (3 * (z : ℝ) ^ 2) hz0 (by positivity) hw0 hw hr
  rw [pairSieve_siftedSum] at h
  have hc : ((Finset.Icc 1 z).card : ℝ) = z := by simp
  have e : (z : ℝ) ^ 2 * ((z : ℝ) ^ 2 * (3 * (z : ℝ) ^ 2)) = 3 * (z : ℝ) ^ 6 := by ring
  rw [hc, e] at h
  exact h

/-! ### The lower bound for `U` -/

open Classical in
/-- Odd squarefree numbers up to `w`. -/
noncomputable def sqfOdd (w : ℕ) : Finset ℕ :=
  (Finset.Icc 1 w).filter (fun a => Odd a ∧ Squarefree a)

theorem mem_sqfOdd {w a : ℕ} : a ∈ sqfOdd w ↔ (1 ≤ a ∧ a ≤ w) ∧ Odd a ∧ Squarefree a := by
  unfold sqfOdd
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem sum_inv_sq_le_two (w : ℕ) : ∑ g ∈ Finset.Icc 1 w, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have h1 : ∑ g ∈ Finset.Ioc 1 w, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 := by
      have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := w) one_ne_zero hw
      have h0 : (0 : ℝ) ≤ ((w : ℝ))⁻¹ := by positivity
      simp only [one_div]
      simp only [Nat.cast_one, inv_one] at h
      linarith
    have hI : Finset.Icc 1 w = insert 1 (Finset.Ioc 1 w) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have e : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [hI, Finset.sum_insert (by simp), e]
    linarith

theorem log_le_sum (w : ℕ) : Real.log ((w : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 w, (1 : ℝ) / n := by
  have h := log_add_one_le_harmonic w
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-- The harmonic sum is at most twice its odd part. -/
theorem harmonic_le_two_odd (w : ℕ) :
    (∑ n ∈ Finset.Icc 1 w, (1 : ℝ) / n) + (if Odd w then (1 : ℝ) / ((w : ℝ) + 1) else 0) ≤
      2 * ∑ n ∈ Finset.Icc 1 w, (if Odd n then (1 : ℝ) / n else 0) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    by_cases hw : Odd w
    · have hw1 : ¬ Odd (w + 1) := by
        rw [Nat.not_odd_iff_even]
        exact hw.add_one
      rw [ite_eq_left hw] at ih
      rw [ite_eq_right hw1, ite_eq_right hw1]
      push_cast
      linarith
    · have hw1 : Odd (w + 1) := by
        rw [Nat.not_odd_iff_even] at hw
        exact hw.add_one
      rw [ite_eq_right hw] at ih
      rw [ite_eq_left hw1, ite_eq_left hw1]
      push_cast
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      have h2 : (1 : ℝ) / ((w : ℝ) + 1 + 1) ≤ 1 / ((w : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith

/-- Every odd `n` is `b² a` with `a` odd squarefree. -/
theorem odd_sum_le (w : ℕ) :
    (∑ n ∈ Finset.Icc 1 w, if Odd n then (1 : ℝ) / n else 0) ≤
      2 * ∑ a ∈ sqfOdd w, (1 : ℝ) / a := by
  classical
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 w).filter (fun n => Odd n) ⊆
      ((Finset.Icc 1 w) ×ˢ sqfOdd w).image (fun q : ℕ × ℕ => q.1 ^ 2 * q.2) := by
    intro n hn
    obtain ⟨hnI, hodd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnw⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨b, a, hab, hsq⟩ := exists_sq_mul_squarefree n
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hab
      omega
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hab
      omega
    have hbn : b ≤ n := by
      rw [← hab]
      calc b ≤ b * b := Nat.le_mul_self b
        _ = b ^ 2 := (sq b).symm
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0)
    have han : a ≤ n := by
      rw [← hab]
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hb0) 2)
    have haodd : Odd a := hodd.of_dvd_nat ⟨b ^ 2, by rw [← hab, mul_comm]⟩
    rw [Finset.mem_image]
    refine ⟨(b, a), ?_, hab⟩
    rw [Finset.mem_product, Finset.mem_Icc, mem_sqfOdd]
    exact ⟨⟨Nat.pos_of_ne_zero hb0, hbn.trans hnw⟩,
      ⟨Nat.pos_of_ne_zero ha0, han.trans hnw⟩, haodd, hsq⟩
  calc ∑ n ∈ (Finset.Icc 1 w).filter (fun n => Odd n), (1 : ℝ) / n
      ≤ ∑ n ∈ ((Finset.Icc 1 w) ×ˢ sqfOdd w).image (fun q : ℕ × ℕ => q.1 ^ 2 * q.2),
          (1 : ℝ) / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ ∑ q ∈ (Finset.Icc 1 w) ×ˢ sqfOdd w, (1 : ℝ) / ((q.1 ^ 2 * q.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun n _ => by positivity)
    _ = (∑ b ∈ Finset.Icc 1 w, (1 : ℝ) / (b : ℝ) ^ 2) * ∑ a ∈ sqfOdd w, (1 : ℝ) / a := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        show (1 : ℝ) / ((b ^ 2 * a : ℕ) : ℝ) = 1 / (b : ℝ) ^ 2 * (1 / a)
        push_cast
        rw [div_mul_div_comm, one_mul]
    _ ≤ 2 * ∑ a ∈ sqfOdd w, (1 : ℝ) / a :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_le_two w)
          (Finset.sum_nonneg fun a _ => by positivity)

/-- Rebuild a pair `(a, b)` from `(gcd, (a' b', a'))`. -/
def unfoldPair (q : ℕ × (Σ _ : ℕ, ℕ)) : ℕ × ℕ := (q.1 * q.2.2, q.1 * (q.2.1 / q.2.2))

/-- Pairs of odd squarefree numbers, split by their gcd. -/
theorem sq_sum_le (w z : ℕ) (hwz : w * w ≤ z) :
    (∑ a ∈ sqfOdd w, (1 : ℝ) / a) ^ 2 ≤ 2 * ∑ l ∈ sieveL z, (l.divisors.card : ℝ) / l := by
  classical
  have hsub : sqfOdd w ×ˢ sqfOdd w ⊆
      ((Finset.Icc 1 w) ×ˢ ((sieveL z).sigma fun l => l.divisors)).image unfoldPair := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, mem_sqfOdd, mem_sqfOdd] at hab
    obtain ⟨⟨⟨ha1, haw⟩, haodd, hasq⟩, ⟨hb1, hbw⟩, hbodd, hbsq⟩ := hab
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have ha' : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha1 hga) hg
    have hb' : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb1 hgb) hg
    have hcop : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
      Nat.coprime_div_gcd_div_gcd hg
    have hda : a / Nat.gcd a b ∣ a := Nat.div_dvd_of_dvd hga
    have hdb : b / Nat.gcd a b ∣ b := Nat.div_dvd_of_dvd hgb
    have hsq : Squarefree (a / Nat.gcd a b * (b / Nat.gcd a b)) :=
      Nat.squarefree_mul_iff.mpr
        ⟨hcop, Squarefree.squarefree_of_dvd hda hasq, Squarefree.squarefree_of_dvd hdb hbsq⟩
    have hodd : Odd (a / Nat.gcd a b * (b / Nat.gcd a b)) :=
      Nat.odd_mul.mpr ⟨haodd.of_dvd_nat hda, hbodd.of_dvd_nat hdb⟩
    have hle : a / Nat.gcd a b * (b / Nat.gcd a b) ≤ z :=
      (Nat.mul_le_mul ((Nat.div_le_self _ _).trans haw) ((Nat.div_le_self _ _).trans hbw)).trans
        hwz
    rw [Finset.mem_image]
    refine ⟨(Nat.gcd a b, ⟨a / Nat.gcd a b * (b / Nat.gcd a b), a / Nat.gcd a b⟩), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma]
      refine ⟨⟨hg, (Nat.le_of_dvd ha1 hga).trans haw⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha' hb', hle⟩, dvd_oddPrimorial hsq hodd hle⟩
      · exact Nat.mem_divisors.mpr ⟨Dvd.intro _ rfl, (Nat.mul_pos ha' hb').ne'⟩
    · show (Nat.gcd a b * (a / Nat.gcd a b),
        Nat.gcd a b * (a / Nat.gcd a b * (b / Nat.gcd a b) / (a / Nat.gcd a b))) = (a, b)
      rw [Nat.mul_div_cancel_left _ ha', Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have hf0 : ∀ p : ℕ × ℕ, (0 : ℝ) ≤ 1 / ((p.1 : ℝ) * p.2) := fun p => by positivity
  calc (∑ a ∈ sqfOdd w, (1 : ℝ) / a) ^ 2
      = ∑ p ∈ sqfOdd w ×ˢ sqfOdd w, 1 / ((p.1 : ℝ) * p.2) := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        show (1 : ℝ) / a * (1 / b) = 1 / ((a : ℝ) * b)
        rw [div_mul_div_comm, one_mul]
    _ ≤ ∑ p ∈ ((Finset.Icc 1 w) ×ˢ ((sieveL z).sigma fun l => l.divisors)).image unfoldPair,
          1 / ((p.1 : ℝ) * p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p)
    _ ≤ ∑ q ∈ (Finset.Icc 1 w) ×ˢ ((sieveL z).sigma fun l => l.divisors),
          1 / (((unfoldPair q).1 : ℝ) * (unfoldPair q).2) :=
        Finset.sum_image_le_of_nonneg (fun p _ => hf0 p)
    _ = (∑ g ∈ Finset.Icc 1 w, (1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ l ∈ sieveL z, (l.divisors.card : ℝ) / l := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hterm : ∀ e ∈ l.divisors,
            (1 : ℝ) / (((unfoldPair (g, ⟨l, e⟩)).1 : ℝ) * (unfoldPair (g, ⟨l, e⟩)).2) =
              1 / (g : ℝ) ^ 2 * (1 / l) := by
          intro e he
          have hel : e ∣ l := Nat.dvd_of_mem_divisors he
          have hnat : (g * e) * (g * (l / e)) = g ^ 2 * l := by
            calc (g * e) * (g * (l / e)) = g ^ 2 * (e * (l / e)) := by ring
              _ = g ^ 2 * l := by rw [Nat.mul_div_cancel' hel]
          have hreal : ((g * e : ℕ) : ℝ) * ((g * (l / e) : ℕ) : ℝ) = (g : ℝ) ^ 2 * l := by
            exact_mod_cast hnat
          show (1 : ℝ) / (((g * e : ℕ) : ℝ) * ((g * (l / e) : ℕ) : ℝ)) = _
          rw [hreal, div_mul_div_comm, one_mul]
        refine (Finset.sum_congr rfl hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * ∑ l ∈ sieveL z, (l.divisors.card : ℝ) / l :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_le_two w)
          (Finset.sum_nonneg fun l _ => by positivity)

/-- `U ≥ log² (w + 1) / 32` as soon as `w² ≤ z`. -/
theorem selU_lower (y w z : ℕ) (hwz : w * w ≤ z) :
    Real.log ((w : ℝ) + 1) ^ 2 / 32 ≤ selU (pairSieve y z) (sieveL z) := by
  have hU : selU (pairSieve y z) (sieveL z) = ∑ l ∈ sieveL z, (l.divisors.card : ℝ) / l := by
    unfold selU
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlP := (Finset.mem_filter.mp hl).2
    show (rho l : ℝ) / l = _
    rw [rho_squarefree (Squarefree.squarefree_of_dvd hlP (oddPrimorial_squarefree z))]
  rw [hU]
  have h1 := log_le_sum w
  have h2 := harmonic_le_two_odd w
  have h3 := odd_sum_le w
  have h4 := sq_sum_le w z hwz
  have hite : (0 : ℝ) ≤ if Odd w then (1 : ℝ) / ((w : ℝ) + 1) else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hlog0 : 0 ≤ Real.log ((w : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hT4 : Real.log ((w : ℝ) + 1) ≤ 4 * ∑ a ∈ sqfOdd w, (1 : ℝ) / a := by linarith
  have hsq := mul_self_le_mul_self hlog0 hT4
  nlinarith

/-! ### Assembly -/

theorem card_subtype_le {P : ℕ → Prop} (T : Finset ℕ) (h : ∀ p, P p → p ∈ T) :
    Nat.card {p : ℕ // P p} ≤ T.card := by
  have h1 : Nat.card {p : ℕ // P p} ≤ Nat.card T :=
    Nat.card_le_card_of_injective (fun a => (⟨a.1, h a.1 a.2⟩ : T))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  simpa using h1

/-- An integer `2^k`-th root. -/
theorem exists_root (k n : ℕ) : ∃ w : ℕ, w ^ (2 ^ k) ≤ n ∧ n < (w + 1) ^ (2 ^ k) := by
  induction k with
  | zero => exact ⟨n, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨v, hv1, hv2⟩ := ih
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    refine ⟨Nat.sqrt v, ?_, ?_⟩
    · calc Nat.sqrt v ^ (2 ^ (k + 1)) = (Nat.sqrt v ^ 2) ^ (2 ^ k) := by rw [e, pow_mul]
        _ ≤ v ^ (2 ^ k) := Nat.pow_le_pow_left (Nat.sqrt_le' v) _
        _ ≤ n := hv1
    · calc n < (v + 1) ^ (2 ^ k) := hv2
        _ ≤ ((Nat.sqrt v + 1) ^ 2) ^ (2 ^ k) :=
            Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' v)) _
        _ = (Nat.sqrt v + 1) ^ (2 ^ (k + 1)) := by rw [e, pow_mul]

/-- The real arithmetic of the last step. -/
theorem final_arith (y w z U Lw Ly c : ℝ) (hz : z = w ^ 2) (hw1 : 1 ≤ w) (hw32 : w ^ 32 ≤ y)
    (hU : Lw ^ 2 / 32 ≤ U) (hLy : Ly ≤ 32 * Lw) (hLw : Lw ≤ w) (hLy0 : 0 < Ly)
    (hc : c ≤ y / U + 3 * z ^ 6) : c ≤ 35840 * y / Ly ^ 2 := by
  have hLw0 : 0 < Lw := by linarith
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hy0 : 0 < y := lt_of_lt_of_le one_pos ((one_le_pow₀ hw1).trans hw32)
  have hLy2 : Ly ^ 2 ≤ 1024 * Lw ^ 2 := by
    have h := mul_self_le_mul_self hLy0.le hLy
    nlinarith
  have hLw2 : Lw ^ 2 ≤ w ^ 2 := by
    have h := mul_self_le_mul_self hLw0.le hLw
    nlinarith
  have hLyU : Ly ^ 2 ≤ 32768 * U := by linarith
  have hmain : y / U ≤ 32768 * y / Ly ^ 2 := by
    rw [div_le_div_iff₀ hUpos (by positivity)]
    have h := mul_le_mul_of_nonneg_left hLyU hy0.le
    linarith
  have herr : 3 * z ^ 6 ≤ 3072 * y / Ly ^ 2 := by
    rw [le_div_iff₀ (by positivity), hz]
    have hw14 : w ^ 14 ≤ w ^ 32 := pow_le_pow_right₀ hw1 (by norm_num)
    have hw12 : (0 : ℝ) ≤ 3 * (w ^ 2) ^ 6 := by positivity
    calc 3 * (w ^ 2) ^ 6 * Ly ^ 2 ≤ 3 * (w ^ 2) ^ 6 * (1024 * w ^ 2) :=
          mul_le_mul_of_nonneg_left (hLy2.trans (by linarith)) hw12
      _ = 3072 * w ^ 14 := by ring
      _ ≤ 3072 * y := by linarith
  calc c ≤ y / U + 3 * z ^ 6 := hc
    _ ≤ 32768 * y / Ly ^ 2 + 3072 * y / Ly ^ 2 := add_le_add hmain herr
    _ = 35840 * y / Ly ^ 2 := by ring

theorem upperSieveTwo_aux (y : ℕ) (hy : 2 ^ 32 ≤ y) :
    (Nat.card {n : ℕ // n ≤ y ∧ ∀ r : ℕ, r.Prime → 3 ≤ r →
      (r : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) → ¬ r ∣ n ∧ ¬ r ∣ n - 1} : ℝ) ≤
      35840 * y / Real.log y ^ 2 := by
  obtain ⟨w, hw1, hw2⟩ := exists_root 5 y
  norm_num at hw1 hw2
  have hw : 2 ≤ w := by
    by_contra h
    have hw' : w + 1 ≤ 2 := by omega
    have h3 : (w + 1) ^ 32 ≤ 2 ^ 32 := Nat.pow_le_pow_left hw' 32
    exact absurd (lt_of_lt_of_le hw2 (h3.trans hy)) (lt_irrefl _)
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = w * w := ⟨_, rfl⟩
  have hz3 : 3 ≤ z := by
    rw [hz]
    nlinarith
  have hz5 : z ^ 5 ≤ y := by
    calc z ^ 5 = w ^ 10 := by rw [hz]; ring
      _ ≤ w ^ 32 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ y := hw1
  have hy1 : 1 < y := lt_of_lt_of_le (by norm_num) hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hrz : ∀ r : ℕ, r ≤ z → (r : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) := by
    intro r hr
    have h5 : ((r : ℝ)) ^ (5 : ℕ) ≤ y := by
      exact_mod_cast (Nat.pow_le_pow_left hr 5).trans hz5
    calc (r : ℝ) = ((r : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r)]
          norm_num
      _ ≤ (y : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have hcard : Nat.card {n : ℕ // n ≤ y ∧ ∀ r : ℕ, r.Prime → 3 ≤ r →
      (r : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) → ¬ r ∣ n ∧ ¬ r ∣ n - 1} ≤
      ((Finset.Icc 1 y).filter fun n => Nat.Coprime (oddPrimorial z) (n * (n - 1))).card := by
    apply card_subtype_le
    rintro n ⟨hny, hn⟩
    have h3 := hn 3 Nat.prime_three le_rfl (hrz 3 hz3)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (dvd_zero 3) h3.1
      · exact h
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn1, hny⟩, Nat.coprime_of_dvd fun k hk hkP hkn => ?_⟩
    obtain ⟨hk3, hkz⟩ := (prime_dvd_oddPrimorial hk).mp hkP
    obtain ⟨h1, h2⟩ := hn k hk hk3 (hrz k hkz)
    rcases (Nat.Prime.dvd_mul hk).mp hkn with h | h
    · exact h1 h
    · exact h2 h
  have hsift := sifted_le y z (by omega)
  have hUlow := selU_lower y w z hz.ge
  have hw0 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hylt : (y : ℝ) ≤ ((w : ℝ) + 1) ^ 32 := by exact_mod_cast hw2.le
  have hlogy : Real.log y ≤ 32 * Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log hy0 hylt
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hlogy0 : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy1)
  have hlogw : Real.log ((w : ℝ) + 1) ≤ w := by
    have h := Real.log_le_sub_one_of_pos hw0
    linarith
  have hzw : (z : ℝ) = (w : ℝ) ^ 2 := by
    rw [hz]
    push_cast
    ring
  have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hw32 : (w : ℝ) ^ 32 ≤ y := by exact_mod_cast hw1
  have hfinal : (Nat.card {n : ℕ // n ≤ y ∧ ∀ r : ℕ, r.Prime → 3 ≤ r →
      (r : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) → ¬ r ∣ n ∧ ¬ r ∣ n - 1} : ℝ) ≤
      (((Finset.Icc 1 y).filter fun n => Nat.Coprime (oddPrimorial z) (n * (n - 1))).card : ℝ) := by
    exact_mod_cast hcard
  exact final_arith (y : ℝ) (w : ℝ) (z : ℝ) _ _ _ _ hzw hw1' hw32 hUlow hlogy hlogw hlogy0
    (hfinal.trans hsift)

end Sieve

/-- The dimension-2 upper-bound sieve used for Theorem 7(a): the number of `n ≤ y` such that neither
`n` nor `n - 1` has a prime factor in `[3, y^(1/5)]` is `≪ y / log² y` (two residue classes removed
for each odd prime up to `y^(1/5)`). The text of the definition follows that description. The bound is
proved below (`upperSieveTwo`).


Type traps: `n - 1` is Nat subtraction, so `n = 0` and `n = 1` are removed as soon as `3 ≤ y^(1/5)`
(`r ∣ 0`); below `y = 243` the condition is empty and the set is `{0, …, y}`: harmless, the bound is
asked only for `y ≥ y₀`. -/
def UpperSieveTwo : Prop :=
  ∃ C : ℝ, ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
    (Nat.card {n : ℕ // n ≤ y ∧ ∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) →
      ¬ r ∣ n ∧ ¬ r ∣ n - 1} : ℝ) ≤ C * y / Real.log y ^ 2

/-- The dimension-2 upper sieve bound holds, with `C = 35840` and `y₀ = 2^32`. -/
theorem upperSieveTwo : UpperSieveTwo :=
  ⟨35840, 2 ^ 32, fun y hy => Sieve.upperSieveTwo_aux y hy⟩

end Obst2
end HC
