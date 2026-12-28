/-
Layer E: the definition of fully obstructed primes, Theorem 5 and two tables.
Theorem 5(c) and its bullets use the odd case of Theorem 4(iii), hence the three-square theorem: they
take `hT : ThreeSquares` (see ExactTest.lean). Theorem 5(a), (b) do not.





-/
import HC.Obst2.ExactTest

open Finset

namespace HC
namespace Obst2

/-- `p` is fully obstructed (FO): an odd prime such that `p - 1` has an odd
prime factor and no odd `h > 1` dividing `p - 1` passes. (`p - 1` is Nat subtraction; `p ≥ 3` here.) -/
def FullyObstructed (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ p - 1) ∧
    ∀ h, 1 < h → Odd h → h ∣ p - 1 → ¬ Passes p h

/-- An odd `h > 1` has an odd prime factor. -/
theorem exists_odd_prime_dvd {h : ℕ} (h1 : 1 < h) (ho : Odd h) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ h := by
  obtain ⟨q, hq, hqh⟩ := Nat.exists_prime_and_dvd (by omega : h ≠ 1)
  refine ⟨q, hq, ?_, hqh⟩
  rintro rfl
  obtain ⟨k, hk⟩ := ho
  omega

/-- It is enough to test the odd primes dividing `p - 1`.
 -/
theorem fo_iff_primes (p : ℕ) : FullyObstructed p ↔
    p.Prime ∧ p ≠ 2 ∧ (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ p - 1) ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p - 1 → ¬ Passes p q := by
  constructor
  · rintro ⟨hp, h2, hex, hall⟩
    exact ⟨hp, h2, hex, fun q hq hq2 hd => hall q hq.one_lt (hq.odd_of_ne_two hq2) hd⟩
  · rintro ⟨hp, h2, hex, hall⟩
    refine ⟨hp, h2, hex, fun h h1 ho hd hpass => ?_⟩
    obtain ⟨q, hq, hq2, hqh⟩ := exists_odd_prime_dvd h1 ho
    exact hall q hq hq2 (hqh.trans hd) (passes_mono hqh hpass)

/-! ### Decidable checker -/

/-- Trial-division primality, structural (`List.range`), kernel friendly (no `Nat.minFac`). -/
def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2) || p % d != 0

/-- Correctness of `primeB`. -/
theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine and_congr_right fun _ => ⟨fun h m h2 hmp hd => ?_, fun h d hdp => ?_⟩
  · rcases h m hmp with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)
  · by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr fun h0 => h d (by omega) hdp (Nat.dvd_of_mod_eq_zero h0)

/-- Odd divisors `h > 1` of `p - 1` (all lie below `p`). -/
def oddDivs (p : ℕ) : List ℕ :=
  (List.range p).filter fun h => decide (1 < h) && h % 2 == 1 && (p - 1) % h == 0

/-- Membership in `oddDivs p`, for `p ≥ 2`. -/
theorem mem_oddDivs {p h : ℕ} (hp : 2 ≤ p) : h ∈ oddDivs p ↔ 1 < h ∧ Odd h ∧ h ∣ p - 1 := by
  simp only [oddDivs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Nat.odd_iff]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, Nat.dvd_of_mod_eq_zero h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := Nat.le_of_dvd (by omega) h3
    exact ⟨by omega, ⟨h1, h2⟩, Nat.mod_eq_zero_of_dvd h3⟩

/-- FO checker: prime, odd, some odd divisor `> 1`, and none of them passes (`passesB`). -/
def foB (p : ℕ) : Bool :=
  primeB p && p != 2 && !(oddDivs p).isEmpty && (oddDivs p).all fun h => !passesB p h

/-- `foB` decides `FullyObstructed` (no three-square theorem: it tests every odd divisor
by brute force). -/
theorem foB_iff (p : ℕ) : foB p = true ↔ FullyObstructed p := by
  have key : foB p = true ↔ p.Prime ∧ p ≠ 2 ∧ oddDivs p ≠ [] ∧
      ∀ h ∈ oddDivs p, passesB p h = false := by
    simp only [foB, Bool.and_eq_true, primeB_iff, bne_iff_ne, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, and_assoc, ne_eq]
  rw [key]
  unfold FullyObstructed
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  have hmem : ∀ h, h ∈ oddDivs p ↔ _ := fun h => mem_oddDivs (h := h) hp.two_le
  refine and_congr ?_ ?_
  · constructor
    · intro hne
      obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨h1, ho, hd⟩ := (hmem h).mp hh
      obtain ⟨q, hq, hq2, hqh⟩ := exists_odd_prime_dvd h1 ho
      exact ⟨q, hq, hq2, hqh.trans hd⟩
    · rintro ⟨q, hq, hq2, hd⟩
      exact List.ne_nil_of_mem ((hmem q).mpr ⟨hq.one_lt, hq.odd_of_ne_two hq2, hd⟩)
  · constructor
    · intro hall h h1 ho hd hpass
      have h' := hall h ((hmem h).mpr ⟨h1, ho, hd⟩)
      rw [(passesB_iff (by omega)).mpr hpass] at h'
      exact Bool.noConfusion h'
    · intro hall h hh
      obtain ⟨h1, ho, hd⟩ := (hmem h).mp hh
      rw [← Bool.not_eq_true]
      exact fun hb => hall h h1 ho hd ((passesB_iff (by omega)).mp hb)

/-- Largest odd divisor `h > 1` of `p - 1` that passes, `0` if none (Table 2, fourth column). -/
def largestPassing (p : ℕ) : ℕ := ((oddDivs p).filter (passesB p)).foldr max 0

/-- `foldr max 0` is `0` or an element of the list. -/
theorem foldr_max_mem (l : List ℕ) : l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rw [List.foldr_cons]
    rcases le_total a (t.foldr max 0) with h | h
    · rw [max_eq_right h]
      exact ih.imp id (List.mem_cons_of_mem a)
    · rw [max_eq_left h]
      exact Or.inr List.mem_cons_self

/-- `foldr max 0` bounds every element of the list. -/
theorem le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a t ih =>
    intro x hx
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih x hx).trans (le_max_right _ _)

/-- Meaning of `largestPassing`, for `p` prime: every passing odd divisor `> 1`
of `p - 1` is at most it, and it passes if it is not `0`.
The hypothesis `hp : p.Prime` is needed. Without it the statement is false at
`p = 1`: `p - 1 = 0` is divisible by `3`, `Passes 1 3` holds with `a = (1, 1, 1, 1)`, but
`oddDivs 1 = []` gives `largestPassing 1 = 0`. "h passes for p" is meant only for `p` an odd
prime (Section 5) and uses this column only for primes (Table 2). At `p = 2` there is no odd `h > 1`
dividing `p - 1 = 1`, so the statement holds trivially. (`2 ≤ p` would be enough for the proof:
then every divisor of `p - 1` lies below `p`, so `oddDivs p` lists them all.) -/
theorem largestPassing_spec (p : ℕ) (hp : p.Prime) :
    (largestPassing p = 0 ∨ (1 < largestPassing p ∧ Odd (largestPassing p) ∧
      largestPassing p ∣ p - 1 ∧ Passes p (largestPassing p))) ∧
    ∀ h, 1 < h → Odd h → h ∣ p - 1 → Passes p h → h ≤ largestPassing p := by
  have hmem : ∀ h, h ∈ (oddDivs p).filter (passesB p) ↔
      (1 < h ∧ Odd h ∧ h ∣ p - 1) ∧ passesB p h = true := fun h => by
    rw [List.mem_filter, mem_oddDivs hp.two_le]
  constructor
  · rcases foldr_max_mem ((oddDivs p).filter (passesB p)) with h0 | h0
    · exact Or.inl h0
    · obtain ⟨⟨h1, ho, hd⟩, hb⟩ := (hmem _).mp h0
      exact Or.inr ⟨h1, ho, hd, (passesB_iff (Nat.lt_of_succ_lt h1)).mp hb⟩
  · intro h h1 ho hd hpass
    exact le_foldr_max _ h ((hmem h).mpr ⟨⟨h1, ho, hd⟩, (passesB_iff (by omega)).mpr hpass⟩)

/-! ### Theorem 5 -/

/-- For `q ≥ 1`, `k (qk + 1)` is `0` (at `k = 0`) or at least `q - 1`. -/
theorem term_zero_or_ge {q : ℤ} (hq : 1 ≤ q) (k : ℤ) :
    k * (q * k + 1) = 0 ∨ q - 1 ≤ k * (q * k + 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · right
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q - 1) (by nlinarith : (0 : ℤ) ≤ k ^ 2 - 1),
      mul_nonneg (by omega : (0 : ℤ) ≤ -k) (by omega : (0 : ℤ) ≤ -k - 1)]
  · left; ring
  · right
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q) (by nlinarith : (0 : ℤ) ≤ k ^ 2 - 1)]

/-- `p` prime, `q` an odd prime, `p = q m + 1`, `p ≤ q² - q`: `q` does not pass.

-/
theorem not_passes_of_le {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : p = q * m + 1) (hle : p ≤ q ^ 2 - q) : ¬ Passes p q := by
  intro hpass
  obtain ⟨k, hk⟩ := (passes_iff_k hq.pos hm).mp hpass
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hm; exact absurd hm hp.one_lt.ne'
    · exact h0
  have hle' : p + q ≤ q ^ 2 := by
    have : q ≤ q ^ 2 := by nlinarith
    omega
  have hlt : m + 1 < q := by
    by_contra hcon
    have h1 : q * q ≤ q * (m + 1) := Nat.mul_le_mul_left q (by omega)
    nlinarith
  rw [Fin.sum_univ_four] at hk
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.pos
  have hm1' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hlt' : (m : ℤ) + 1 < q := by exact_mod_cast hlt
  rcases term_zero_or_ge hq1 (k 0) with h0 | h0 <;>
  rcases term_zero_or_ge hq1 (k 1) with h1 | h1 <;>
  rcases term_zero_or_ge hq1 (k 2) with h2 | h2 <;>
  rcases term_zero_or_ge hq1 (k 3) with h3 | h3 <;>
  linarith

/-- `p = 2ᵉ q + 1` prime, `q` an odd prime, `q ≥ 2ᵉ + 2`: `p` is FO.
 -/
theorem fo_of_two_pow_mul {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpe : p = 2 ^ e * q + 1) (hge : 2 ^ e + 2 ≤ q) : FullyObstructed p := by
  have hsub : p - 1 = 2 ^ e * q := by omega
  refine (fo_iff_primes p).mpr ⟨hp, ?_, ⟨q, hq, hq2, ?_⟩, fun r hr hr2 hrd => ?_⟩
  · have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h2 : 1 * q ≤ 2 ^ e * q := Nat.mul_le_mul_right q h1
    omega
  · rw [hsub]; exact dvd_mul_left _ _
  · rw [hsub] at hrd
    have hrq : r = q := by
      rcases hr.dvd_mul.mp hrd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
      · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    subst hrq
    refine not_passes_of_le hp hq hq2 (m := 2 ^ e) (by rw [hpe, Nat.mul_comm]) ?_
    have h1 : (2 ^ e + 2) * r ≤ r * r := Nat.mul_le_mul_right r hge
    have h2 := hq.pos
    have h3 : p + r ≤ r ^ 2 := by nlinarith
    omega

/-- Safe primes `p = 2q + 1 ≥ 11` are FO. -/
theorem fo_safe {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p = 2 * q + 1) (h11 : 11 ≤ p) :
    FullyObstructed p := by
  exact fo_of_two_pow_mul (e := 1) hp hq (by omega) (by omega) (by omega)

/-- `q` an odd prime dividing `p - 1`, `q² + 2 < 2√p` (written `(q² + 2)² < 4p`, the
same condition for positive numbers): `q` passes. Needs the three-square theorem (odd case of Theorem 4(iii)).
 -/
theorem passes_of_small (hT : ThreeSquares) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ p - 1) (hsmall : (q ^ 2 + 2) ^ 2 < 4 * p) : Passes p q := by
  obtain ⟨m, hm⟩ := hdvd
  have hpos := hp.pos
  have hpm : p = q * m + 1 := by omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : q ∣ 1 := ⟨m, by omega⟩
    have := Nat.le_of_dvd one_pos h1
    omega
  have hmeven : Even m := by
    have hpo : Odd p := hp.odd_of_ne_two hp2
    have h1 : Even (q * m) := by
      rw [hpm] at hpo
      by_contra hcon
      exact (Nat.not_even_iff_odd.mpr hpo) ((Nat.not_even_iff_odd.mp hcon).add_one)
    rcases Nat.even_mul.mp h1 with h | h
    · exact absurd h (Nat.not_even_iff_odd.mpr hqodd)
    · exact h
  have hdiv := Nat.div_add_mod m (2 * q)
  have hmod : m % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
  generalize m / (2 * q) = j at hdiv
  generalize m % (2 * q) = r at hdiv hmod
  have hdivZ : 2 * (q : ℤ) * j + r = m := by exact_mod_cast hdiv
  have hmodZ : (r : ℤ) < 2 * q := by exact_mod_cast hmod
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hsZ : ((q : ℤ) ^ 2 + 2) ^ 2 < 4 * (q * m + 1) := by
    rw [hpm] at hsmall; exact_mod_cast hsmall
  -- `4 q N > q³`, hence `4 N > q²`
  have hN : (q : ℤ) ^ 2 < 4 * (2 * j + 1) := by
    have h1 : (q : ℤ) * (q ^ 3 + 4 * q) < q * (4 * m) := by nlinarith
    have h2 : (q : ℤ) ^ 3 + 4 * q < 4 * m := lt_of_mul_lt_mul_left h1 (by linarith)
    have h3 : (q : ℤ) * q ^ 2 < q * (4 * (2 * j + 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 (by linarith)
  refine NS_imp_passes hT hp hp2 hqodd hq.one_lt hpm (N := 2 * j + 1) (S := r - q)
    ⟨by linarith, by linarith, Or.inl ⟨?_, ?_⟩⟩
  · have hrE : Even (r : ℤ) := by
      have h1 : (r : ℤ) = m - 2 * (q * j) := by linarith
      rw [h1]
      exact ((Int.even_natCast m).mpr hmeven).sub (even_two_mul _)
    exact hrE.sub_odd ((Int.odd_natCast q).mpr hqodd)
  · have : ((r : ℤ) - q) ^ 2 ≤ q ^ 2 := by nlinarith
    linarith

/-- If `p` is FO, every odd prime factor `q` of `p - 1` has
`q² + 2 ≥ 2√p`, i.e. `4p ≤ (q² + 2)²`. -/
theorem fo_factor_bound (hT : ThreeSquares) {p : ℕ} (hFO : FullyObstructed p) :
    ∀ q, q.Prime → q ≠ 2 → q ∣ p - 1 → 4 * p ≤ (q ^ 2 + 2) ^ 2 := by
  intro q hq hq2 hd
  by_contra hcon
  exact ((fo_iff_primes p).mp hFO).2.2.2 q hq hq2 hd
    (passes_of_small hT hFO.1 hq hq2 hd (not_le.mp hcon))

/-- If `p` is FO, `p - 1` has at most three odd prime factors, counted with
multiplicity. -/
theorem fo_three_factors (hT : ThreeSquares) {p : ℕ} (hFO : FullyObstructed p) :
    ((p - 1).primeFactorsList.filter (· != 2)).length ≤ 3 := by
  have hp := hFO.1
  have hb := fo_factor_bound hT hFO
  have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hmem : ∀ q ∈ (p - 1).primeFactorsList.filter (· != 2), q.Prime ∧ q ≠ 2 ∧ q ∣ p - 1 := by
    intro q hq
    rw [List.mem_filter, bne_iff_ne] at hq
    exact ⟨Nat.prime_of_mem_primeFactorsList hq.1, hq.2, Nat.dvd_of_mem_primeFactorsList hq.1⟩
  have hprod : ((p - 1).primeFactorsList.filter (· != 2)).prod ∣ p - 1 := by
    have h1 := (List.filter_sublist (p := (· != 2)) (l := (p - 1).primeFactorsList)).prod_dvd_prod
    rwa [Nat.prod_primeFactorsList hp1] at h1
  generalize (p - 1).primeFactorsList.filter (· != 2) = l at hmem hprod
  by_contra hlen
  match l, hmem, hprod, hlen with
  | [], _, _, h => simp at h
  | [_], _, _, h => simp at h
  | [_, _], _, _, h => simp at h
  | [_, _, _], _, _, h => simp at h
  | a :: b :: c :: d :: t, hmem, hprod, _ =>
    have hdvd : a * b * c * d ∣ p - 1 := by
      refine Dvd.dvd.trans ⟨t.prod, ?_⟩ hprod
      simp only [List.prod_cons]; ring
    obtain ⟨ha, ha2, had⟩ := hmem a (by simp)
    obtain ⟨hb', hb2, hbd⟩ := hmem b (by simp)
    obtain ⟨hc, hc2, hcd⟩ := hmem c (by simp)
    obtain ⟨hd, hd2, hdd⟩ := hmem d (by simp)
    have hodd : Odd (a * b * c * d) :=
      (((ha.odd_of_ne_two ha2).mul (hb'.odd_of_ne_two hb2)).mul (hc.odd_of_ne_two hc2)).mul
        (hd.odd_of_ne_two hd2)
    have h2 : 2 ∣ p - 1 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hFO.2.1
      exact ⟨k, by omega⟩
    have h3 : 2 * (a * b * c * d) ≤ p - 1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hp1)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hodd) h2 hdvd)
    -- the smallest of the four
    obtain ⟨q, hq0, hqb, hqa, hqb', hqc, hqd⟩ : ∃ q, 0 < q ∧ 4 * p ≤ (q ^ 2 + 2) ^ 2 ∧
        q ≤ a ∧ q ≤ b ∧ q ≤ c ∧ q ≤ d := by
      have Ba := hb a ha ha2 had
      have Bb := hb b hb' hb2 hbd
      have Bc := hb c hc hc2 hcd
      have Bd := hb d hd hd2 hdd
      have H : min (min a b) (min c d) = a ∨ min (min a b) (min c d) = b ∨
          min (min a b) (min c d) = c ∨ min (min a b) (min c d) = d := by omega
      refine ⟨min (min a b) (min c d), ?_, ?_, by omega, by omega, by omega, by omega⟩
      · have := ha.pos; have := hb'.pos; have := hc.pos; have := hd.pos
        omega
      · rcases H with h | h | h | h <;> rw [h] <;> assumption
    have h4 : q * q * q * q ≤ a * b * c * d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqa hqb') hqc) hqd
    have h5 : 2 * (q * q * q * q) + 1 ≤ p := by omega
    have h6 : 1 ≤ q * q := Nat.mul_pos hq0 hq0
    nlinarith

/-- An FO prime is `2 (mod 3)`.
-/
theorem fo_mod_three (hT : ThreeSquares) {p : ℕ} (hFO : FullyObstructed p) : p % 3 = 2 := by
  have hp := hFO.1
  have hfin : ∀ p < 31, foB p = true → p % 3 = 2 := by decide +kernel
  have h3 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_contra hcon
  by_cases h0 : p % 3 = 0
  · have h1 : 3 = p :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    have := hfin p (by omega) ((foB_iff p).mpr hFO)
    omega
  · have hb := fo_factor_bound hT hFO 3 Nat.prime_three (by norm_num) (by omega)
    norm_num at hb
    exact hcon (hfin p (by omega) ((foB_iff p).mpr hFO))

/-- An FO prime is `1 (mod 5)` only for `p = 11`.
-/
theorem fo_mod_five (hT : ThreeSquares) {p : ℕ} (hFO : FullyObstructed p) (h5 : p % 5 = 1) :
    p = 11 := by
  have hfin : ∀ p < 183, p % 5 = 1 → foB p = true → p = 11 := by decide +kernel
  have hb := fo_factor_bound hT hFO 5 Nat.prime_five (by norm_num) (by omega)
  norm_num at hb
  exact hfin p (by omega) h5 ((foB_iff p).mpr hFO)

/-- An FO prime is `1 (mod 7)` only for `p = 29`.
 -/
theorem fo_mod_seven (hT : ThreeSquares) {p : ℕ} (hFO : FullyObstructed p) (h7 : p % 7 = 1) :
    p = 29 := by
  have hfin : ∀ p < 651, p % 7 = 1 → foB p = true → p = 29 := by decide +kernel
  have hb := fo_factor_bound hT hFO 7 (by norm_num) (by norm_num) (by omega)
  norm_num at hb
  exact hfin p (by omega) h7 ((foB_iff p).mpr hFO)

/-! ### Non-vacuity, tables, negative controls
Cost notes: `passesB p h` is `|cands|⁴` with `|cands| ≈ 2√p / h + 1`; `primeB p` is `p` steps. -/

/-- The exact test at the small FO prime 29. -/
example : foB 29 = true := by decide +kernel

/-- `FullyObstructed 29`, through the soundness lemma `foB_iff`. -/
theorem fullyObstructed_29 : FullyObstructed 29 := (foB_iff 29).mp (by decide +kernel)

/-- Non-vacuity of Theorem 5(b): `29 = 2² · 7 + 1` with `7 ≥ 2² + 2`. -/
example : (29 : ℕ) = 2 ^ 2 * 7 + 1 ∧ 2 ^ 2 + 2 ≤ 7 := by norm_num

/-- Table 2, FO column "yes", plus 599 and 863. -/
example : [167, 179, 347, 359, 419, 443, 479, 599, 863].all foB = true := by decide +kernel

/-- Table 2, FO column "no", and the largest passing odd `h`: 3, 3, 5, 9, 7. -/
example : [223, 283, 311, 487, 491].all (fun p => !foB p) = true := by decide +kernel
example : [223, 283, 311, 487, 491].map largestPassing = [3, 3, 5, 9, 7] := by decide +kernel
example : [167, 179, 347, 359, 419, 443, 479].map largestPassing = [0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Table 1, the FO primes below 100. -/
example : (List.range 100).filter foB = [11, 23, 29, 47, 53, 59, 83, 89] := by decide +kernel

/-- Table 1 count: 50 FO primes below 1000.

-/
example : ((List.range 1000).filter foB).length = 50 := by decide +kernel

/-- Theorem 5(c), mod 7 line: primes `p < 651`, `p ≡ 1 (mod 7)`, where 7 fails: exactly 29 and 71. -/
example : (List.range 651).filter (fun p => primeB p && p % 7 == 1 && !passesB p 7) = [29, 71] := by
  decide +kernel

/-- Negative control: 7 and 71 are not FO (at 71 the checker must find that 5 passes although 7
fails). -/
example : foB 7 = false ∧ foB 71 = false := by decide +kernel

/-- Negative control: `p - 1` without odd prime factor (3, 5, 17) is not FO; 2 is not FO. -/
example : foB 2 = false ∧ foB 3 = false ∧ foB 5 = false ∧ foB 17 = false := by decide +kernel

/-- Negative control: the primality test is load-bearing. `15` is not prime, yet no odd divisor of
`14` passes for it. -/
example : foB 15 = false ∧ ((oddDivs 15).all fun h => !passesB 15 h) = true := by decide +kernel

end Obst2
end HC
