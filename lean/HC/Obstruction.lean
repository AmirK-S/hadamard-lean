/-
Row-sum obstruction for multiplier-invariant Goethals–Seidel quadruples.

* `sum_sq_eq_sum_paf`: (∑ f)² = ∑ₛ paf f s (Lemma 1).
* `sum_sq_four`: four ±1 sequences with PAF sums 0 off zero have row sums with ∑ aᵢ² = 4n.
* `rowSum_modEq`: a U-invariant ±1 function on ZMod p (p odd prime, U ≤ (ZMod p)ˣ of odd order h) has
  row sum ≡ ±1 mod 2h (Lemma 2).
* `no_invariant_quadruple`: if (2h - 1)² > 4p, no quadruple of U-invariant ±1 functions has PAF sums 0
  off zero.
-/
import HC.GoethalsSeidel

open Finset

namespace HC
namespace Obstruction

/-- Lemma 1. -/
theorem sum_sq_eq_sum_paf {n : ℕ} [NeZero n] (f : ZMod n → ℤ) : (∑ x, f x) ^ 2 = ∑ s, paf f s := by
  unfold paf
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => rfl).symm

/-- Row sums of a Goethals–Seidel quadruple: ∑ aᵢ² = 4n. -/
theorem sum_sq_four {n : ℕ} [NeZero n] (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    (∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 + (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 4 * n := by
  simp only [sum_sq_eq_sum_paf, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (0 : ZMod n) (fun s _ hs => h s hs) (by simp)]
  rw [GS.paf_zero a ha, GS.paf_zero b hb, GS.paf_zero c hc, GS.paf_zero d hd]
  ring

/-- A set of group elements stable under right multiplication by `U` has size divisible by `|U|`. -/
theorem card_dvd_of_stable {G : Type*} [Group G] [Finite G] (U : Subgroup G) (S : Set G)
    (hS : ∀ x ∈ S, ∀ u ∈ U, x * u ∈ S) : Nat.card U ∣ Nat.card S := by
  have : S = QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' S : Set (G ⧸ U)) := by
    ext x
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have h1 : y⁻¹ * x ∈ U := QuotientGroup.eq.mp hxy
      simpa using hS y hy _ h1
  rw [this, QuotientGroup.card_preimage_mk]
  exact dvd_mul_right _ _

variable {p : ℕ} [hp : Fact p.Prime]

/-- Lemma 2: the row sum of a `U`-invariant ±1 function is ±1 modulo `2|U|` when `|U|` is odd. -/
theorem rowSum_modEq (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ) (hU : Odd (Nat.card U))
    (f : ZMod p → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod p) * x) = f x) :
    (∑ x, f x) ≡ 1 [ZMOD 2 * Nat.card U] ∨ (∑ x, f x) ≡ -1 [ZMOD 2 * Nat.card U] := by
  classical
  set h := Nat.card U with hh
  have hsplit : ∑ x, f x = f 0 + ∑ u : (ZMod p)ˣ, f u := by
    rw [← Finset.sum_add_sum_compl {0} f, Finset.sum_singleton, Fintype.sum_compl_zero]
  set S : Finset (ZMod p)ˣ := Finset.univ.filter (fun u => f u = -1) with hSdef
  have hsumU : ∑ u : (ZMod p)ˣ, f u = ((p : ℤ) - 1) - 2 * S.card := by
    have h1 : ∀ u : (ZMod p)ˣ, f u = 1 - 2 * (if f u = -1 then 1 else 0) := by
      intro u; rcases hf u with h' | h' <;> simp [h']
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    have hc : (Fintype.card (ZMod p)ˣ : ℤ) = (p : ℤ) - 1 := by
      rw [ZMod.card_units p]; have := hp.out.one_lt; push_cast [Nat.cast_sub this.le]; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc, hSdef, Finset.card_filter]
  have hstable : ∀ x ∈ (S : Set (ZMod p)ˣ), ∀ u ∈ U, x * u ∈ (S : Set (ZMod p)ˣ) := by
    intro x hx u hu
    simp only [hSdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [mul_comm, Units.val_mul, hinv u hu]; exact hx
  have hdvdS : h ∣ S.card := by
    have := card_dvd_of_stable U _ hstable
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  have hdvdp : 2 * h ∣ p - 1 := by
    have h1 : h ∣ p - 1 := by
      have := Subgroup.card_subgroup_dvd_card U
      rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units p] at this
    have h2 : 2 ∣ p - 1 := by
      rcases hp.out.eq_two_or_odd' with h' | h'
      · exact absurd h' hp2
      · exact (Nat.Odd.sub_odd h' odd_one).two_dvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hU) h2 h1
  obtain ⟨k, hk⟩ := hdvdS
  obtain ⟨m, hm⟩ := hdvdp
  have hpz : (p : ℤ) - 1 = 2 * h * m := by
    have := hp.out.one_lt
    have : ((p - 1 : ℕ) : ℤ) = (2 * h * m : ℕ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_lt.le] at this; linarith
  have key : ∑ x, f x = f 0 + 2 * h * (m - k) := by
    rw [hsplit, hsumU, hpz, hk]; push_cast; ring
  rcases hf 0 with h0 | h0
  · left; rw [Int.modEq_iff_dvd, key, h0]; exact ⟨k - m, by ring⟩
  · right; rw [Int.modEq_iff_dvd, key, h0]; exact ⟨k - m, by ring⟩

/-- An integer that is ±1 modulo `2h` (h ≥ 1) is ±1 or has square at least `(2h - 1)²`. -/
theorem sq_of_modEq {a h : ℤ} (hh : 1 ≤ h) (ha : a ≡ 1 [ZMOD 2 * h] ∨ a ≡ -1 [ZMOD 2 * h]) :
    a ^ 2 = 1 ∨ (2 * h - 1) ^ 2 ≤ a ^ 2 := by
  have : ∃ k ε, a = 2 * h * k + ε ∧ (ε = 1 ∨ ε = -1) := by
    rcases ha with ha | ha
    · obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp ha.symm); exact ⟨k, 1, by linarith, Or.inl rfl⟩
    · obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp ha.symm); exact ⟨k, -1, by linarith, Or.inr rfl⟩
  obtain ⟨k, ε, rfl, hε⟩ := this
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right
    have hk' : k ≤ -1 := by omega
    have : 2 * h * k + ε ≤ -(2 * h - 1) := by rcases hε with rfl | rfl <;> nlinarith
    nlinarith
  · left; subst hk; rcases hε with rfl | rfl <;> norm_num
  · right
    have hk' : 1 ≤ k := by omega
    have : 2 * h - 1 ≤ 2 * h * k + ε := by rcases hε with rfl | rfl <;> nlinarith
    nlinarith

/-- No four `U`-invariant ±1 functions on `ZMod p` with PAF sums 0 off zero,
when `|U|` is odd and `(2|U| - 1)² > 4p`. -/
theorem no_invariant_quadruple (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ) (hU : Odd (Nat.card U))
    (hbig : 4 * (p : ℤ) < (2 * Nat.card U - 1) ^ 2)
    (a b c d : ZMod p → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (ia : ∀ u ∈ U, ∀ x, a ((u : ZMod p) * x) = a x) (ib : ∀ u ∈ U, ∀ x, b ((u : ZMod p) * x) = b x)
    (ic : ∀ u ∈ U, ∀ x, c ((u : ZMod p) * x) = c x) (id : ∀ u ∈ U, ∀ x, d ((u : ZMod p) * x) = d x)
    (h : ∀ s : ZMod p, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) : False := by
  have hsum := sum_sq_four a b c d ha hb hc hd h
  have h1 : (1 : ℤ) ≤ Nat.card U := by
    have := hU.pos; exact_mod_cast this
  have hpos : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  rcases sq_of_modEq h1 (rowSum_modEq hp2 U hU a ha ia) with ra | ra <;>
  rcases sq_of_modEq h1 (rowSum_modEq hp2 U hU b hb ib) with rb | rb <;>
  rcases sq_of_modEq h1 (rowSum_modEq hp2 U hU c hc ic) with rc | rc <;>
  rcases sq_of_modEq h1 (rowSum_modEq hp2 U hU d hd id) with rd | rd <;>
  nlinarith [sq_nonneg (∑ x, a x), sq_nonneg (∑ x, b x), sq_nonneg (∑ x, c x), sq_nonneg (∑ x, d x)]

/-- A skew-type ±1 function (`a 0 = 1`, `a (-x) = -a x` for `x ≠ 0`) has row sum 1. -/
theorem sum_skew {n : ℕ} [NeZero n] (a : ZMod n → ℤ) (h0 : a 0 = 1)
    (hs : ∀ x, x ≠ 0 → a (-x) = -a x) : ∑ x, a x = 1 := by
  have h1 : ∑ x, a (-x) = ∑ x, a x := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have h2 : ∀ x, a (-x) = 2 * (if x = 0 then 1 else 0) - a x := by
    intro x; by_cases hx : x = 0
    · subst hx; simp [h0]
    · simp [hx, hs x hx]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp at h1; linarith

theorem sq_cases_403 {x : ℤ} (hx : x ≡ 1 [ZMOD 10] ∨ x ≡ -1 [ZMOD 10]) (hb : x ^ 2 ≤ 403) :
    x ^ 2 = 1 ∨ x ^ 2 = 81 ∨ x ^ 2 = 121 ∨ x ^ 2 = 361 := by
  have h1 : -20 ≤ x := by nlinarith
  have h2 : x ≤ 20 := by nlinarith
  simp only [Int.ModEq] at hx
  interval_cases x <;> simp_all

/-- No skew Goethals–Seidel quadruple over `ZMod 101` in which the three non-skew blocks
are invariant under a multiplier group `U` whose order is odd and divisible by 5 (orders 5 and 25). -/
theorem no_skew_101 (U : Subgroup (ZMod 101)ˣ) (hU : Odd (Nat.card U)) (h5 : 5 ∣ Nat.card U)
    (a b c d : ZMod 101 → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (a0 : a 0 = 1) (askew : ∀ x, x ≠ 0 → a (-x) = -a x)
    (ib : ∀ u ∈ U, ∀ x, b ((u : ZMod 101) * x) = b x)
    (ic : ∀ u ∈ U, ∀ x, c ((u : ZMod 101) * x) = c x)
    (id : ∀ u ∈ U, ∀ x, d ((u : ZMod 101) * x) = d x)
    (h : ∀ s : ZMod 101, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) : False := by
  haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hsum := sum_sq_four a b c d ha hb hc hd h
  rw [sum_skew a a0 askew] at hsum
  have h10 : (10 : ℤ) ∣ 2 * Nat.card U := by
    obtain ⟨k, hk⟩ := h5; exact ⟨k, by rw [hk]; push_cast; ring⟩
  have red : ∀ f : ZMod 101 → ℤ, (∀ x, f x = 1 ∨ f x = -1) →
      (∀ u ∈ U, ∀ x, f ((u : ZMod 101) * x) = f x) →
      (∑ x, f x) ≡ 1 [ZMOD 10] ∨ (∑ x, f x) ≡ -1 [ZMOD 10] := by
    intro f hf hi
    rcases rowSum_modEq (by norm_num) U hU f hf hi with r | r
    · exact Or.inl (r.of_dvd h10)
    · exact Or.inr (r.of_dvd h10)
  have nb := sq_nonneg (∑ x, b x); have nc := sq_nonneg (∑ x, c x); have nd := sq_nonneg (∑ x, d x)
  push_cast at hsum
  rcases sq_cases_403 (red b hb ib) (by linarith) with rb | rb | rb | rb <;>
  rcases sq_cases_403 (red c hc ic) (by linarith) with rc | rc | rc | rc <;>
  rcases sq_cases_403 (red d hd id) (by linarith) with rd | rd | rd | rd <;>
  linarith

end Obstruction
end HC
