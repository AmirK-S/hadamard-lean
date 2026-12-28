/-
Layer H: Theorem 7 (a), (b). Theorem 7(c) is not formalised.


Theorem 7(b) (`largePassing_upper`): proved here as stated, no outside input (only `passes_imp_NS`,
the direction of Theorem 4(iii) that needs no three-square theorem).






Theorem 7(a) (`foCount_upper`): proved here under `hT : ThreeSquares` only (Theorem
5(c) uses the three-square theorem). The other input,
the dimension-2 upper-bound sieve, is proved in Lean
(`upperSieveTwo : UpperSieveTwo`, files SieveLocal, SieveWeights, SieveBound; Selberg's Λ² sieve on top
of Mathlib's NumberTheory/SelbergSieve.lean, which has the set-up and the diagonalisation but no bound).
`foCount_upper_of_sieve` is the step from the sieve bound to (a).
The proof of (a) needs no dyadic sum: primes `p ≤ x^(9/10)` are counted trivially, and an FO prime
`p > x^(9/10)` has no prime factor of `p (p - 1)` in `[3, x^(1/5)]` (`fo_factor_bound`).

Type trap: counts are `Nat.card` of subtypes bounded by `p ≤ x`, hence finite (a `Nat.card` of an
infinite type would be 0).
-/
import HC.Obst2.FullyObstructed
import HC.Obst2.SieveBound

open Finset

namespace HC
namespace Obst2

/-- `FO(x)`: number of FO primes `p ≤ x`. -/
noncomputable def foCount (x : ℕ) : ℕ := Nat.card {p : ℕ // p ≤ x ∧ FullyObstructed p}

/-- Number of primes `p ≤ x` such that `p - 1` has a prime factor `q > x^(1/4 + d)` that passes. -/
noncomputable def largePassingCount (d : ℝ) (x : ℕ) : ℕ :=
  Nat.card {p : ℕ // p ≤ x ∧ p.Prime ∧
    ∃ q, q.Prime ∧ q ∣ p - 1 ∧ (x : ℝ) ^ ((1 : ℝ) / 4 + d) < q ∧ Passes p q}

/-! ### Counting helpers -/

/-- A subtype of `ℕ` whose members all lie in a finset `T` has at most `T.card` elements. -/
theorem densAux_card_le {P : ℕ → Prop} (T : Finset ℕ) (h : ∀ p, P p → p ∈ T) :
    Nat.card {p : ℕ // P p} ≤ T.card := by
  have h1 : Nat.card {p : ℕ // P p} ≤ Nat.card T :=
    Nat.card_le_card_of_injective (fun a => (⟨a.1, h a.1 a.2⟩ : T))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  simpa using h1

/-- `∑_{n < q ≤ K} 1/q² ≤ 1/n`. -/
theorem densAux_sum_inv_sq (n K : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.Ioc n K, 1 / (q : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
  rcases le_or_gt n K with h | h
  · have key : ∑ q ∈ Finset.Ioc n K, 1 / (q : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / (K : ℝ) := by
      induction K, h using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [Finset.sum_Ioc_succ_top hK]
        have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
        have h1 : 1 / ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hK0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have h2 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty]
    positivity

/-- `∑_{n < q ≤ K} 1/q³ ≤ 1/(2 n (n + 1))`. -/
theorem densAux_sum_inv_cube (n K : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.Ioc n K, 1 / (q : ℝ) ^ 3 ≤ 1 / (2 * (n : ℝ) * (n + 1)) := by
  rcases le_or_gt n K with h | h
  · have key : ∑ q ∈ Finset.Ioc n K, 1 / (q : ℝ) ^ 3 ≤
        1 / (2 * (n : ℝ) * (n + 1)) - 1 / (2 * (K : ℝ) * (K + 1)) := by
      induction K, h using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [Finset.sum_Ioc_succ_top hK]
        have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
        have h1 : 1 / ((K + 1 : ℕ) : ℝ) ^ 3 ≤
            1 / (2 * (K : ℝ) * (K + 1)) - 1 / (2 * ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hK0 hK0, mul_pos (mul_pos hK0 hK0) hK0]
        linarith
    have h2 : (0 : ℝ) ≤ 1 / (2 * (K : ℝ) * (K + 1)) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty]
    positivity

/-! ### Theorem 7(b) -/

/-- If the odd prime `q` divides `p - 1` and passes for the prime `p ≤ x` (`x ≥ 8`), then
`p = q (q N + S) + 1` with `N ≥ 1`, `S² ≤ 4N` and `q² N ≤ 2x`. Only `passes_imp_NS` is used (no
three-square theorem). -/
theorem densAux_triple {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hdvd : q ∣ p - 1)
    (hpx : p ≤ x) (hx : 8 ≤ x) (hpass : Passes p q) :
    ∃ N S : ℤ, 1 ≤ N ∧ (q : ℤ) ^ 2 * N ≤ 2 * x ∧ S ^ 2 ≤ 4 * N ∧
      (p : ℤ) = q * (q * N + S) + 1 := by
  obtain ⟨m, hm⟩ := hdvd
  have hp1 := hp.one_lt
  have hpm : p = q * m + 1 := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : q ∣ 1 := ⟨m, by omega⟩
    have := Nat.le_of_dvd one_pos h1
    omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨N, S, hN1, hmN, hcase⟩ :=
    passes_imp_NS hp hp2 (hq.odd_of_ne_two hq2) hq.one_lt hpm hpass
  have hS2 : S ^ 2 ≤ 4 * N := by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1, -⟩
    · exact h1.le
    · exact h1
  have hpZ : (p : ℤ) = q * (q * N + S) + 1 := by
    have h1 : (p : ℤ) = q * m + 1 := by exact_mod_cast hpm
    rw [h1, hmN]
  refine ⟨N, S, hN1, ?_, hS2, hpZ⟩
  by_contra hcon
  rw [not_le] at hcon
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hpxZ : (p : ℤ) ≤ x := by exact_mod_cast hpx
  have hxZ : (8 : ℤ) ≤ x := by exact_mod_cast hx
  have h1 : 2 * S + q * N < 0 := by
    by_contra h
    rw [not_lt] at h
    have h2 : 0 ≤ (q : ℤ) * (2 * S + q * N) := mul_nonneg (by linarith) h
    nlinarith
  have hqN : 0 < (q : ℤ) * N := mul_pos (by linarith) (by linarith)
  have h2 : ((q : ℤ) * N) ^ 2 < (2 * S) ^ 2 := by
    nlinarith [mul_pos (by linarith : 0 < -(2 * S) - q * N) (by linarith : 0 < -(2 * S) + q * N)]
  have h3 : (q : ℤ) ^ 2 * N < 16 := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0 : ℤ) ≤ N)]
  linarith

/-- The pairs `(N, S)` allowed for a given `q`: `1 ≤ N ≤ 2x/q²`, `S² ≤ 4 (2x/q²)`. -/
def densAuxPairs (x q : ℕ) : Finset (ℕ × ℤ) :=
  Finset.Icc 1 (2 * x / q ^ 2) ×ˢ
    Finset.Icc (-(Nat.sqrt (4 * (2 * x / q ^ 2)) : ℤ)) (Nat.sqrt (4 * (2 * x / q ^ 2)) : ℤ)

/-- The prime attached to a triple `(q, N, S)`. -/
def densAuxPrime (q : ℕ) (a : ℕ × ℤ) : ℕ := ((q : ℤ) * (q * (a.1 : ℤ) + a.2) + 1).toNat

theorem densAux_card_pairs (x q : ℕ) :
    (densAuxPairs x q).card = 2 * x / q ^ 2 * (2 * Nat.sqrt (4 * (2 * x / q ^ 2)) + 1) := by
  unfold densAuxPairs
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  congr 1
  omega

/-- Every prime counted by `largePassingCount` comes from a triple `(q, N, S)`. -/
theorem densAux_mem {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hdvd : q ∣ p - 1)
    (hpx : p ≤ x) (hx : 8 ≤ x) (hpass : Passes p q) :
    p ∈ (densAuxPairs x q).image (densAuxPrime q) := by
  obtain ⟨N, S, hN1, hNq, hS2, hpZ⟩ := densAux_triple hp hq hq3 hdvd hpx hx hpass
  lift N to ℕ using (by linarith)
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hNM : N ≤ 2 * x / q ^ 2 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : ((N * q ^ 2 : ℕ) : ℤ) ≤ ((2 * x : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h1
  have hSs : S.natAbs ≤ Nat.sqrt (4 * (2 * x / q ^ 2)) := by
    rw [Nat.le_sqrt]
    have h1 : ((S.natAbs * S.natAbs : ℕ) : ℤ) ≤ ((4 * N : ℕ) : ℤ) := by
      rw [Int.natAbs_mul_self]; push_cast; linarith
    have h2 : S.natAbs * S.natAbs ≤ 4 * N := by exact_mod_cast h1
    omega
  rw [Finset.mem_image]
  refine ⟨(N, S), ?_, ?_⟩
  · unfold densAuxPairs
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hN1', hNM⟩, ?_, ?_⟩ <;> omega
  · unfold densAuxPrime
    rw [← hpZ, Int.toNat_natCast]

/-- Size of `densAuxPairs x q` in real terms. -/
theorem densAux_pairs_le (x q : ℕ) (hq : 1 ≤ q) :
    ((densAuxPairs x q).card : ℝ) ≤
      11.32 * (x * Real.sqrt x) * (1 / (q : ℝ) ^ 3) + 2 * x * (1 / (q : ℝ) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hR0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hR2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  set M : ℕ := 2 * x / q ^ 2 with hM
  set s : ℕ := Nat.sqrt (4 * M) with hs
  have hMr : (M : ℝ) ≤ 2 * x / (q : ℝ) ^ 2 := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * x) (n := q ^ 2)
    push_cast at h1
    exact h1
  have hsr : (s : ℝ) ≤ 2.83 * Real.sqrt x / q := by
    have h1 : s ^ 2 ≤ 4 * M := Nat.sqrt_le' _
    have h2 : (s : ℝ) ^ 2 ≤ 4 * M := by exact_mod_cast h1
    have h3 : (s : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 8 * x := by
      have h4 : (M : ℝ) * (q : ℝ) ^ 2 ≤ 2 * x := by
        rwa [le_div_iff₀ (by positivity)] at hMr
      nlinarith [sq_nonneg (q : ℝ)]
    rw [le_div_iff₀ hq0]
    by_contra hcon
    rw [not_le] at hcon
    have h5 : (2.83 * Real.sqrt x) ^ 2 < ((s : ℝ) * q) ^ 2 :=
      pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    nlinarith
  rw [densAux_card_pairs]
  push_cast
  calc (M : ℝ) * (2 * (s : ℝ) + 1)
      ≤ 2 * x / (q : ℝ) ^ 2 * (2 * (2.83 * Real.sqrt x / q) + 1) := by
        gcongr
    _ = 11.32 * (x * Real.sqrt x) * (1 / (q : ℝ) ^ 3) + 2 * x * (1 / (q : ℝ) ^ 2) := by
        field_simp
        ring

/-- For `0 < d < 1/4` and `x` large, at most `7 x^(1 - 2d)` primes `p ≤ x` have a
prime factor `q > x^(1/4 + d)` of `p - 1` that passes.
Proof: `p - 1 = q (qN + S)`, `S² ≤ 4N`, `q² N ≤ 2x` (`densAux_triple`, from
`passes_imp_NS`); at most `M (2√(4M) + 1)` pairs `(N, S)` per `q`, `M = 2x/q²` (`densAux_pairs_le`);
sum over the integers `q > Q = x^(1/4 + d)` with `∑ q⁻³ ≤ 1/(2 n (n+1))`, `∑ q⁻² ≤ 1/n`, `n = ⌊Q⌋`.
The bound obtained is `5.66 x^(3/2) / (n (n+1)) + 2x/n` (`2.83² ≥ 8` replaces `2√2`), which is below
`7 x^(1 - 2d)` once `Q ≥ 100` and `x^(1/4 - d) ≥ 2`: `x₀ = max(10⁸, ⌈2^(1/(1/4 - d))⌉)`.
Any constant above `4√2`
would do; `d < 1/4` is used for the term `2x/n`. -/
theorem largePassing_upper (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 4) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (largePassingCount d x : ℝ) ≤ 7 * (x : ℝ) ^ (1 - 2 * d) := by
  refine ⟨max (10 ^ 8) ⌈(2 : ℝ) ^ (1 / (1 / 4 - d))⌉₊, fun x hx => ?_⟩
  have hx8 : 10 ^ 8 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ^ (1 / (1 / 4 - d)) ≤ x :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hx)
  have hX8 : (10 : ℝ) ^ 8 ≤ (x : ℝ) := by exact_mod_cast hx8
  have hX0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hX8
  have hX1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hX8
  set Q : ℝ := (x : ℝ) ^ ((1 : ℝ) / 4 + d) with hQ
  set R : ℝ := Real.sqrt x with hR
  have hRpow : R = (x : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  -- `Q ≥ 100`
  have hQ100 : 100 ≤ Q := by
    have h1 : (100 : ℝ) = ((10 : ℝ) ^ 8) ^ ((1 : ℝ) / 4) := by
      rw [show ((10 : ℝ) ^ 8) = ((100 : ℝ) ^ (4 : ℕ)) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (100 : ℝ) = ((10 : ℝ) ^ 8) ^ ((1 : ℝ) / 4) := h1
      _ ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hX8 (by norm_num)
      _ ≤ Q := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hQ0 : 0 < Q := by linarith
  -- `R ≥ 2 Q`
  have hRQ : 2 * Q ≤ R := by
    have h3 : (0 : ℝ) < 1 / 4 - d := by linarith
    have h1 : R = Q * (x : ℝ) ^ ((1 : ℝ) / 4 - d) := by
      rw [hRpow, hQ, ← Real.rpow_add hX0]
      congr 1
      ring
    have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4 - d) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (1 / 4 - d))) ^ ((1 : ℝ) / 4 - d) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h3.ne', Real.rpow_one]
        _ ≤ (x : ℝ) ^ ((1 : ℝ) / 4 - d) := Real.rpow_le_rpow (by positivity) hx2 h3.le
    rw [h1]
    nlinarith
  -- `x^(1 - 2d) = x √x / Q²`
  have hmain : (x : ℝ) ^ (1 - 2 * d) * Q ^ 2 = x * R := by
    have h1 : Q ^ 2 = (x : ℝ) ^ (((1 : ℝ) / 4 + d) * 2) := by
      rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      norm_num
    have h2 : (x : ℝ) * R = (x : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
      rw [Real.rpow_add hX0, Real.rpow_one, hRpow]
    rw [h1, h2, ← Real.rpow_add hX0]
    congr 1
    ring
  -- the count
  set n₀ : ℕ := ⌊Q⌋₊ with hn₀
  have hn₀le : (n₀ : ℝ) ≤ Q := Nat.floor_le hQ0.le
  have hn₀lt : Q < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hn₀99 : (99 : ℝ) ≤ n₀ := by linarith
  have hn₀1 : 1 ≤ n₀ := by
    have : (1 : ℝ) ≤ n₀ := by linarith
    exact_mod_cast this
  have hcard : largePassingCount d x ≤
      ((Finset.Ioc n₀ x).biUnion fun q => (densAuxPairs x q).image (densAuxPrime q)).card := by
    unfold largePassingCount
    refine densAux_card_le _ ?_
    rintro p ⟨hpx, hp, q, hq, hdvd, hQq, hpass⟩
    have hq100 : (100 : ℝ) < q := lt_of_le_of_lt hQ100 hQq
    have hq3 : 3 ≤ q := by
      have h1 : (100 : ℕ) < q := by exact_mod_cast hq100
      omega
    have hp1 := hp.one_lt
    have hqp : q ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hQ0.le).mpr hQq, by omega⟩,
      densAux_mem hp hq hq3 hdvd hpx (by omega) hpass⟩
  have hsum : (largePassingCount d x : ℝ) ≤
      ∑ q ∈ Finset.Ioc n₀ x,
        (11.32 * ((x : ℝ) * R) * (1 / (q : ℝ) ^ 3) + 2 * x * (1 / (q : ℝ) ^ 2)) := by
    have h1 : largePassingCount d x ≤ ∑ q ∈ Finset.Ioc n₀ x, (densAuxPairs x q).card :=
      hcard.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le))
    have h2 : (largePassingCount d x : ℝ) ≤
        ((∑ q ∈ Finset.Ioc n₀ x, (densAuxPairs x q).card : ℕ) : ℝ) := by exact_mod_cast h1
    refine h2.trans ?_
    push_cast
    refine Finset.sum_le_sum fun q hq => ?_
    exact densAux_pairs_le x q (by have := (Finset.mem_Ioc.mp hq).1; omega)
  have hsum2 : (largePassingCount d x : ℝ) ≤
      11.32 * ((x : ℝ) * R) * (1 / (2 * n₀ * (n₀ + 1))) + 2 * x * (1 / n₀) := by
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have h1 := densAux_sum_inv_cube n₀ x hn₀1
    have h2 := densAux_sum_inv_sq n₀ x hn₀1
    have h3 : (0 : ℝ) ≤ 11.32 * ((x : ℝ) * R) := by positivity
    have h4 : (0 : ℝ) ≤ 2 * (x : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  refine hsum2.trans ?_
  -- final inequality
  have hR200 : 200 ≤ R := by linarith
  have ha0 : (0 : ℝ) < n₀ := by linarith
  have hpow : (x : ℝ) ^ (1 - 2 * d) = x * R / Q ^ 2 := by
    rw [eq_div_iff (by positivity)]
    exact hmain
  rw [hpow]
  have e1 : 11.32 * ((x : ℝ) * R) * (1 / (2 * n₀ * (n₀ + 1))) + 2 * x * (1 / n₀) =
      x * ((5.66 * R + 2 * (n₀ + 1)) / (n₀ * (n₀ + 1))) := by
    field_simp
    ring
  have e2 : 7 * ((x : ℝ) * R / Q ^ 2) = x * (7 * R / Q ^ 2) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hX0.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have s1 : Q ^ 2 ≤ ((n₀ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hQ0.le hn₀lt.le 2
  have s2 : 5.66 * R + 2 * ((n₀ : ℝ) + 1) ≤ 6.67 * R := by linarith
  have s3 : (5.66 * R + 2 * ((n₀ : ℝ) + 1)) * Q ^ 2 ≤ 6.67 * R * ((n₀ : ℝ) + 1) ^ 2 :=
    mul_le_mul s2 s1 (by positivity) (by positivity)
  have s4 : 6.67 * R * ((n₀ : ℝ) + 1) ^ 2 ≤ 7 * R * ((n₀ : ℝ) * (n₀ + 1)) := by
    have h1 : 6.67 * ((n₀ : ℝ) + 1) ≤ 7 * n₀ := by linarith
    have h2 : (0 : ℝ) ≤ R * ((n₀ : ℝ) + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  linarith

/-! ### Theorem 7(a) -/

/-- Theorem 7(a) from the sieve bound: `FO(x) ≤ C x / (log x)²` for `x ≥ x₀`, given the three-square theorem
(`hT`, used through `fo_factor_bound`, Theorem 5(c)) and the dimension-2 upper sieve bound
`hS : UpperSieveTwo` (stated and proved in SieveBound.lean: `upperSieveTwo`).
Proof: with `t = x^(1/20)`, at most `t¹⁸ + 1` primes are `≤ x^(9/10)`; an FO prime `p > t¹⁸` is not
divisible by a prime `r ≤ t⁴ = x^(1/5)`, and neither is `p - 1` (`4p ≤ (r² + 2)² ≤ 4t¹⁶`), so `p` is
in the sifted set of `hS` at `y = x`. `t¹⁸ + 1 ≤ 800 x / log² x` because `log x ≤ 20 t`.
Constants: `C = max(C_sieve, 0) + 800`, `x₀ = max(y₀, 2²⁰)`. -/
theorem foCount_upper_of_sieve (hT : ThreeSquares) (hS : UpperSieveTwo) :
    ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (foCount x : ℝ) ≤ C * x / Real.log x ^ 2 := by
  obtain ⟨C, y₀, hC⟩ := hS
  refine ⟨max C 0 + 800, max y₀ (2 ^ 20), fun x hx => ?_⟩
  have hxy : y₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx20 : 2 ^ 20 ≤ x := le_trans (le_max_right _ _) hx
  have hX20 : (2 : ℝ) ^ 20 ≤ (x : ℝ) := by exact_mod_cast hx20
  have hX0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hX20
  set t : ℝ := (x : ℝ) ^ ((1 : ℝ) / 20) with ht
  have ht2 : 2 ≤ t := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ t := Real.rpow_le_rpow (by positivity) hX20 (by norm_num)
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht20 : t ^ 20 = (x : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have ht4 : (x : ℝ) ^ ((1 : ℝ) / 5) = t ^ 4 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hlog0 : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hX20)
  have hlog : Real.log x ≤ 20 * t := by
    rw [← ht20, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos ht0
    push_cast
    nlinarith
  -- the sifted set
  set B : Set ℕ := {n : ℕ | n ≤ x ∧ ∀ r : ℕ, r.Prime → 3 ≤ r →
    (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) → ¬ r ∣ n ∧ ¬ r ∣ n - 1} with hB
  have hBfin : B.Finite := (Set.finite_Iic x).subset fun n hn => hn.1
  have hBcard : (B.ncard : ℝ) ≤ max C 0 * x / Real.log x ^ 2 := by
    have h1 := hC x hxy
    have h2 : (B.ncard : ℝ) ≤ C * x / Real.log x ^ 2 := by
      rw [← Nat.card_coe_set_eq]
      exact h1
    refine h2.trans ?_
    gcongr
    exact le_max_left _ _
  -- every FO prime `p ≤ x` is small or sifted
  have hsub : {p : ℕ | p ≤ x ∧ FullyObstructed p} ⊆
      (↑(Finset.range (⌊t ^ 18⌋₊ + 1)) : Set ℕ) ∪ B := by
    rintro p ⟨hpx, hFO⟩
    by_cases hsmall : p ≤ ⌊t ^ 18⌋₊
    · left
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · right
      have hbig : t ^ 18 < (p : ℝ) := Nat.lt_of_floor_lt (not_le.mp hsmall)
      refine ⟨hpx, fun r hr hr3 hrle => ⟨fun hdiv => ?_, fun hdiv => ?_⟩⟩
      · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hFO.1).mp hdiv
        rw [ht4, hrp] at hrle
        have h1 : t ^ 4 ≤ t ^ 18 := pow_le_pow_right₀ ht1 (by norm_num)
        linarith
      · have hb := fo_factor_bound hT hFO r hr (by omega) hdiv
        have hb' : (4 : ℝ) * p ≤ ((r : ℝ) ^ 2 + 2) ^ 2 := by exact_mod_cast hb
        rw [ht4] at hrle
        have h1 : (r : ℝ) ^ 2 ≤ t ^ 8 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg r) hrle 2
          calc (r : ℝ) ^ 2 ≤ (t ^ 4) ^ 2 := this
            _ = t ^ 8 := by ring
        have h2 : (2 : ℝ) ≤ t ^ 8 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht2 8
          linarith
        have h3 : ((r : ℝ) ^ 2 + 2) ^ 2 ≤ (2 * t ^ 8) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h4 : (2 * t ^ 8) ^ 2 = 4 * t ^ 16 := by ring
        have h5 : t ^ 16 ≤ t ^ 18 := pow_le_pow_right₀ ht1 (by norm_num)
        linarith
  have hcount : foCount x ≤ (⌊t ^ 18⌋₊ + 1) + B.ncard := by
    unfold foCount
    calc Nat.card {p : ℕ // p ≤ x ∧ FullyObstructed p}
        = Set.ncard {p : ℕ | p ≤ x ∧ FullyObstructed p} :=
          Nat.card_coe_set_eq {p : ℕ | p ≤ x ∧ FullyObstructed p}
      _ ≤ ((↑(Finset.range (⌊t ^ 18⌋₊ + 1)) : Set ℕ) ∪ B).ncard :=
          Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union hBfin)
      _ ≤ (↑(Finset.range (⌊t ^ 18⌋₊ + 1)) : Set ℕ).ncard + B.ncard := Set.ncard_union_le _ _
      _ = (⌊t ^ 18⌋₊ + 1) + B.ncard := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hcountR : (foCount x : ℝ) ≤ (t ^ 18 + 1) + max C 0 * x / Real.log x ^ 2 := by
    have h1 : (foCount x : ℝ) ≤ ((⌊t ^ 18⌋₊ + 1 + B.ncard : ℕ) : ℝ) := by exact_mod_cast hcount
    have h2 : ((⌊t ^ 18⌋₊ : ℕ) : ℝ) ≤ t ^ 18 := Nat.floor_le (by positivity)
    push_cast at h1
    linarith
  -- `t^18 + 1 ≤ 800 x / log² x`
  have hsmall : t ^ 18 + 1 ≤ 800 * x / Real.log x ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.log x ^ 2 ≤ (20 * t) ^ 2 := pow_le_pow_left₀ hlog0.le hlog 2
    have h2 : (1 : ℝ) ≤ t ^ 18 := one_le_pow₀ ht1
    have h3 : (t ^ 18 + 1) * Real.log x ^ 2 ≤ (2 * t ^ 18) * (20 * t) ^ 2 :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h4 : (2 * t ^ 18) * (20 * t) ^ 2 = 800 * t ^ 20 := by ring
    have h5 : 800 * (x : ℝ) = 800 * t ^ 20 := by rw [ht20]
    linarith
  calc (foCount x : ℝ) ≤ (t ^ 18 + 1) + max C 0 * x / Real.log x ^ 2 := hcountR
    _ ≤ 800 * x / Real.log x ^ 2 + max C 0 * x / Real.log x ^ 2 := by linarith
    _ = (max C 0 + 800) * x / Real.log x ^ 2 := by ring

/-- `FO(x) ≪ x / log² x`: there are `C` and `x₀` with `FO(x) ≤ C x / (log x)²` for
`x ≥ x₀`. Proof: `foCount_upper_of_sieve` with the
dimension-2 upper sieve bound `upperSieveTwo`, itself proved in Lean (SieveBound.lean), so the only
named hypothesis left is the three-square theorem.
The hypothesis `hT : ThreeSquares` is needed here: the proof starts from
Theorem 5(c), and every Lean form of Theorem 5(c) (`passes_of_small`, `fo_factor_bound`) takes `hT`. -/
theorem foCount_upper (hT : ThreeSquares) : ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    (foCount x : ℝ) ≤ C * x / Real.log x ^ 2 :=
  foCount_upper_of_sieve hT upperSieveTwo
























end Obst2
end HC
