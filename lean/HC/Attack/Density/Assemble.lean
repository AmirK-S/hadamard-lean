/-
The resulting width (section 4.3, p. 6) and the filling of the classes (section 7.2, pp. 9-10) of
C. Young, "A Positive Lower Density of Real Hadamard Orders", hexagonmath 2612.08633 v1.
A known, published result; this file is a port of it.

What the paper does.
* Section 4.3. `u ≤ v` are odd, `L = u + 2 v`, the numbers `2 u - 1`, `2 v - 1`, `2 L - 1` are prime, `q` is an odd
  prime, `Q = (q + 1) / 2`, `n = 2 Q L - u = q L + 2 v`. Lemma 3.1 is applied with `s = 4`, `ℓ = L`, `c = u`,
  `r = 2 v`, `a = 2 (Q L - u)`, `N = n` and the four inputs
  `H_ℓ = X_L`, `H_r = W₂ ⊗ Y_v`, `H_c = Y_u`, `H_a = J_a ⊗ X_1`,
  where `J_a` is a Hadamard matrix of order `a`, `W₂` the Hadamard matrix of order 2, and `X_w`, `Y_w` are the
  matrices of Lemma 3.2. This gives `R(8 n, b)` with `b = 8 lcm(u, v)`, and `b` has exactly three factors 2.
* Section 7.2. For the same `n`, let `R(8 n, d₀)` hold for a power of two `d₀`, and let `p` be an odd prime with
  `b d₀ ≤ 8 p` and a Hadamard matrix of order `p - 1`. Lemma 3.3 and a doubling give a Hadamard matrix of order `8 p`.
  Since `gcd(b, d₀)` divides 8, `8 p = i b + j d₀` with `i, j ≥ 0`. Adding widths gives `R(8 n, 8 p)`, and filling
  gives a Hadamard matrix of order `64 p n`.

The paper states no numbered lemma for this combination; this file joins the two passages above.

This is the algebraic step only. Four facts are hypotheses here; the paper obtains them for large parameters:
* the Hadamard matrix of order `a = 2 (Q L - u)` (in Lean `2 * ((q + 1) / 2 * (u + 2 * v) - u)`): from its
  Corollary 2.3 (p. 6);
* `R(8 n, d₀)`: from its Lemma 2.2 (p. 9);
* the Hadamard matrix of order `p - 1`: from its Corollary 2.3 (p. 9);
* the inequality `8 lcm(u, v) d₀ ≤ 8 p`: from the sizes, for all sufficiently large `x` (p. 9).
The paper's choice of parameters and its counting argument are not formalised, so Theorem 1.1 of the paper is NOT
proved here. Nothing about the number of the orders obtained is stated.

When `d₀` divides 8, the two existence conclusions, `R(8 n, 8 p)` and the Hadamard matrix of order `64 p n`, already
follow from `R(8 n, d₀)`, the oddness and primality of `p` and the matrix of order `p - 1` alone, without the
construction of section 4.3. That construction matters for `d₀ ≥ 16`, where copies of the width `d₀` alone never
reach `8 p`; this does not exclude another short argument.
The hypothesis `Odd p` follows from the others (`p = 2` would contradict `b d₀ ≤ 8 p`, as `u ≥ 3`); it is kept
to match the paper.
-/
import HC.Attack.Density.Compose31
import HC.Attack.Density.FourP

open Matrix

namespace HC.Density

namespace Assemble

/-! ### The four inputs of Lemma 3.1 (p. 6) -/

/-- `G ⊗ M` for a Hadamard matrix `G` of order `k` and a Hadamard matrix `M` of `w × w` blocks of side 4 spanned by the
units `U`: a Hadamard matrix of `m × m` blocks of side 4, `m = k w`, whose blocks are still spanned by `U`.
Used on p. 6 for `W₂ ⊗ Y_v` and `J_a ⊗ X_1`. -/
theorem exists_kron {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} {k w m : ℕ} (hm : m = k * w) (hk : HasOrder k)
    {M : Matrix (Fin w × Fin 4) (Fin w × Fin 4) ℤ} (hM : M.IsHadamard) (hU : SpanBlocks U M) :
    ∃ K : Matrix (Fin m × Fin 4) (Fin m × Fin 4) ℤ, K.IsHadamard ∧ SpanBlocks U K := by
  subst hm
  obtain ⟨G, hG⟩ := hk
  let e : Fin (k * w) ≃ Fin k × Fin w := finProdFinEquiv.symm
  exact ⟨(blockKron G M).submatrix (Prod.map e id) (Prod.map e id),
    (isHadamard_submatrix_equiv_iff (e.prodCongr (Equiv.refl (Fin 4))) (e.prodCongr (Equiv.refl (Fin 4)))).2
      (isHadamard_blockKron hG hM), (hU.kron G).submatrix e e⟩

/-- The identities between the parameters of section 4.3 (p. 6): `L ≥ 3 u`, `r = 2 v`, `a = 2 (Q L - u)`, `N = n`. -/
theorem parameters {u v q : ℕ} (huv : u ≤ v) (hq : Odd q) :
    3 * u ≤ u + 2 * v ∧ u + 2 * v - u = 2 * v ∧
      (q + 1) * (u + 2 * v) - 2 * u = 2 * ((q + 1) / 2 * (u + 2 * v) - u) ∧
      (q + 1) * (u + 2 * v) - u = q * (u + 2 * v) + 2 * v := by
  obtain ⟨m, rfl⟩ := hq
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1 + 1) * (u + 2 * v) = 2 * (m * (u + 2 * v)) + 2 * (u + 2 * v) := by ring
  have h3 : (m + 1) * (u + 2 * v) = m * (u + 2 * v) + (u + 2 * v) := by ring
  have h4 : (2 * m + 1) * (u + 2 * v) = 2 * (m * (u + 2 * v)) + (u + 2 * v) := by ring
  rw [h1, h2, h3, h4]
  omega

/-- `4 lcm(u, 2 v) = 8 lcm(u, v)` for `u` odd (p. 6: `d = [u, 2v] = 2 [u, v]`). -/
theorem four_mul_lcm {u : ℕ} (hu : Odd u) (v : ℕ) : 4 * Nat.lcm u (2 * v) = 8 * Nat.lcm u v := by
  have h : Nat.lcm u (2 * v) = 2 * Nat.lcm u v := by
    refine Nat.dvd_antisymm (Nat.lcm_dvd ((Nat.dvd_lcm_left u v).mul_left 2)
      (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right u v))) ?_
    obtain ⟨x, hx⟩ := (Dvd.intro v rfl).trans (Nat.dvd_lcm_right u (2 * v))
    rw [hx]
    refine Nat.mul_dvd_mul_left 2 (Nat.lcm_dvd ?_ ?_)
    · refine (Nat.coprime_two_right.2 hu).dvd_of_dvd_mul_left ?_
      rw [← hx]
      exact Nat.dvd_lcm_left u (2 * v)
    · refine Nat.dvd_of_mul_dvd_mul_left two_pos ?_
      rw [← hx]
      exact Nat.dvd_lcm_right u (2 * v)
  rw [h]
  ring

/-! ### Adding widths (p. 10) -/

/-- `i` copies of a width: `R(t, b)` gives `R(t, i b)`, by the first rule of Lemma 2.1 (p. 2). -/
theorem hasR_mul {t b : ℕ} (h : HasR t b) (i : ℕ) : HasR t (i * b) := by
  induction i with
  | zero =>
    have : IsEmpty (Fin (t * (0 * b))) := by
      rw [zero_mul, mul_zero]
      infer_instance
    exact ⟨0, fun x => isEmptyElim x, by ext x; exact isEmptyElim x, fun x => isEmptyElim x⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact ih.add h

/-- The choice of `i` and `j` on p. 10: if `o` is odd, `d₀` is a power of two and `8 o d₀ ≤ 8 p`, then
`8 p = i (8 o) + j d₀` with `i, j ≥ 0`. -/
theorem exists_combination {o k p : ℕ} (ho : Odd o) (h : 8 * o * 2 ^ k ≤ 8 * p) :
    ∃ i j : ℕ, 8 * p = i * (8 * o) + j * 2 ^ k := by
  rcases Nat.le_total k 3 with hk | hk
  · obtain ⟨c, hc⟩ : 2 ^ k ∣ 2 ^ 3 := pow_dvd_pow 2 hk
    exact ⟨0, c * p, by rw [zero_mul, zero_add, mul_right_comm, mul_comm c, ← hc]; norm_num⟩
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hpow : 2 ^ (3 + e) = 8 * 2 ^ e := by rw [pow_add]; norm_num
    have hco : Nat.Coprime o (2 ^ e) := (Nat.coprime_two_right.2 ho).pow_right e
    obtain ⟨x, hx0, hxp⟩ : ∃ x, (x ≡ 0 [MOD o] ∧ x ≡ p [MOD 2 ^ e]) ∧ x < o * 2 ^ e :=
      ⟨_, (Nat.chineseRemainder hco 0 p).2,
        Nat.chineseRemainder_lt_mul hco 0 p ho.pos.ne' (Nat.two_pow_pos e).ne'⟩
    rw [hpow] at h ⊢
    have h8 : 8 * o * (8 * 2 ^ e) = 64 * (o * 2 ^ e) := by ring
    have hle : x ≤ p := by omega
    obtain ⟨i, hi⟩ := (Nat.modEq_zero_iff_dvd).1 hx0.1
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 hx0.2
    refine ⟨i, j, ?_⟩
    have hp : p = o * i + 2 ^ e * j := by omega
    rw [hp]
    ring

end Assemble

open Assemble

/-! ### The resulting width (section 4.3, p. 6) -/

/-- Section 4.3 of the paper (p. 6). Let `u ≤ v` be odd, `L = u + 2 v`, and let `2 u - 1`, `2 v - 1`, `2 L - 1` be prime.
Let `q` be an odd prime, `Q = (q + 1) / 2`, and suppose there is a Hadamard matrix of order `a = 2 (Q L - u)`. Put
`n = q L + 2 v` and `b = 8 lcm(u, v)`. Then `R(8 n, b)`. -/
theorem hasR_width {u v q : ℕ} (hu : Odd u) (hv : Odd v) (huv : u ≤ v) (hpu : (2 * u - 1).Prime)
    (hpv : (2 * v - 1).Prime) (hpL : (2 * (u + 2 * v) - 1).Prime) (hq : q.Prime) (hqo : Odd q)
    (ha : HasOrder (2 * ((q + 1) / 2 * (u + 2 * v) - u))) :
    HasR (8 * (q * (u + 2 * v) + 2 * v)) (8 * Nat.lcm u v) := by
  obtain ⟨h1, h2, h3, h4⟩ := parameters (q := q) huv hqo
  have hL : Odd (u + 2 * v) := hu.add_even (even_two_mul v)
  obtain ⟨X, hX, hXs⟩ := QuatBlocks.exists_left hL hpL
  obtain ⟨Yu, hYu, hYus⟩ := QuatBlocks.exists_right hu hpu
  obtain ⟨Yv, hYv, hYvs⟩ := QuatBlocks.exists_right hv hpv
  obtain ⟨Hr, hHr, hHrs⟩ := exists_kron h2 hasOrder_two hYv hYvs
  rw [← h3] at ha
  obtain ⟨Ha, hHa, hHas⟩ := exists_kron (mul_one _).symm ha
    (QuatBlocks.formOne_isHadamard QuatBlocks.Lq_isUnits) (QuatBlocks.spanBlocks_formOne QuatBlocks.Lq)
  have h := hasR_compose hq hqo hu.pos h1 hX hHa hHr hYu (hXs.blocksCommute QuatBlocks.Lq_mul_Rq hHrs)
    (hHas.blocksCommute QuatBlocks.Lq_mul_Rq hYus)
  rw [h4, h2, four_mul_lcm hu] at h
  exact h

/-- The integer `n = q L + 2 v = 2 Q L - u` of (4.5) (p. 6) is odd. -/
theorem odd_n {u v q : ℕ} (hu : Odd u) (hq : Odd q) : Odd (q * (u + 2 * v) + 2 * v) := by
  exact (hq.mul (hu.add_even (even_two_mul v))).add_even (even_two_mul v)

/-- The width `b = 8 lcm(u, v)` has exactly three factors 2 (`2 ^ 3` divides it, `2 ^ 4` does not), and
`b ≤ 8 u v` (p. 6). -/
theorem width_valuation {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    (2 ^ 3 ∣ 8 * Nat.lcm u v ∧ ¬ 2 ^ 4 ∣ 8 * Nat.lcm u v) ∧ 8 * Nat.lcm u v ≤ 8 * u * v := by
  have ho : Odd (Nat.lcm u v) := Odd.of_dvd_nat (hu.mul hv) (Nat.lcm_dvd_mul u v)
  refine ⟨⟨⟨Nat.lcm u v, by norm_num⟩, fun h => ?_⟩, ?_⟩
  · rw [Nat.odd_iff] at ho
    omega
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.le_of_dvd (hu.mul hv).pos (Nat.lcm_dvd_mul u v))

/-! ### Filling the classes (section 7.2, pp. 9-10) -/

/-- "Adding widths and then filling" (p. 10; p. 9 for the example `40 = 24 + 16`). In the situation of section 4.3, let
also `R(8 n, d₀)` hold. If `w = i b + j d₀` with `b = 8 lcm(u, v)` and there is a Hadamard matrix of order `w`, then there is
one of order `8 n w`. -/
theorem hasOrder_of_widths {u v q d₀ : ℕ} (hu : Odd u) (hv : Odd v) (huv : u ≤ v) (hpu : (2 * u - 1).Prime)
    (hpv : (2 * v - 1).Prime) (hpL : (2 * (u + 2 * v) - 1).Prime) (hq : q.Prime) (hqo : Odd q)
    (ha : HasOrder (2 * ((q + 1) / 2 * (u + 2 * v) - u)))
    (hd : HasR (8 * (q * (u + 2 * v) + 2 * v)) d₀) (i j : ℕ)
    (hw : HasOrder (i * (8 * Nat.lcm u v) + j * d₀)) :
    HasOrder (8 * (q * (u + 2 * v) + 2 * v) * (i * (8 * Nat.lcm u v) + j * d₀)) := by
  exact ((hasR_mul (hasR_width hu hv huv hpu hpv hpL hq hqo ha) i).add (hasR_mul hd j)).fill hw

/-- The algebraic part of the proof of Theorem 1.1 of the paper (section 4.3, p. 6, and "Filling the classes", pp. 9-10).
Let `u ≤ v` be odd, `L = u + 2 v`, with `2 u - 1`, `2 v - 1`, `2 L - 1` prime; let `q` be an odd prime, `Q = (q + 1) / 2`,
`n = q L + 2 v`, `b = 8 lcm(u, v)`, and suppose there is a Hadamard matrix of order `a = 2 (Q L - u)`. Let `d₀` be a power
of two with `R(8 n, d₀)`, and `p` an odd prime with `b d₀ ≤ 8 p` and a Hadamard matrix of order `p - 1`. Then
`R(8 n, 8 p)`, there is a Hadamard matrix of order `64 p n`, and `p n` is odd. -/
theorem hasOrder_sixtyfour_mul {u v q p d₀ : ℕ} (hu : Odd u) (hv : Odd v) (huv : u ≤ v)
    (hpu : (2 * u - 1).Prime) (hpv : (2 * v - 1).Prime) (hpL : (2 * (u + 2 * v) - 1).Prime)
    (hq : q.Prime) (hqo : Odd q) (ha : HasOrder (2 * ((q + 1) / 2 * (u + 2 * v) - u)))
    (hd2 : ∃ k, d₀ = 2 ^ k) (hd : HasR (8 * (q * (u + 2 * v) + 2 * v)) d₀)
    (hp : p.Prime) (hpo : Odd p) (hle : 8 * Nat.lcm u v * d₀ ≤ 8 * p) (hH : HasOrder (p - 1)) :
    HasR (8 * (q * (u + 2 * v) + 2 * v)) (8 * p) ∧
      HasOrder (64 * (p * (q * (u + 2 * v) + 2 * v))) ∧ Odd (p * (q * (u + 2 * v) + 2 * v)) := by
  obtain ⟨k, rfl⟩ := hd2
  have ho : Odd (Nat.lcm u v) := Odd.of_dvd_nat (hu.mul hv) (Nat.lcm_dvd_mul u v)
  obtain ⟨i, j, hij⟩ := exists_combination ho hle
  have hR : HasR (8 * (q * (u + 2 * v) + 2 * v)) (8 * p) := by
    rw [hij]
    exact (hasR_mul (hasR_width hu hv huv hpu hpv hpL hq hqo ha) i).add (hasR_mul hd j)
  have h8 : HasOrder (8 * p) := by
    have h := hasOrder_two.mul (hasOrder_four_mul_prime hp hpo hH)
    rwa [← mul_assoc] at h
  refine ⟨hR, ?_, hpo.mul (odd_n hu hqo)⟩
  have h := hR.fill h8
  have e : 8 * (q * (u + 2 * v) + 2 * v) * (8 * p) = 64 * (p * (q * (u + 2 * v) + 2 * v)) := by ring
  rwa [e] at h

end HC.Density
