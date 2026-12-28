/-
A weighted construction of partial Hadamard matrices and a bound on its deficit.

Data: `±1` vectors `x c` of length `t` and weights `d c` (`c < C`) with `∑ c, d_c x_c x_cᵀ = n I_t`.
* Lemma W: if every `d c` is the length of an `h`-row partial Hadamard matrix, then `HasPartial (t * h) n`.
* Claim 1: `d c * t ≤ n`.
* Theorem B, case (N): if `t < C`, all `d c ≥ h` and some `d c > h`, the deficit `δ = n - t h` has `n ≤ δ²`.
* Cases (P1) `C = t` and (P2) all `d c = h`: the product types. They need `0 < n`, resp. `0 < h`
  (automatic on paper, where the weights are positive); see the example with `n = 0` at the end.
-/
import HC.Statements

open Matrix

namespace HC.Partial

/-- A `±1` matrix with orthogonal rows on arbitrary finite index types gives `HasPartial`. -/
theorem hasPartial_of_fintype {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℤ) {r n : ℕ} (hr : Fintype.card ι = r) (hn : Fintype.card κ = n)
    (hpm : PM M) (hM : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) : HasPartial r n := by
  let e := Fintype.equivFinOfCardEq hr
  let f := Fintype.equivFinOfCardEq hn
  refine ⟨M.submatrix e.symm f.symm, fun i j => hpm _ _, ?_⟩
  rw [transpose_submatrix, submatrix_mul_equiv, hM]
  ext i j
  rw [submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [e.symm.injective.eq_iff]

variable {t h n C : ℕ} (x : Fin C → Fin t → ℤ) (d : Fin C → ℕ)

/-- The weights add up to `n`. -/
theorem sum_weights (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (ht : 0 < t) : ∑ c, d c = n := by
  have e := hsum ⟨0, ht⟩ ⟨0, ht⟩
  rw [ite_eq_left rfl] at e
  have e2 : ∀ c, (d c : ℤ) * x c ⟨0, ht⟩ * x c ⟨0, ht⟩ = d c := fun c => by
    rcases hx c ⟨0, ht⟩ with h1 | h1 <;> rw [h1] <;> ring
  simp only [e2] at e
  exact_mod_cast e

/-- Lemma W: the matrix `[P_1 ⊗ x_1 | ... | P_C ⊗ x_C]`. -/
theorem hasPartial_of_weighted (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (hP : ∀ c, HasPartial h (d c)) : HasPartial (t * h) n := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.zero_mul]
    exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by ext i; exact i.elim0⟩
  choose P hpm hPP using hP
  have hrow : ∀ c a b, ∑ k, P c a k * P c b k = if a = b then (d c : ℤ) else 0 := by
    intro c a b
    have e := congrFun (congrFun (hPP c) a) b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simpa using e
  let M : Matrix (Fin t × Fin h) (Σ c, Fin (d c)) ℤ := fun p q => P q.1 p.2 q.2 * x q.1 p.1
  refine hasPartial_of_fintype M (by simp) (by simp [sum_weights x d hx hsum ht]) ?_ ?_
  · rintro ⟨i, a⟩ ⟨c, k⟩
    change P c a k * x c i = 1 ∨ P c a k * x c i = -1
    rcases hpm c a k with h1 | h1 <;> rcases hx c i with h2 | h2 <;> rw [h1, h2] <;> simp
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sigma]
    have e : ∀ c, ∑ k, M (i, a) ⟨c, k⟩ * Mᵀ ⟨c, k⟩ (j, b)
        = (if a = b then 1 else 0) * ((d c : ℤ) * x c i * x c j) := by
      intro c
      have e1 : ∀ k, M (i, a) ⟨c, k⟩ * Mᵀ ⟨c, k⟩ (j, b)
          = P c a k * P c b k * (x c i * x c j) := fun k => by
        change P c a k * x c i * (P c b k * x c j) = _
        ring
      simp only [e1, ← Finset.sum_mul, hrow]
      split_ifs <;> ring
    simp only [e, ← Finset.mul_sum, hsum, Prod.mk.injEq]
    by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

/-- The quadratic form of `∑ d_c x_c x_cᵀ = n I`. -/
theorem weighted_quadratic
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (y : Fin t → ℤ) :
    ∑ c, (d c : ℤ) * ((∑ i, x c i * y i) * ∑ i, x c i * y i) = n * ∑ i, y i * y i := by
  have e : ∀ c, (d c : ℤ) * ((∑ i, x c i * y i) * ∑ i, x c i * y i)
      = ∑ i, ∑ j, y i * y j * ((d c : ℤ) * x c i * x c j) := by
    intro c
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hsum]
  simp [mul_comm]

/-- Claim 1: every weight is at most `n / t`. -/
theorem weight_mul_le (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (ht : 0 < t) (c : Fin C) : d c * t ≤ n := by
  have e := weighted_quadratic x d hsum (x c)
  have e1 : ∑ i, x c i * x c i = (t : ℤ) := by
    have : ∀ i, x c i * x c i = 1 := fun i => by rcases hx c i with h1 | h1 <;> rw [h1] <;> rfl
    simp [this]
  have e2 := Finset.single_le_sum
    (f := fun c' => (d c' : ℤ) * ((∑ i, x c' i * x c i) * ∑ i, x c' i * x c i))
    (fun c' _ => mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ c)
  rw [e] at e2
  simp only [e1] at e2
  rw [← mul_assoc] at e2
  exact_mod_cast le_of_mul_le_mul_right e2 (by exact_mod_cast ht : (0 : ℤ) < t)

/-- Theorem B, case (N), the barrier: outside the product types the deficit `δ = n - t h` has `n ≤ δ²`. -/
theorem deficit_sq_ge (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (ht : 0 < t) (hd : ∀ c, h ≤ d c) (hC : t < C) (hbig : ∃ c, h < d c) :
    t * h ≤ n ∧ n ≤ (n - t * h) ^ 2 := by
  obtain ⟨c, hc⟩ := hbig
  have h1 : C * h < n := by
    rw [← sum_weights x d hx hsum ht]
    simpa using Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Fin C => h) (g := d)
      (fun c _ => hd c) ⟨c, Finset.mem_univ c, hc⟩
  have h2 : (t + 1) * h ≤ C * h := Nat.mul_le_mul_right h hC
  have h3 : (h + 1) * t ≤ n := (Nat.mul_le_mul_right t hc).trans (weight_mul_le x d hx hsum ht c)
  obtain ⟨δ, rfl⟩ : ∃ δ, n = t * h + δ := Nat.exists_eq_add_of_le (by nlinarith)
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_sub_cancel_left]
  have h4 : t ≤ δ := by nlinarith
  have h5 : h + 1 ≤ δ := by nlinarith
  nlinarith [Nat.mul_le_mul h4 h5]

/-- `X (D Xᵀ / n) = 1` over `ℚ`, where `X` has columns `x c`. -/
theorem weighted_mul_eq_one
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (hn : 0 < n) :
    (Matrix.of fun (i : Fin t) (c : Fin C) => (x c i : ℚ)) *
      (Matrix.of fun (c : Fin C) (j : Fin t) => (d c : ℚ) * x c j / n) = 1 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j
  have e : ∑ c, (d c : ℚ) * x c i * x c j = if i = j then (n : ℚ) else 0 := by
    exact_mod_cast hsum i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e1 : ∀ c, (x c i : ℚ) * ((d c : ℚ) * x c j / n) = (d c : ℚ) * x c i * x c j / n :=
    fun c => by ring
  simp only [Matrix.of_apply, e1, ← Finset.sum_div, e]
  split_ifs <;> simp [hn']

/-- At least `t` vectors are needed. -/
theorem le_card
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (hn : 0 < n) : t ≤ C := by
  have e := congrArg Matrix.rank (weighted_mul_eq_one x d hsum hn)
  rw [Matrix.rank_one, Fintype.card_fin] at e
  rw [← e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Theorem B, case (P1): if `C = t`, all weights are `n / t` and the `x c` form a Hadamard matrix. -/
theorem weights_eq_of_square (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (hn : 0 < n) (hC : C = t) :
    (∀ c, d c * t = n) ∧ ∀ c c', ∑ i, x c i * x c' i = if c = c' then (t : ℤ) else 0 := by
  subst hC
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ c c', (d c : ℤ) * ∑ i, x c i * x c' i = if c = c' then (n : ℤ) else 0 := by
    intro c c'
    have e0 := mul_eq_one_comm.mp (weighted_mul_eq_one x d hsum hn)
    have e := congrFun (congrFun e0 c) c'
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    have e1 : ∀ i, (d c : ℚ) * x c i / n * x c' i = (d c : ℚ) * (x c i * x c' i) / n :=
      fun i => by ring
    simp only [Matrix.of_apply, e1, ← Finset.sum_div, ← Finset.mul_sum] at e
    rw [div_eq_iff hn', ite_mul, one_mul, zero_mul] at e
    exact_mod_cast e
  have hdiag : ∀ c, ∑ i, x c i * x c i = (C : ℤ) := by
    intro c
    have : ∀ i, x c i * x c i = 1 := fun i => by rcases hx c i with h1 | h1 <;> rw [h1] <;> rfl
    simp [this]
  have hw : ∀ c, d c * C = n := by
    intro c
    have e := key c c
    rw [hdiag, ite_eq_left rfl] at e
    exact_mod_cast e
  refine ⟨hw, fun c c' => ?_⟩
  by_cases hcc : c = c'
  · subst hcc
    rw [ite_eq_left rfl, hdiag]
  · have e := key c c'
    rw [ite_eq_right hcc] at e ⊢
    refine (mul_eq_zero.mp e).resolve_left fun h0 => ?_
    have h1 := hw c
    rw [Int.natCast_eq_zero.mp h0, Nat.zero_mul] at h1
    omega

/-- Theorem B, case (P2): if all weights are `h`, the `x c` are the columns of a `t × C` partial Hadamard
matrix, with `C h = n`. -/
theorem gram_of_const (hx : ∀ c i, x c i = 1 ∨ x c i = -1)
    (hsum : ∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then (n : ℤ) else 0)
    (ht : 0 < t) (hh : 0 < h) (hd : ∀ c, d c = h) :
    C * h = n ∧ ∀ i j, ∑ c, x c i * x c j = if i = j then (C : ℤ) else 0 := by
  have h1 : C * h = n := by
    rw [← sum_weights x d hx hsum ht]
    simp [hd]
  refine ⟨h1, fun i j => ?_⟩
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have e := hsum i j
  simp only [hd, mul_assoc, ← Finset.mul_sum] at e
  refine mul_left_cancel₀ hh' (e.trans ?_)
  rw [← h1]
  split_ifs <;> push_cast <;> ring

/-- Non-vacuity of the data (`t = C = 2`, Hadamard matrix of order 2, weights `1, 1`), through Lemma W. -/
example : HasPartial (2 * 1) 2 :=
  hasPartial_of_weighted (C := 2) ![![1, 1], ![1, -1]] ![1, 1] (by decide) (by decide)
    fun c => by
      have h1 : ∀ c : Fin 2, (![1, 1] : Fin 2 → ℕ) c = 1 := by decide
      rw [h1 c]
      exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by decide⟩

/-- Non-vacuity of the barrier: `t = 1`, `C = 2`, `h = 1`, weights `1, 2`, `n = 3`; here `δ = 2`. -/
example : 1 * 1 ≤ 3 ∧ 3 ≤ (3 - 1 * 1) ^ 2 :=
  deficit_sq_ge (t := 1) (C := 2) (fun _ _ => 1) ![1, 2] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `0 < n` is needed in (P1): with zero weights and `n = 0` the vectors need not be orthogonal. -/
example : ∃ (x : Fin 2 → Fin 2 → ℤ) (d : Fin 2 → ℕ), (∀ c i, x c i = 1 ∨ x c i = -1) ∧
    (∀ i j, ∑ c, (d c : ℤ) * x c i * x c j = if i = j then ((0 : ℕ) : ℤ) else 0) ∧
    ¬ ∀ c c', ∑ i, x c i * x c' i = if c = c' then ((2 : ℕ) : ℤ) else 0 :=
  ⟨fun _ _ => 1, fun _ => 0, by decide, by decide, by decide⟩

end HC.Partial

/-- info: 'HC.Partial.hasPartial_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Partial.hasPartial_of_weighted

/-- info: 'HC.Partial.deficit_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Partial.deficit_sq_ge
