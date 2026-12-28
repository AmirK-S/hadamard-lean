/-
A lower bound on the order of a cell. This is a small obstruction about one kind of transfer, the transfers of the
cell type. Its scope is the system described next, and nothing wider.
A cell system of width `k` and order `D` is a family of `k ^ 2` matrices `M a b` of order `D` with entries 0, 1, -1,
whose supports partition the square, with `M a b (M c d)ᵀ = 0` for `b ≠ d`, `M a b (M c b)ᵀ = G a c` independent of
`b`, `∑ a, G a a` scalar, together with a skew matrix `Q` (zero diagonal, signs elsewhere, `Q * Q = -(D - 1)`) which
anticommutes with every `M a b`.
This file shows `D (D ^ 2 - k ^ 2) ≥ k ^ 3 (D - 1)` over the integers, and `D ^ 2 > k ^ 3` when `k ≥ 2` and `D ≥ 1`.
The corollary needs `D ≥ 1`: at `D = 0` the matrices have no row and no column, so every hypothesis holds, while
`0 > k ^ 3` is false (`cellSystem_order_zero`).
The system is not empty: the cell of order 256 of Cell256.lean is a cell system of width 2.
Source: the bound and its proof are from this project (Dec 2026). The notion of cell comes from Puniru, "Real Hadamard
orders with a prescribed odd part", working paper v1.0, 23 Dec 2026, Part IV, where the width is 2.
Not claimed: that the bound is reached; anything on systems with entries of other sizes, with supports that do not
fill the square, or on transfers which are not linear in the packet. The consequence for exponents of skew Hadamard
orders is not stated in this file.
Proof: with `U = ∑ a, M a a` one has `U Uᵀ = g`, `D = k g`, and `E = G a a` satisfies `E E = g E`, `trace E = g ^ 2`.
`Q` commutes with `E`. `E` vanishes outside `R × R`, `R` the set of nonzero rows of `M a a`, and `|R| ≤ g ^ 2`.
The sum of the squares of `Q E - g Q` over `R × R` is nonnegative, which gives `g (D - 1) ≤ |R| (|R| - 1)`.
-/
import HC.Attack.SkewLinear.Cell256

open Matrix

namespace HC.SkewLinear

/-- A cell system of width `k` and order `D`, with block products `G` and skew core `Q`. -/
structure CellSystem (k D : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Fin k → Fin k → Matrix κ κ ℤ) (G : Fin k → Fin k → Matrix κ κ ℤ) (Q : Matrix κ κ ℤ) : Prop where
  /-- the matrices have order `D` -/
  card : Fintype.card κ = D
  /-- entries 0, 1, -1 -/
  entry : ∀ a b p q, M a b p q = 0 ∨ M a b p q = 1 ∨ M a b p q = -1
  /-- the supports partition the square -/
  part : ∀ p q, ∃! ab : Fin k × Fin k, M ab.1 ab.2 p q ≠ 0
  /-- different second indices: product zero -/
  orth : ∀ a b c d, b ≠ d → M a b * (M c d)ᵀ = 0
  /-- equal second indices: the product does not depend on that index -/
  gram : ∀ a b c, M a b * (M c b)ᵀ = G a c
  /-- the sum of the diagonal blocks is a scalar matrix -/
  tot : ∃ g : ℤ, ∑ a, G a a = g • (1 : Matrix κ κ ℤ)
  /-- `Q` is skew -/
  skew : Qᵀ = -Q
  /-- zero diagonal -/
  diag : ∀ p, Q p p = 0
  /-- signs off the diagonal -/
  pm : ∀ p q, p ≠ q → Q p q = 1 ∨ Q p q = -1
  /-- `Q * Q = -(D - 1)` -/
  sq : Q * Q = (-((D : ℤ) - 1)) • (1 : Matrix κ κ ℤ)
  /-- `Q` anticommutes with every `M a b` -/
  anti : ∀ a b, Q * M a b = -(M a b * Q)

namespace CellSystem

variable {k D : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {M : Fin k → Fin k → Matrix κ κ ℤ} {G : Fin k → Fin k → Matrix κ κ ℤ} {Q : Matrix κ κ ℤ}

/-- The squares of the entries at one place sum to 1. -/
theorem sum_sq (h : CellSystem k D M G Q) (p q : κ) : ∑ a, ∑ b, M a b p q * M a b p q = 1 := by
  obtain ⟨ab, h1, h2⟩ := h.part p q
  rw [← Fintype.sum_prod_type' (f := fun a b => M a b p q * M a b p q), Finset.sum_eq_single ab]
  · rcases h.entry ab.1 ab.2 p q with h0 | h0 | h0
    · exact absurd h0 h1
    · rw [h0]; norm_num
    · rw [h0]; norm_num
  · intro x _ hx
    have h0 : M x.1 x.2 p q = 0 := by
      by_contra h0
      exact hx (h2 x h0)
    rw [h0, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- `D = k g`, by counting the entries of one row. -/
theorem order_eq (h : CellSystem k D M G Q) [Nonempty κ] {g : ℤ}
    (hg : ∑ a, G a a = g • (1 : Matrix κ κ ℤ)) : (D : ℤ) = k * g := by
  obtain ⟨p⟩ := ‹Nonempty κ›
  have h1 : ∀ a b, ∑ q, M a b p q * M a b p q = G a a p p := by
    intro a b
    rw [← h.gram a b a, Matrix.mul_apply]
    rfl
  have h2 : ∑ a, G a a p p = g := by
    have h3 := congrFun (congrFun hg p) p
    rwa [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  have h4 : ∑ q : κ, ∑ a, ∑ b, M a b p q * M a b p q = (D : ℤ) := by
    rw [Finset.sum_congr rfl fun q _ => h.sum_sq p q]
    simp [h.card]
  rw [← h4, Finset.sum_comm, ← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h1 a b]
  simp

theorem G_transpose (h : CellSystem k D M G Q) (a c : Fin k) : (G a c)ᵀ = G c a := by
  rw [← h.gram a a c, ← h.gram c a a, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `M a b Uᵀ = G a b` for `U = ∑ c, M c c`. -/
theorem mul_U (h : CellSystem k D M G Q) (a b : Fin k) : M a b * (∑ c, M c c)ᵀ = G a b := by
  rw [Matrix.transpose_sum, Finset.mul_sum, Finset.sum_eq_single b]
  · exact h.gram a b b
  · intro c _ hc; exact h.orth a b c c (Ne.symm hc)
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- `Uᵀ U = g`. -/
theorem U_gram (h : CellSystem k D M G Q) {g : ℤ} (hg0 : g ≠ 0)
    (hg : ∑ a, G a a = g • (1 : Matrix κ κ ℤ)) :
    (∑ c, M c c)ᵀ * (∑ c, M c c) = g • (1 : Matrix κ κ ℤ) := by
  have hU : (∑ c, M c c) * (∑ c, M c c)ᵀ = g • (1 : Matrix κ κ ℤ) := by
    rw [Finset.sum_mul, ← hg]
    exact Finset.sum_congr rfl fun a _ => h.mul_U a a
  generalize (∑ c, M c c) = U at hU ⊢
  have hdet : IsRegular (U.det * (Uᵀ).det) := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    rw [h1]
    exact (IsRegular.of_ne_zero hg0).pow _
  have hreg : IsLeftRegular U := (Matrix.isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  exact hreg <| show U * (Uᵀ * U) = U * (g • (1 : Matrix κ κ ℤ)) by
    rw [← mul_assoc, hU, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- The matrix unit relation `G a b G b a = g G a a`. -/
theorem G_mul (h : CellSystem k D M G Q) {g : ℤ} (hg0 : g ≠ 0)
    (hg : ∑ a, G a a = g • (1 : Matrix κ κ ℤ)) (a b : Fin k) : G a b * G b a = g • G a a := by
  have h1 : G b a = (∑ c, M c c) * (M a b)ᵀ := by
    rw [← h.G_transpose a b, ← h.mul_U a b, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1, ← h.mul_U a b, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (M a b)ᵀ, h.U_gram hg0 hg,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, h.gram]

/-- `trace (G a a) = g ^ 2`. -/
theorem trace_G (h : CellSystem k D M G Q) [Nonempty κ] {g : ℤ} (hg0 : g ≠ 0)
    (hg : ∑ a, G a a = g • (1 : Matrix κ κ ℤ)) (a : Fin k) : (G a a).trace = g ^ 2 := by
  have h1 : ∀ b, (G b b).trace = (G a a).trace := by
    intro b
    have h2 := Matrix.trace_mul_comm (G b a) (G a b)
    rw [h.G_mul hg0 hg, h.G_mul hg0 hg, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h2
    exact mul_left_cancel₀ hg0 h2
  have h3 := congrArg Matrix.trace hg
  rw [Matrix.trace_sum, Finset.sum_congr rfl fun b _ => h1 b, Matrix.trace_smul, Matrix.trace_one, h.card,
    h.order_eq hg] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at h3
  have hk : (k : ℤ) ≠ 0 := by
    have := a.pos
    exact_mod_cast this.ne'
  refine mul_left_cancel₀ hk ?_
  rw [h3]; ring

/-- `Q` commutes with every `G a c`. -/
theorem Q_comm (h : CellSystem k D M G Q) (a c : Fin k) : Q * G a c = G a c * Q := by
  have h1 : (M c a)ᵀ * Q = -(Q * (M c a)ᵀ) := by
    have h2 := congrArg Matrix.transpose (h.anti c a)
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, h.skew, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg] at h2
    rw [← h2, neg_neg]
  rw [← h.gram a a c, ← Matrix.mul_assoc, h.anti, Matrix.mul_assoc (M a a) _ Q, h1, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- The count on the nonzero rows of one `M a a`: some `r` with `0 ≤ r ≤ g ^ 2` has `g (D - 1) ≤ r (r - 1)`. -/
theorem exists_rows (h : CellSystem k D M G Q) [Nonempty κ] {g : ℤ} (hg0 : 0 < g)
    (hg : ∑ a, G a a = g • (1 : Matrix κ κ ℤ)) (a : Fin k) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ g ^ 2 ∧ g * ((D : ℤ) - 1) ≤ r * (r - 1) := by
  classical
  let R : Finset κ := Finset.univ.filter fun p => ∃ q, M a a p q ≠ 0
  have hR : ∀ p, p ∉ R → ∀ q, M a a p q = 0 := by
    intro p hp q
    by_contra h0
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, h0⟩)
  have htr := h.trace_G hg0.ne' hg a
  have hE2 := h.G_mul hg0.ne' hg a a
  have hEt := h.G_transpose a a
  have hQE := h.Q_comm a a
  have hrow : ∀ p, p ∉ R → ∀ q, G a a p q = 0 := by
    intro p hp q
    rw [← h.gram a a a, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [hR p hp x, zero_mul]
  have hcol : ∀ q, q ∉ R → ∀ p, G a a p q = 0 := by
    intro q hq p
    have h1 := hrow q hq p
    rwa [← hEt, Matrix.transpose_apply] at h1
  refine ⟨R.card, Int.natCast_nonneg _, ?_, ?_⟩
  · -- every nonzero row has an entry of square 1
    rw [← htr, Matrix.trace]
    have h1 : ∀ p, (if p ∈ R then (1 : ℤ) else 0) ≤ (G a a).diag p := by
      intro p
      have h2 : (G a a).diag p = ∑ q, M a a p q * M a a p q := by
        rw [Matrix.diag_apply, ← h.gram a a a, Matrix.mul_apply]
        rfl
      rw [h2]
      split
      · rename_i hp
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hp).2
        have h3 : M a a p q * M a a p q = 1 := by
          rcases h.entry a a p q with h0 | h0 | h0
          · exact absurd h0 hq
          · rw [h0]; norm_num
          · rw [h0]; norm_num
        rw [← h3]
        exact Finset.single_le_sum (f := fun q => M a a p q * M a a p q)
          (fun x _ => mul_self_nonneg _) (Finset.mem_univ q)
      · exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
    calc (R.card : ℤ) = ∑ p, (if p ∈ R then (1 : ℤ) else 0) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => h1 p
  · obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℤ, Y = Q * G a a := ⟨_, rfl⟩
    have hY' : Y = G a a * Q := hY.trans hQE
    have hY1 : ∀ p, p ∉ R → ∀ q, Y p q = 0 := by
      intro p hp q
      rw [hY', Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [hrow p hp x, zero_mul]
    have hY2 : ∀ q, q ∉ R → ∀ p, Y p q = 0 := by
      intro q hq p
      rw [hY, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [hcol q hq x, mul_zero]
    -- sums of products of entries, as traces
    have hsum : ∀ X Z : Matrix κ κ ℤ, ∑ p, ∑ q, X p q * Z p q = (X * Zᵀ).trace := by
      intro X Z
      simp [Matrix.trace, Matrix.mul_apply]
    have hres : ∀ Z : Matrix κ κ ℤ, ∑ p ∈ R, ∑ q ∈ R, Y p q * Z p q = ∑ p, ∑ q, Y p q * Z p q := by
      intro Z
      rw [Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_subset (Finset.subset_univ R) ?_
        intro q _ hq
        rw [hY2 q hq p, zero_mul]
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ => by rw [hY1 p hp q, zero_mul]
    have hYQ : ∑ p ∈ R, ∑ q ∈ R, Y p q * Q p q = ((D : ℤ) - 1) * g ^ 2 := by
      rw [hres, hsum, h.skew, hY', Matrix.mul_neg, Matrix.mul_assoc, h.sq, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_neg, Matrix.trace_smul, htr, smul_eq_mul]
      ring
    have hYY : ∑ p ∈ R, ∑ q ∈ R, Y p q * Y p q = ((D : ℤ) - 1) * g ^ 3 := by
      have h1 : Y * Yᵀ = (((D : ℤ) - 1) * g) • G a a := by
        have h2 : Yᵀ = -(Q * G a a) := by
          rw [hY', Matrix.transpose_mul, h.skew, hEt, Matrix.neg_mul]
        rw [h2, hY', Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, h.sq, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_smul, hE2, smul_smul, ← neg_smul]
        congr 1
        ring
      rw [hres, hsum, h1, Matrix.trace_smul, htr, smul_eq_mul]
      ring
    have hQQ : ∑ p ∈ R, ∑ q ∈ R, Q p q * Q p q = (R.card : ℤ) * ((R.card : ℤ) - 1) := by
      have h1 : ∀ p q, Q p q * Q p q = 1 - (if p = q then 1 else 0) := by
        intro p q
        split
        · rename_i hpq
          rw [← hpq, h.diag]; norm_num
        · rename_i hpq
          rcases h.pm p q hpq with h0 | h0 <;> rw [h0] <;> norm_num
      have h2 : ∀ p ∈ R, ∑ q ∈ R, Q p q * Q p q = (R.card : ℤ) - 1 := by
        intro p hp
        rw [Finset.sum_congr rfl fun q _ => h1 p q, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hp]
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 ≤ ∑ p ∈ R, ∑ q ∈ R, (Y p q - g * Q p q) * (Y p q - g * Q p q) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_self_nonneg _
    have hexp : ∑ p ∈ R, ∑ q ∈ R, (Y p q - g * Q p q) * (Y p q - g * Q p q) =
        ∑ p ∈ R, ∑ q ∈ R, Y p q * Y p q - 2 * g * ∑ p ∈ R, ∑ q ∈ R, Y p q * Q p q
          + g ^ 2 * ∑ p ∈ R, ∑ q ∈ R, Q p q * Q p q := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp, hYY, hYQ, hQQ] at hpos
    have h3 : 0 ≤ g ^ 2 * ((R.card : ℤ) * ((R.card : ℤ) - 1) - g * ((D : ℤ) - 1)) := by
      calc (0 : ℤ) ≤ _ := hpos
        _ = _ := by ring
    have h4 := nonneg_of_mul_nonneg_right h3 (by positivity)
    linarith

/-- The bound for every width `k` (the hypothesis `k ≥ 2` is not needed for this form). -/
theorem bound_any_width (h : CellSystem k D M G Q) :
    (k : ℤ) ^ 3 * ((D : ℤ) - 1) ≤ (D : ℤ) * ((D : ℤ) ^ 2 - (k : ℤ) ^ 2) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : D = 0 := by rw [← h.card, Fintype.card_eq_zero]
    subst h0
    have : (0 : ℤ) ≤ (k : ℤ) ^ 3 := by positivity
    push_cast
    linarith
  obtain ⟨g, hg⟩ := h.tot
  have hD := h.order_eq hg
  have hDpos : (0 : ℤ) < D := by
    rw [← h.card]
    exact_mod_cast Fintype.card_pos
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  have hg0 : 0 < g := by
    rw [hD] at hDpos
    by_contra hc
    exact absurd hDpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hk0 (not_lt.mp hc)))
  obtain ⟨p⟩ := id hκ
  obtain ⟨ab, -, -⟩ := h.part p p
  obtain ⟨r, hr0, hr, hle⟩ := h.exists_rows hg0 hg ab.1
  have h1 : r * (r - 1) ≤ g ^ 2 * (g ^ 2 - 1) := by
    have hg1 : 1 ≤ g ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ g ^ 2 + r - 1 by linarith)]
  have h2 : 0 ≤ g * (g * (g ^ 2 - 1) - ((D : ℤ) - 1)) := by nlinarith
  have h3 : 0 ≤ g * (g ^ 2 - 1) - ((D : ℤ) - 1) := nonneg_of_mul_nonneg_right h2 hg0
  have h4 := mul_nonneg (pow_nonneg hk0 3) h3
  have h5 : (D : ℤ) * ((D : ℤ) ^ 2 - (k : ℤ) ^ 2) = (k : ℤ) ^ 3 * (g * (g ^ 2 - 1)) := by
    rw [hD]; ring
  rw [h5]
  linarith

end CellSystem

/-- **Lower bound for a cell system** of width `k ≥ 2` and order `D`: `D (D ^ 2 - k ^ 2) ≥ k ^ 3 (D - 1)`, over the
integers. -/
theorem cell_bound {k D : ℕ} (_hk : 2 ≤ k) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M G : Fin k → Fin k → Matrix κ κ ℤ} {Q : Matrix κ κ ℤ} (h : CellSystem k D M G Q) :
    (D : ℤ) * ((D : ℤ) ^ 2 - (k : ℤ) ^ 2) ≥ (k : ℤ) ^ 3 * ((D : ℤ) - 1) :=
  h.bound_any_width

/-- **Corollary**: `D ^ 2 > k ^ 3`, for `k ≥ 2` and matrices of positive order. -/
theorem cell_bound_sq {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M G : Fin k → Fin k → Matrix κ κ ℤ} {Q : Matrix κ κ ℤ} (h : CellSystem k D M G Q) :
    D ^ 2 > k ^ 3 := by
  have h1 := cell_bound hk h
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  suffices h2 : (k : ℤ) ^ 3 < (D : ℤ) ^ 2 by exact_mod_cast h2
  generalize (k : ℤ) = x at h1 hk' ⊢
  generalize (D : ℤ) = y at h1 hD' ⊢
  -- we show `x < y`
  have hxy : x < y := by
    by_contra hc
    have h3 : y * (y ^ 2 - x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    have h4 : 0 < x ^ 3 := by positivity
    have h5 : y = 1 := by nlinarith
    subst h5
    nlinarith
  have h6 : 0 < y * (y ^ 2 - x ^ 3) := by nlinarith [mul_pos (show 0 < x ^ 2 by positivity) (sub_pos.mpr hxy)]
  have h7 : 0 < y ^ 2 - x ^ 3 := (mul_pos_iff_of_pos_left (by linarith)).mp h6
  linarith

/-- Matrices of order 0 satisfy all the hypotheses, for every `k`, because there is no row and no column. So `1 ≤ D` cannot be dropped in `cell_bound_sq`. -/
theorem cellSystem_order_zero (k : ℕ) :
    CellSystem k 0 (κ := Fin 0) (fun _ _ => 0) (fun _ _ => 0) 0 where
  card := by simp
  entry := fun _ _ p => p.elim0
  part := fun p => p.elim0
  orth := fun _ _ _ _ _ => Subsingleton.elim _ _
  gram := fun _ _ _ => Subsingleton.elim _ _
  tot := ⟨0, Subsingleton.elim _ _⟩
  skew := Subsingleton.elim _ _
  diag := fun p => p.elim0
  pm := fun p => p.elim0
  sq := Subsingleton.elim _ _
  anti := fun _ _ => Subsingleton.elim _ _

/-- Negative control: the corollary fails at order 0, although the hypotheses hold there. -/
example : CellSystem 2 0 (κ := Fin 0) (fun _ _ => 0) (fun _ _ => 0) 0 ∧ ¬ (0 ^ 2 > 2 ^ 3) :=
  ⟨cellSystem_order_zero 2, by norm_num⟩

/-- Width 1, order 1: the hypotheses hold and `1 ^ 2 > 1 ^ 3` fails. So `2 ≤ k` cannot be dropped in
`cell_bound_sq`. -/
theorem cellSystem_one_one :
    CellSystem 1 1 (κ := Fin 1) (fun _ _ => 1) (fun _ _ => 1) 0 where
  card := by simp
  entry := fun _ _ p q => Or.inr (Or.inl (by rw [Subsingleton.elim p q, Matrix.one_apply_eq]))
  part := fun p q => ⟨(0, 0), by
    change (1 : Matrix (Fin 1) (Fin 1) ℤ) p q ≠ 0
    rw [Subsingleton.elim p q, Matrix.one_apply_eq]
    exact one_ne_zero, fun _ _ => Subsingleton.elim _ _⟩
  orth := by decide
  gram := by decide
  tot := ⟨1, by decide⟩
  skew := by decide
  diag := by decide
  pm := fun p q h => absurd (Subsingleton.elim p q) h
  sq := by decide
  anti := by decide

/-- Every cell of the library (`CellD`, General.lean) is a cell system of width 2. -/
theorem CellD.cellSystem {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (C : CellD d κ) :
    CellSystem 2 d C.M C.G C.Q where
  card := C.card
  entry a b p q := by
    obtain ⟨i, j, h1, h2⟩ := C.cover p q
    by_cases h : a = i ∧ b = j
    · rw [h.1, h.2]; exact Or.inr h1
    · exact Or.inl (h2 a b (by tauto))
  part p q := by
    obtain ⟨i, j, h1, h2⟩ := C.cover p q
    refine ⟨(i, j), ?_, ?_⟩
    · change C.M i j p q ≠ 0
      omega
    · rintro ⟨a, b⟩ hab
      by_contra h
      exact hab (h2 a b (by simp only [Prod.mk.injEq] at h; tauto))
  orth a b c e hbe := by rw [C.gram, ite_eq_right hbe]
  gram a b c := by rw [C.gram, ite_eq_left rfl]
  tot := ⟨((d / 2 : ℕ) : ℤ), by rw [Fin.sum_univ_two]; exact C.tot⟩
  skew := C.frame.skew
  diag := C.frame.diag
  pm := C.frame.pm
  sq := C.frame.sq
  anti := C.QM

/-- **The hypotheses hold together with `k = 2`**: the cell of order 256. -/
theorem cellSystem_two_256 : CellSystem 2 256 cell256.M cell256.G cell256.Q :=
  cell256.cellSystem

end HC.SkewLinear

/-- info: 'HC.SkewLinear.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.cell_bound

/-- info: 'HC.SkewLinear.cell_bound_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.cell_bound_sq

/-- info: 'HC.SkewLinear.cellSystem_two_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.cellSystem_two_256
