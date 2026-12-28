/-
The R(t, b) calculus of C. Young, hexagonmath 2612.08633 v1, p. 2: the definition and Lemma 2.1.
This file is a port of published statements.





`IsR W`: `W` has entries 0, 1, -1; its columns are indexed by (label, position); `W Wᵀ = t I` with `t` the number
of labels; in every row, every label carries exactly one nonzero entry. `IsR` does not ask `W` to be square.
`HasR t b`: such a `W` exists, square of order `t * b`, with `t` labels and `b` positions per label.
(The paper labels the columns by a map and remarks that every label then has exactly `b` columns; here this is
built into the index type `Fin t × Fin b`. That remark of the paper is not formalised.)

* `hasR_one_iff`: an `R(t, 1)` is a Hadamard matrix of order `t`.
* `hasR_one_left`: `R(1, b)` always exists.
* `HasR.add` (Lemma 2.1 (1)): `R(t, b)` and `R(t, d)` give `R(t, b + d)`.
* `HasR.fill` (Lemma 2.1 (2)): `R(t, b)` and a Hadamard matrix of order `b` give a Hadamard matrix of order `t * b`.
* `isR_of_pairs` (Lemma 2.1 (3)): pairing.
Degenerate cases: `HasR t 0` and `HasR 0 b` hold with the empty matrix, and `HasOrder 0` holds too.
-/
import HC.SkewGoethalsSeidel

open Matrix
open scoped Kronecker

namespace HC.Density

section general

variable {ι L P : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype P]

/-- `W` is an `R(t, b)` with `t = |L|` labels: entries 0, 1, -1, `W Wᵀ = t I`, and in every row every label
carries exactly one nonzero entry. Columns are indexed by (label, position). Squareness is not asked here. -/
structure IsR (W : Matrix ι (L × P) ℤ) : Prop where
  entry : ∀ x y, W x y = 0 ∨ W x y = 1 ∨ W x y = -1
  gram : W * Wᵀ = (Fintype.card L : ℤ) • (1 : Matrix ι ι ℤ)
  one_per_label : ∀ x c, ∃! p, W x (c, p) ≠ 0

theorem smul_one_submatrix {α β : Type*} [DecidableEq α] [DecidableEq β] (c : ℤ) (e : α ≃ β) :
    (c • (1 : Matrix β β ℤ)).submatrix e e = c • (1 : Matrix α α ℤ) := by
  ext i j
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq]

theorem hadamard_pm {α : Type*} [Fintype α] [DecidableEq α] {H : Matrix α α ℤ}
    (hH : H.IsHadamard) (i j : α) : H i j = 1 ∨ H i j = -1 := by
  have h := hH.apply_mem i j
  rwa [Unitary.mem_iff_eq_one_or_eq_neg_one] at h

theorem hadamard_gram {α : Type*} [Fintype α] [DecidableEq α] {H : Matrix α α ℤ}
    (hH : H.IsHadamard) : H * Hᵀ = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ) := by
  have h := hH.mul_conjTranspose
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Rows, labels and positions can be renamed. -/
theorem IsR.reindex {ι' L' P' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype L'] [Fintype P']
    {W : Matrix ι (L × P) ℤ} (hW : IsR W) (e : ι' ≃ ι) (g : L' ≃ L) (f : P' ≃ P) :
    IsR (W.submatrix e (Prod.map g f)) := by
  have hfun : Prod.map g f = ⇑(Equiv.prodCongr g f) := rfl
  refine ⟨fun x y => hW.entry _ _, ?_, fun x c => ?_⟩
  · rw [hfun, transpose_submatrix, submatrix_mul_equiv, hW.gram, Fintype.card_congr g,
      smul_one_submatrix]
  · obtain ⟨p, hp, hu⟩ := hW.one_per_label (e x) (g c)
    refine ⟨f.symm p, by simpa using hp, fun q hq => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact hu _ hq

/-- The filled matrix `W (I ⊗ H)`: in every row, the nonzero entry of each label is replaced by the
corresponding row of `H`, with its sign. -/
def fill [DecidableEq L] [DecidableEq P] (W : Matrix ι (L × P) ℤ) (H : Matrix P P ℤ) : Matrix ι (L × P) ℤ :=
  W * ((1 : Matrix L L ℤ) ⊗ₖ H)

theorem fill_apply [DecidableEq L] [DecidableEq P] (W : Matrix ι (L × P) ℤ) (H : Matrix P P ℤ)
    (x : ι) (c : L) (k : P) : fill W H x (c, k) = ∑ p, W x (c, p) * H p k := by
  simp only [fill, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ h
    simp [h]
  · simp

/-- Filling, entries: every entry of the filled matrix is 1 or -1. -/
theorem IsR.fill_pm [DecidableEq L] [DecidableEq P] {W : Matrix ι (L × P) ℤ} (hW : IsR W)
    {H : Matrix P P ℤ} (hH : H.IsHadamard) (x : ι) (y : L × P) :
    fill W H x y = 1 ∨ fill W H x y = -1 := by
  obtain ⟨c, k⟩ := y
  obtain ⟨p, hp, hu⟩ := hW.one_per_label x c
  have h0 : ∀ q, q ≠ p → W x (c, q) = 0 := fun q hq => by
    by_contra h
    exact hq (hu q h)
  have key : ∑ q, W x (c, q) * H q k = W x (c, p) * H p k :=
    Finset.sum_eq_single p (fun q _ hq => by rw [h0 q hq, zero_mul]) (by simp)
  rw [fill_apply, key]
  rcases hW.entry x (c, p) with h | h | h
  · exact absurd h hp
  · rcases hadamard_pm hH p k with h2 | h2 <;> simp [h, h2]
  · rcases hadamard_pm hH p k with h2 | h2 <;> simp [h, h2]

/-- Filling, rows: the rows of the filled matrix are orthogonal, of square norm `|L| * |P|`. -/
theorem IsR.fill_gram [DecidableEq L] [DecidableEq P] {W : Matrix ι (L × P) ℤ} (hW : IsR W)
    {H : Matrix P P ℤ} (hH : H.IsHadamard) :
    fill W H * (fill W H)ᵀ = ((Fintype.card L * Fintype.card P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ) := by
  have hK : ((1 : Matrix L L ℤ) ⊗ₖ H) * ((1 : Matrix L L ℤ) ⊗ₖ H)ᵀ =
      (Fintype.card P : ℤ) • (1 : Matrix (L × P) (L × P) ℤ) := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hadamard_gram hH, transpose_one,
      Matrix.one_mul, kronecker_smul, one_kronecker_one]
  unfold fill
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix L L ℤ) ⊗ₖ H), hK,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hW.gram, smul_smul, Nat.cast_mul,
    mul_comm (Fintype.card P : ℤ)]

/-- The direct sum of two matrices with the same labels: rows and positions are put side by side. -/
def sumR {ι₂ P₂ : Type*} (W₁ : Matrix ι (L × P) ℤ) (W₂ : Matrix ι₂ (L × P₂) ℤ) :
    Matrix (ι ⊕ ι₂) (L × (P ⊕ P₂)) ℤ :=
  (Matrix.fromBlocks W₁ 0 0 W₂).submatrix id (Equiv.prodSumDistrib L P P₂)

/-- Direct sum, Lemma 2.1 (1), on any index types. -/
theorem IsR.sum {ι₂ P₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Fintype P₂]
    {W₁ : Matrix ι (L × P) ℤ} {W₂ : Matrix ι₂ (L × P₂) ℤ} (h₁ : IsR W₁) (h₂ : IsR W₂) :
    IsR (sumR W₁ W₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) ⟨c, p | p⟩
    · exact h₁.entry x (c, p)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact h₂.entry x (c, p)
  · unfold sumR
    rw [transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply,
      h₁.gram, h₂.gram]
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [submatrix_id_id, ← fromBlocks_one, fromBlocks_smul]
    simp only [smul_zero]
  · rintro (x | x) c
    · obtain ⟨p, hp, hu⟩ := h₁.one_per_label x c
      refine ⟨Sum.inl p, hp, ?_⟩
      rintro (q | q) hq
      · exact congrArg Sum.inl (hu q hq)
      · exact (hq rfl).elim
    · obtain ⟨p, hp, hu⟩ := h₂.one_per_label x c
      refine ⟨Sum.inr p, hp, ?_⟩
      rintro (q | q) hq
      · exact (hq rfl).elim
      · exact congrArg Sum.inr (hu q hq)

/-- The paired matrix: the two rows `r = (i, false)`, `s = (i, true)` of each pair are replaced by `r + s`, `r - s`. -/
def pairR {ρ : Type*} (W : Matrix (ρ × Bool) (L × P) ℤ) : Matrix (ρ × Bool) (L × P) ℤ :=
  Matrix.of fun x y =>
    if x.2 then W (x.1, false) y - W (x.1, true) y else W (x.1, false) y + W (x.1, true) y

omit [Fintype L] [Fintype P] in
theorem pairR_false {ρ : Type*} (W : Matrix (ρ × Bool) (L × P) ℤ) (i : ρ) (y : L × P) :
    pairR W (i, false) y = W (i, false) y + W (i, true) y := by
  simp [pairR]

omit [Fintype L] [Fintype P] in
theorem pairR_true {ρ : Type*} (W : Matrix (ρ × Bool) (L × P) ℤ) (i : ρ) (y : L × P) :
    pairR W (i, true) y = W (i, false) y - W (i, true) y := by
  simp [pairR]

/-- Pairing, Lemma 2.1 (3). Rows come in pairs; `W Wᵀ = N I`; there are `2 N` labels; in each pair of rows,
each label carries exactly one nonzero entry in total. Then the rows `r + s`, `r - s` form an `R(2 N, ·)`. -/
theorem isR_of_pairs {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {N : ℕ} {W : Matrix (ρ × Bool) (L × P) ℤ}
    (hL : Fintype.card L = 2 * N)
    (entry : ∀ x y, W x y = 0 ∨ W x y = 1 ∨ W x y = -1)
    (gram : W * Wᵀ = (N : ℤ) • (1 : Matrix (ρ × Bool) (ρ × Bool) ℤ))
    (pair : ∀ i c, ∃! jp : Bool × P, W (i, jp.1) (c, jp.2) ≠ 0) :
    IsR (pairR W) := by
  have hz : ∀ i y, W (i, false) y = 0 ∨ W (i, true) y = 0 := by
    rintro i ⟨c, p⟩
    by_contra h
    rw [not_or] at h
    have h3 := (pair i c).unique (y₁ := (false, p)) (y₂ := (true, p)) h.1 h.2
    simp at h3
  have g : ∀ x x', ∑ y, W x y * W x' y = if x = x' then (N : ℤ) else 0 := by
    intro x x'
    have h := congrFun (congrFun gram x) x'
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] using h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ y
    have h1 := entry (i, false) y
    have h2 := entry (i, true) y
    have h3 := hz i y
    cases b <;> simp only [pairR_false, pairR_true] <;> omega
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [hL]
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, pairR_false, pairR_true, add_mul, mul_add, sub_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, g, Prod.mk.injEq, and_true, and_false,
        reduceCtorEq, Bool.false_eq_true, ite_false] <;>
      split_ifs <;> push_cast <;> ring
  · rintro ⟨i, b⟩ c
    obtain ⟨⟨j, p⟩, hp, hu⟩ := pair i c
    refine ⟨p, ?_, fun q hq => ?_⟩
    · have h := hz i (c, p)
      change W (i, j) (c, p) ≠ 0 at hp
      cases b <;> cases j <;> simp only [pairR_false, pairR_true] <;> omega
    · by_cases h : W (i, false) (c, q) = 0
      · have h' : W (i, true) (c, q) ≠ 0 := by
          intro h'
          refine hq ?_
          cases b <;> simp [pairR_false, pairR_true, h, h']
        exact congrArg Prod.snd (hu (true, q) h')
      · exact congrArg Prod.snd (hu (false, q) h)

end general

/-- There is an `R(t, b)`: a square matrix of order `t * b` with `t` labels and `b` positions per label. -/
def HasR (t b : ℕ) : Prop :=
  ∃ W : Matrix (Fin (t * b)) (Fin t × Fin b) ℤ, IsR W

/-- The empty matrix is Hadamard. -/
theorem hasOrder_zero : HasOrder 0 := by
  refine ⟨0, fun i => i.elim0, ?_, ?_⟩ <;> (ext i; exact i.elim0)

/-- An `R(t, 1)` is a Hadamard matrix of order `t`. -/
theorem hasR_one_iff {t : ℕ} : HasR t 1 ↔ HasOrder t := by
  constructor
  · rintro ⟨W, hW⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hasOrder_zero
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    refine ⟨W.submatrix (finCongr (mul_one t).symm) (Equiv.prodUnique (Fin t) (Fin 1)).symm,
      isHadamard_of_pm _ (fun i j => ?_) ?_⟩
    · obtain ⟨p, hp, -⟩ := hW.one_per_label (finCongr (mul_one t).symm i) j
      have hq : (Equiv.prodUnique (Fin t) (Fin 1)).symm j = (j, p) :=
        Prod.ext rfl (Subsingleton.elim _ _)
      rw [submatrix_apply, hq]
      exact (hW.entry _ _).resolve_left hp
    · rw [transpose_submatrix, submatrix_mul_equiv, hW.gram, smul_one_submatrix]
  · rintro ⟨H, hH⟩
    have ne : ∀ i j, H i j ≠ 0 := fun i j => by
      rcases hadamard_pm hH i j with h | h <;> rw [h] <;> decide
    refine ⟨H.submatrix (finCongr (mul_one t)) (Equiv.prodUnique (Fin t) (Fin 1)),
      fun x y => Or.inr (hadamard_pm hH _ _), ?_,
      fun x c => ⟨0, ne _ _, fun q _ => Subsingleton.elim _ _⟩⟩
    rw [transpose_submatrix, submatrix_mul_equiv, hadamard_gram hH, smul_one_submatrix]

/-- `R(1, b)` always exists: the identity matrix. -/
theorem hasR_one_left (b : ℕ) : HasR 1 b := by
  refine ⟨(1 : Matrix (Fin b) (Fin b) ℤ).submatrix (finCongr (one_mul b))
    (Equiv.uniqueProd (Fin b) (Fin 1)), fun x y => ?_, ?_, fun x c => ?_⟩
  · rw [submatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [transpose_submatrix, submatrix_mul_equiv, transpose_one, Matrix.one_mul,
      submatrix_one_equiv]
    simp
  · refine ⟨finCongr (one_mul b) x, ?_, fun q hq => ?_⟩
    · change (1 : Matrix (Fin b) (Fin b) ℤ) (finCongr (one_mul b) x) (finCongr (one_mul b) x) ≠ 0
      rw [Matrix.one_apply_eq]
      exact one_ne_zero
    · by_contra h
      exact hq (Matrix.one_apply_ne (Ne.symm h))

/-- Direct sum, Lemma 2.1 (1): `R(t, b)` and `R(t, d)` give `R(t, b + d)`. -/
theorem HasR.add {t b d : ℕ} (h₁ : HasR t b) (h₂ : HasR t d) : HasR t (b + d) := by
  obtain ⟨W₁, h₁⟩ := h₁
  obtain ⟨W₂, h₂⟩ := h₂
  exact ⟨_, (h₁.sum h₂).reindex ((finCongr (mul_add t b d)).trans finSumFinEquiv.symm)
    (Equiv.refl _) finSumFinEquiv.symm⟩

/-- Filling, Lemma 2.1 (2): an `R(t, b)` and a Hadamard matrix of order `b` give a Hadamard matrix of order `t * b`. -/
theorem HasR.fill {t b : ℕ} (hR : HasR t b) (hb : HasOrder b) : HasOrder (t * b) := by
  obtain ⟨W, hW⟩ := hR
  obtain ⟨H, hH⟩ := hb
  rcases Nat.eq_zero_or_pos (t * b) with h0 | h0
  · rw [h0]
    exact hasOrder_zero
  have : Nonempty (Fin (t * b)) := ⟨⟨0, h0⟩⟩
  refine ⟨(HC.Density.fill W H).submatrix id finProdFinEquiv.symm,
    isHadamard_of_pm _ (fun i j => hW.fill_pm hH _ _) ?_⟩
  rw [transpose_submatrix, submatrix_mul_equiv, hW.fill_gram hH, submatrix_id_id]
  simp only [Fintype.card_fin]

/-- Sizes add first, then one Hadamard matrix of the total size fills. -/
theorem HasR.fill_add {t b d : ℕ} (h₁ : HasR t b) (h₂ : HasR t d) (h : HasOrder (b + d)) :
    HasOrder (t * (b + d)) :=
  (h₁.add h₂).fill h

/-- A Hadamard matrix of order `t` gives an `R(t, b)` for every `b` (direct sum of `b` copies). -/
theorem hasR_of_hasOrder {t : ℕ} (h : HasOrder t) (b : ℕ) : HasR t b := by
  induction b with
  | zero =>
    have : IsEmpty (Fin (t * 0)) := by
      rw [mul_zero]
      infer_instance
    exact ⟨0, fun x => isEmptyElim x, by ext x; exact isEmptyElim x, fun x => isEmptyElim x⟩
  | succ b ih => exact ih.add (hasR_one_iff.2 h)

end HC.Density
