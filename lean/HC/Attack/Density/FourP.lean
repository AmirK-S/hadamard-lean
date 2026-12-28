/-
Source: C. Young, hexagonmath 2612.08633 v1 (26 Dec 2026), Lemma 3.3, p. 5. It uses the pairing rule of
Lemma 2.1 (3), p. 2 (our `isR_of_pairs`) and the conference matrix of p. 3 (our `HC.Paley.conf`).
A port of a published result; nothing in it is new.

Statement of the paper. If `p` is an odd prime and there is a Hadamard matrix of order `p - 1`, then there is
one of order `4 p`. The proof builds an `R(2 p, 2)` and fills it with the Hadamard matrix of order 2.

Construction, in our words. Take `2 p` labels: two sets `A`, `B` of `p - 1` labels and two more labels `E`, `F`.
Take a conference matrix of order `p + 1` (zero diagonal, signs elsewhere, `C Cᵀ = p I`) with its columns
labelled by `A ∪ {E, F}`, a second copy with its columns labelled by `B ∪ {E, F}`, and, for a Hadamard matrix
`J` of order `p - 1`, the matrix `[[J, I], [I, -Jᵀ]]` with left columns labelled by `A`, right columns by `B`.
The three have row Gram matrix `p I`; their direct sum has order `4 p` and every label is on two columns.
A conference row misses only its own label. Row `z ∈ A` of the first copy is paired with the row `[I, -Jᵀ]`
that sees `B` and `z`; row `z ∈ B` of the second copy with the row `[J, I]` that sees `A` and `z`; row `E` of
one copy with row `F` of the other. Each pair sees every label once, so the pairing rule gives `R(2 p, 2)`.

How the Lean objects map to the paper's.
* `κ` is the index type of `J` (`p - 1` points). `A` and `B` are two copies of `κ`.
* `Lab κ = (κ × Bool) ⊕ Bool` is the set of labels: `inl (k, false)` is `k` in `A`, `inl (k, true)` is `k` in `B`,
  `inr false` is `E`, `inr true` is `F`. The same type indexes the pairs of rows.
* `C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ` is the conference matrix: `inl k` is the point `k`, `inr false` is `E`,
  `inr true` is `F`. The paper takes "a conference matrix and another"; here the same `C` is used twice.
* `wJ J` is `[[J, I], [I, -Jᵀ]]` (the paper's `𝒲(J, [1])`). `bigD C J` is the direct sum of the three matrices.
* `colMap (c, q)` is the column of `bigD` with label `c` and position `q`; `rowMap (i, b)` is row `b` of pair `i`.
  `bigW C J` is `bigD C J` with rows and columns renamed this way; `pairR (bigW C J)` is the `R(2 p, 2)`.
* `pairAt i c` says where pair `i` sees label `c`: (which of the two rows, which of the two positions).
The rungs 1 to 6 are stated for any `C` with the three properties above and any Hadamard `J` on `κ`, with
`N = |κ| + 1`: this is what the paper's proof uses. Only the instance of the paper is drawn from them.

Rungs (in order).
 0. `bigD_conf`, `bigD_inl_inr`, `bigD_inr_inl`, `bigD_top_left`, `bigD_top_right`, `bigD_bot_left`,
    `bigD_bot_right`: entries of `bigD` (unfolding, by `rfl`).
 1. `rowMap_bijective`, `colMap_bijective`.
 2. `wJ_gram`: `[[J, I], [I, -Jᵀ]]` has row Gram matrix `(|κ| + 1) I`.
 3. `bigD_gram`, `bigD_entry`.
 4. `bigW_gram`, `bigW_entry`.
 5. `bigW_pairAt_ne`, `bigW_eq_zero`, then `bigW_pair`: each pair sees each label exactly once.
 6. `isR_pairR_bigW` (the algebraic heart), then `hasR_of_conf` (passage to `Fin`).
 7. `exists_conf`: the conference matrix of an odd prime, moved to `Fin (p - 1) ⊕ Bool`.
 8. `hasR_two_mul_prime`, `hasOrder_four_mul_prime`: Lemma 3.3 as published.
Degenerate cases: `κ` empty is allowed in rungs 1 to 6 (then `C` has order 2 and one gets `R(2, 2)`).
-/
import HC.Attack.Density.RCalculus
import HC.Paley
import HC.Reductions

open Matrix

namespace HC.Density.FourP

universe u

/-- Rows and columns of the direct sum: two copies of the conference matrix, then `[[J, I], [I, -Jᵀ]]`. -/
abbrev Idx (κ : Type u) : Type u := ((κ ⊕ Bool) × Bool) ⊕ (κ ⊕ κ)

/-- The labels: `inl (k, false)` is `k` in `A`, `inl (k, true)` is `k` in `B`, `inr false` is `E`,
`inr true` is `F`. The same type indexes the pairs of rows. -/
abbrev Lab (κ : Type u) : Type u := (κ × Bool) ⊕ Bool

/-- The matrix `[[J, I], [I, -Jᵀ]]` (the paper's `𝒲(J, [1])`, p. 5). -/
def wJ {κ : Type u} [DecidableEq κ] (J : Matrix κ κ ℤ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ :=
  fromBlocks J 1 1 (-Jᵀ)

/-- The direct sum of two copies of `C` and of `wJ J`. -/
def bigD {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ) :
    Matrix (Idx κ) (Idx κ) ℤ :=
  fromBlocks (blockDiagonal fun _ : Bool => C) 0 0 (wJ J)

/-- Row `b` of pair `i`. Pair `inl (k, g)`: row `k` of copy `g` of `C`, then the row of `wJ J` that sees `k` alone
on side `g`. Pair `inr g`: row `E` of copy `g` of `C`, then row `F` of the other copy. -/
def rowMap {κ : Type u} : Lab κ × Bool → Idx κ
  | (Sum.inl (k, g), false) => Sum.inl (Sum.inl k, g)
  | (Sum.inl (k, false), true) => Sum.inr (Sum.inr k)
  | (Sum.inl (k, true), true) => Sum.inr (Sum.inl k)
  | (Sum.inr g, false) => Sum.inl (Sum.inr false, g)
  | (Sum.inr g, true) => Sum.inl (Sum.inr true, !g)

/-- The column with label `c` and position `q`. A label of `A` or `B`: position `false` is its column in the
copy of `C`, position `true` its column in `wJ J`. The labels `E`, `F`: position `g` is the column in copy `g`. -/
def colMap {κ : Type u} : Lab κ × Bool → Idx κ
  | (Sum.inl (k, g), false) => Sum.inl (Sum.inl k, g)
  | (Sum.inl (k, false), true) => Sum.inr (Sum.inl k)
  | (Sum.inl (k, true), true) => Sum.inr (Sum.inr k)
  | (Sum.inr e, g) => Sum.inl (Sum.inr e, g)

/-- The direct sum with rows sorted by pairs and columns sorted by (label, position). -/
def bigW {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ) :
    Matrix (Lab κ × Bool) (Lab κ × Bool) ℤ :=
  (bigD C J).submatrix rowMap colMap

/-- Where pair `i` sees label `c`: (which row of the pair, which position of the label). -/
def pairAt {κ : Type u} [DecidableEq κ] : Lab κ → Lab κ → Bool × Bool
  | Sum.inl (k, g), Sum.inl (k', g') => if g = g' ∧ k ≠ k' then (false, false) else (true, true)
  | Sum.inl (_, g), Sum.inr _ => (false, g)
  | Sum.inr g, Sum.inl (_, g') => (g != g', false)
  | Sum.inr g, Sum.inr e => if e then (false, g) else (true, !g)

/-! ### Rung 0: the entries of `bigD` -/

theorem bigD_conf {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (z z' : κ ⊕ Bool) (g g' : Bool) :
    bigD C J (Sum.inl (z, g)) (Sum.inl (z', g')) = if g = g' then C z z' else 0 :=
  rfl

theorem bigD_inl_inr {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (x : (κ ⊕ Bool) × Bool) (y : κ ⊕ κ) : bigD C J (Sum.inl x) (Sum.inr y) = 0 :=
  rfl

theorem bigD_inr_inl {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (x : κ ⊕ κ) (y : (κ ⊕ Bool) × Bool) : bigD C J (Sum.inr x) (Sum.inl y) = 0 :=
  rfl

theorem bigD_top_left {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (k k' : κ) : bigD C J (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k')) = J k k' :=
  rfl

theorem bigD_top_right {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (k k' : κ) : bigD C J (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr k')) = if k = k' then 1 else 0 :=
  rfl

theorem bigD_bot_left {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (k k' : κ) : bigD C J (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl k')) = if k = k' then 1 else 0 :=
  rfl

theorem bigD_bot_right {κ : Type u} [DecidableEq κ] (C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ) (J : Matrix κ κ ℤ)
    (k k' : κ) : bigD C J (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k')) = -J k' k :=
  rfl

/-! ### Rung 1: the two renamings are bijections -/

theorem rowMap_bijective {κ : Type u} : Function.Bijective (rowMap : Lab κ × Bool → Idx κ) := by
  constructor
  · rintro ⟨⟨k, g⟩ | g, b⟩ ⟨⟨k', g'⟩ | g', b'⟩ h <;> cases g <;> cases b <;> cases g' <;> cases b' <;>
      simp_all [rowMap]
  · rintro (⟨k | e, g⟩ | k | k)
    · exact ⟨(Sum.inl (k, g), false), by cases g <;> rfl⟩
    · cases e
      · exact ⟨(Sum.inr g, false), by cases g <;> rfl⟩
      · exact ⟨(Sum.inr (!g), true), by cases g <;> rfl⟩
    · exact ⟨(Sum.inl (k, true), true), rfl⟩
    · exact ⟨(Sum.inl (k, false), true), rfl⟩

theorem colMap_bijective {κ : Type u} : Function.Bijective (colMap : Lab κ × Bool → Idx κ) := by
  constructor
  · rintro ⟨⟨k, g⟩ | g, b⟩ ⟨⟨k', g'⟩ | g', b'⟩ h <;> cases g <;> cases b <;> cases g' <;> cases b' <;>
      simp_all [colMap]
  · rintro (⟨k | e, g⟩ | k | k)
    · exact ⟨(Sum.inl (k, g), false), by cases g <;> rfl⟩
    · exact ⟨(Sum.inr e, g), by cases g <;> rfl⟩
    · exact ⟨(Sum.inl (k, false), true), rfl⟩
    · exact ⟨(Sum.inl (k, true), true), rfl⟩

/-! ### Rungs 2 and 3: Gram matrix and entries of the direct sum -/

/-- The paper's identity (3.2) at `P = J`, `K = [1]`: row Gram matrix `(|κ| + 1) I`. -/
theorem wJ_gram {κ : Type u} [Fintype κ] [DecidableEq κ] {J : Matrix κ κ ℤ} (hJ : J.IsHadamard) :
    wJ J * (wJ J)ᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) := by
  have h1 := hadamard_gram hJ
  have h2 : Jᵀ * J = (Fintype.card κ : ℤ) • (1 : Matrix κ κ ℤ) := by
    have h := hJ.conjTranspose_mul
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have e1 : J * Jᵀ + (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ =
      ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix κ κ ℤ) := by
    rw [h1, transpose_one, Matrix.one_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have e2 : J * (1 : Matrix κ κ ℤ)ᵀ + (1 : Matrix κ κ ℤ) * (-Jᵀ)ᵀ = 0 := by simp
  have e3 : (1 : Matrix κ κ ℤ) * Jᵀ + -Jᵀ * (1 : Matrix κ κ ℤ)ᵀ = 0 := by simp
  have e4 : (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ + -Jᵀ * (-Jᵀ)ᵀ =
      ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix κ κ ℤ) := by
    rw [transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, h2, transpose_one,
      Matrix.one_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  unfold wJ
  rw [fromBlocks_transpose, fromBlocks_multiply, e1, e2, e3, e4, ← fromBlocks_one, fromBlocks_smul,
    smul_zero]

theorem bigD_gram {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ}
    (hCC : C * Cᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ))
    (hJ : J.IsHadamard) :
    bigD C J * (bigD C J)ᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (Idx κ) (Idx κ) ℤ) := by
  have hb : blockDiagonal (fun _ : Bool => C) * (blockDiagonal fun _ : Bool => C)ᵀ =
      ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix ((κ ⊕ Bool) × Bool) ((κ ⊕ Bool) × Bool) ℤ) := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, hCC, ← blockDiagonal_one, ← blockDiagonal_smul]
    rfl
  have h1 : (1 : Matrix (Idx κ) (Idx κ) ℤ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
  unfold bigD
  rw [fromBlocks_transpose, fromBlocks_multiply, hb, wJ_gram hJ, h1, fromBlocks_smul]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]

theorem bigD_entry {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1)
    (hJ : J.IsHadamard) (x y : Idx κ) : bigD C J x y = 0 ∨ bigD C J x y = 1 ∨ bigD C J x y = -1 := by
  have h01 : ∀ k k' : κ, (if k = k' then (1 : ℤ) else 0) = 0 ∨ (if k = k' then (1 : ℤ) else 0) = 1 ∨
      (if k = k' then (1 : ℤ) else 0) = -1 := fun k k' => by split_ifs <;> simp
  rcases x with ⟨z, g⟩ | k | k <;> rcases y with ⟨z', g'⟩ | k' | k'
  · rw [bigD_conf]
    split_ifs
    · by_cases hz : z = z'
      · exact Or.inl (hz ▸ hC0 z)
      · exact Or.inr (hC1 z z' hz)
    · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (hadamard_pm hJ k k')
  · exact h01 k k'
  · exact Or.inl rfl
  · exact h01 k k'
  · rw [bigD_bot_right]
    rcases hadamard_pm hJ k' k with h | h <;> rw [h] <;> simp

/-! ### Rung 4: the same for `bigW` -/

theorem bigW_gram {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ}
    (hCC : C * Cᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ))
    (hJ : J.IsHadamard) :
    bigW C J * (bigW C J)ᵀ =
      ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (Lab κ × Bool) (Lab κ × Bool) ℤ) := by
  unfold bigW
  rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ colMap_bijective, bigD_gram hCC hJ]
  ext x y
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, rowMap_bijective.injective.eq_iff]

theorem bigW_entry {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1)
    (hJ : J.IsHadamard) (x y : Lab κ × Bool) :
    bigW C J x y = 0 ∨ bigW C J x y = 1 ∨ bigW C J x y = -1 := by
  exact bigD_entry hC0 hC1 hJ _ _

/-! ### Rung 5: each pair of rows sees each label exactly once -/

theorem bigW_pairAt_ne {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1) (hJ : J.IsHadamard)
    (i c : Lab κ) : bigW C J (i, (pairAt i c).1) (c, (pairAt i c).2) ≠ 0 := by
  have hJ0 : ∀ a b, J a b ≠ 0 := fun a b => by
    rcases hadamard_pm hJ a b with h | h <;> rw [h] <;> decide
  have hCn : ∀ z z', z ≠ z' → C z z' ≠ 0 := fun z z' hz => by
    rcases hC1 z z' hz with h | h <;> rw [h] <;> decide
  rcases i with ⟨k, g⟩ | g <;> rcases c with ⟨k', g'⟩ | e
  · by_cases hk : k = k' <;> cases g <;> cases g' <;>
      simp [bigW, pairAt, rowMap, colMap, bigD_conf, bigD_top_left, bigD_top_right, bigD_bot_left,
        bigD_bot_right, hk, hJ0, hCn]
  · cases g <;> simp [bigW, pairAt, rowMap, colMap, bigD_conf, hCn]
  · cases g <;> cases g' <;> simp [bigW, pairAt, rowMap, colMap, bigD_conf, hCn]
  · cases g <;> cases e <;> simp [bigW, pairAt, rowMap, colMap, bigD_conf, hCn]

theorem bigW_eq_zero {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (i c : Lab κ) (jp : Bool × Bool) (h : jp ≠ pairAt i c) :
    bigW C J (i, jp.1) (c, jp.2) = 0 := by
  obtain ⟨j, q⟩ := jp
  revert h
  rcases i with ⟨k, g⟩ | g <;> rcases c with ⟨k', g'⟩ | e
  · by_cases hk : k = k' <;> cases g <;> cases g' <;> cases j <;> cases q <;>
      simp [bigW, pairAt, rowMap, colMap, bigD_conf, bigD_inl_inr, bigD_inr_inl, bigD_top_right,
        bigD_bot_left, hk, hC0]
  · cases g <;> cases j <;> cases q <;>
      simp [bigW, pairAt, rowMap, colMap, bigD_conf, bigD_inr_inl]
  · cases g <;> cases g' <;> cases j <;> cases q <;>
      simp [bigW, pairAt, rowMap, colMap, bigD_conf, bigD_inl_inr]
  · cases g <;> cases e <;> cases j <;> cases q <;>
      simp [bigW, pairAt, rowMap, colMap, bigD_conf, hC0]

theorem bigW_pair {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1)
    (hJ : J.IsHadamard) (i c : Lab κ) : ∃! jp : Bool × Bool, bigW C J (i, jp.1) (c, jp.2) ≠ 0 := by
  refine ⟨pairAt i c, bigW_pairAt_ne hC1 hJ i c, fun jp hjp => ?_⟩
  by_contra h
  exact hjp (bigW_eq_zero hC0 i c jp h)

/-! ### Rung 6: the `R(2 N, 2)` -/

/-- The algebraic heart of Lemma 3.3: the paired matrix is an `R(2 (|κ| + 1), 2)`. -/
theorem isR_pairR_bigW {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1)
    (hCC : C * Cᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ))
    (hJ : J.IsHadamard) : IsR (pairR (bigW C J)) := by
  have hL : Fintype.card (Lab κ) = 2 * (Fintype.card κ + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  exact isR_of_pairs hL (bigW_entry hC0 hC1 hJ) (bigW_gram hCC hJ) (bigW_pair hC0 hC1 hJ)

theorem hasR_of_conf {κ : Type u} [Fintype κ] [DecidableEq κ] {C : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ}
    {J : Matrix κ κ ℤ} (hC0 : ∀ z, C z z = 0) (hC1 : ∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1)
    (hCC : C * Cᵀ = ((Fintype.card κ + 1 : ℕ) : ℤ) • (1 : Matrix (κ ⊕ Bool) (κ ⊕ Bool) ℤ))
    (hJ : J.IsHadamard) : HasR (2 * (Fintype.card κ + 1)) 2 := by
  have hrow : Fintype.card (Fin (2 * (Fintype.card κ + 1) * 2)) = Fintype.card (Lab κ × Bool) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hlab : Fintype.card (Fin (2 * (Fintype.card κ + 1))) = Fintype.card (Lab κ) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hpos : Fintype.card (Fin 2) = Fintype.card Bool := by
    rw [Fintype.card_fin, Fintype.card_bool]
  exact ⟨_, (isR_pairR_bigW hC0 hC1 hCC hJ).reindex (Fintype.equivOfCardEq hrow)
    (Fintype.equivOfCardEq hlab) (Fintype.equivOfCardEq hpos)⟩

/-! ### Rung 7: the conference matrix of an odd prime -/

/-- The conference matrix of p. 3 for an odd prime `p`, on `Fin (p - 1) ⊕ Bool`: zero diagonal, signs elsewhere,
`C Cᵀ = p I`. No condition on `p` modulo 4 (the rows are orthogonal in both cases). -/
theorem exists_conf {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ C : Matrix (Fin (p - 1) ⊕ Bool) (Fin (p - 1) ⊕ Bool) ℤ,
      (∀ z, C z z = 0) ∧ (∀ z z', z ≠ z' → C z z' = 1 ∨ C z z' = -1) ∧
        C * Cᵀ = (p : ℤ) • (1 : Matrix (Fin (p - 1) ⊕ Bool) (Fin (p - 1) ⊕ Bool) ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Fin (p - 1) ⊕ Bool) = Fintype.card (Option (ZMod p)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, ZMod.card]
    have := hp.two_le
    omega
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    exact absurd hodd (by decide)
  let e : Fin (p - 1) ⊕ Bool ≃ Option (ZMod p) := Fintype.equivOfCardEq hcard
  refine ⟨(Paley.conf (F := ZMod p)).submatrix e e, fun z => Paley.conf_diag _,
    fun z z' hz => Paley.conf_pm (e.injective.ne hz), ?_⟩
  rw [transpose_submatrix, submatrix_mul_equiv, Paley.conf_mul_transpose h2, ZMod.card,
    smul_one_submatrix]

end HC.Density.FourP

namespace HC.Density

/-! ### Rung 8: Lemma 3.3 as published -/

/-- Lemma 3.3 of the paper, first half (p. 5): an odd prime `p` and a Hadamard matrix of order `p - 1` give an
`R(2 p, 2)`. -/
theorem hasR_two_mul_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (h : HasOrder (p - 1)) :
    HasR (2 * p) 2 := by
  obtain ⟨C, hC0, hC1, hCC⟩ := FourP.exists_conf hp hodd
  obtain ⟨J, hJ⟩ := h
  have hc : Fintype.card (Fin (p - 1)) + 1 = p := by
    rw [Fintype.card_fin]
    exact Nat.sub_add_cancel hp.one_le
  have h := FourP.hasR_of_conf hC0 hC1 (by rw [hc]; exact hCC) hJ
  rwa [hc] at h

/-- Lemma 3.3 of the paper (p. 5): if `p` is an odd prime and there is a Hadamard matrix of order `p - 1`, then
there is one of order `4 p`. -/
theorem hasOrder_four_mul_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (h : HasOrder (p - 1)) :
    HasOrder (4 * p) := by
  have h4 : 4 * p = 2 * p * 2 := by ring
  rw [h4]
  exact (hasR_two_mul_prime hp hodd h).fill hasOrder_two

end HC.Density
