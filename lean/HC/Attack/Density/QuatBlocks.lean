/-
No `sorry`, no axiom, no `native_decide`. Kernel `decide` is used for the finite checks of the quaternion units
(`Lq_isUnits`, `Rq_isUnits`, `Lq_mul_Rq`) and for inequalities between indices in `Fin 4` (in `form_pm` and
`kronSum_gram`).

Source: C. Young, hexagonmath 2612.08633 v1 (26 Dec 2026), Lemma 3.2, pp. 4-5. The form of the commutation is
the one consumed by Lemma 3.1 (statement p. 3, block identity (3.2) p. 3, use on p. 6). Lemma 3.1 is NOT here.
A port of a published result; nothing in it is new.

Statement of the paper. For every odd `w` with `2 w - 1` prime there are Hadamard matrices `X_w`, `Y_w` of order
`4 w` such that every block of side 4 of any `X_w` commutes with every block of side 4 of any `Y_w'`, also for
different parameters. `X_1` may be included.

Construction, in our words. Put `p = 2 w - 1`, a prime that is 1 modulo 4. Write the symmetric conference
matrix of order `p + 1 = 2 w` on the `p + 1` lines of the plane over `F_p`, one nonzero vector `x` per line,
with entries `χ(det(x, y))`. For a nonsquare `λ` the map `T(x₁, x₂) = (λ x₂, x₁)` sends lines to lines, fixes no
line, and `T² = λ`. Choose one line in each pair `{x, T x}` and list the chosen vectors `x`, then the vectors
`T x`: the matrix becomes `[[A, B], [B, -A]]` with `A`, `B` symmetric of order `w`, and its square gives
`A² + B² = p I`, `A B = B A`. With `M_1, M_i, M_j, M_k` the matrices of left (or of right) multiplication by the
quaternion units, `(A + I) ⊗ M_1 + (A - I) ⊗ M_i + B ⊗ M_j + B ⊗ M_k` (the paper's (3.4)) has entries `±1` and
row Gram matrix `2 (A² + B² + I) ⊗ I = 4 w I`. Left units give `X_w`, right units give `Y_w`. A left
multiplication commutes with a right multiplication, hence the blocks commute. `X_1` is the sum of the left units.

How the Lean objects map to the paper's.
* A matrix cut into blocks of side `S` is indexed by `(block index, position)`: `Matrix (I × S) (J × S) ℤ`
  (row number `s i + h` in the paper). `blk M i j` is the block `(i, j)`.
* `BlocksCommute M M'`: every block of `M` commutes with every block of `M'`. No transpose, all pairs of blocks,
  and the two matrices may have different numbers of blocks: this is what the block identity of p. 3 needs
  (there the block of the product from `(z', i')` to `(z, i)` is `P_{zz'} K_{ii'}`).
* `blockKron G M`: the Kronecker product with `G` on the block index (`C ⊗ H_ℓ`, `I ⊗ H_r` in Lemma 3.1;
  `W₂ ⊗ Y_v` and `J_a ⊗ X_1` on p. 6). The stability lemmas hold for any integer `G` (Lemma 3.1 uses a
  conference matrix and an identity there, which have zeros).
* `Lq e`, `Rq e`, `e = 0, 1, 2, 3`: left and right multiplication by `1, i, j, k` in the basis `1, i, j, k`
  (column = image of a basis vector). `IsUnits U`: the four properties of either family that the paper uses.
* `SpanBlocks U M`: every block of `M` is an integer combination of the `U e`. The paper states only the
  commutation; its proof gives this, and it lets "any `X` with any `Y`" be said one matrix at a time.
* `Half p = Option (Sq p)`: one point for each pair of lines `{x, T x}`. `none` is the line of `(1, 0)`;
  `some j`, `j` a nonzero square, is the line of `(j, 1)`. `T` sends the line of `(1, 0)` to that of `(0, 1)` and
  the line of `(j, 1)` to that of `(λ / j, 1)`, where `λ / j` is a nonsquare: so these lines are one choice of a
  line in each pair, and with the vectors `(1, 0)`, `(j, 1)` no sign correction appears.
* `inc a`: the line of `x_a` as a point of `Option (ZMod p)`, the index type of `HC.Paley.conf` (`some j` is the
  line of `(j, 1)`, `none` the line of `(1, 0)`). `incT lam a`: the line of `T x_a`.
* `PA p`, `PB p lam`: the paper's `A` and `B`, as `conf (inc a) (inc b)` and `conf (inc a) (incT lam b)`.
* `form U A B`: the matrix (3.4). `formOne Lq`: the paper's `X_1`, as a matrix with one block.
* `X_w`, `Y_w`: `form Lq (PA p) (PB p lam)` and `form Rq (PA p) (PB p lam)` moved to `Fin w × Fin 4`.

Rungs (in order).
 1. Blocks: `blk_blockKron`, `BlocksCommute.symm`, `.kron_left`, `.kron_right`, `.submatrix_left`,
    `.submatrix_right`, `isHadamard_blockKron`.
 2. Span: `SpanBlocks.blocksCommute`, `SpanBlocks.kron`, `SpanBlocks.submatrix`.
 3. Units (finite checks): `Lq_isUnits`, `Rq_isUnits`, `Lq_mul_Rq`.
 4. The form (3.4): `form_eq_sum`, `spanBlocks_form`, `form_pm`, `kronSum_gram` (the Gram identity),
    `form_gram`, `form_isHadamard`; `spanBlocks_formOne`, `formOne_isHadamard`.
 5. The lines: `sq_val_ne_zero`, `chi_div`, `inc_injective`, `incT_injective`, `incT_ne_inc`,
    `halfSum_bijective`, `card_half`.
 6. The block form: `conf_incT_inc`, `conf_incT_incT`, `PA_transpose`, `PB_transpose`, `PA_diag`, `PA_pm`,
    `PB_pm`, `conf_submatrix`, `sq_of_fromBlocks`, `paleyBlocks_sq`, `PA_sq_add`, `PA_mul_PB`.
 7. `form_paley_isHadamard`, then the passage to `Fin`: `exists_form`, `exists_left`, `exists_right`.
 8. `quatBlocks`: Lemma 3.2 as published.
-/
import HC.Paley

open Matrix
open scoped Kronecker

namespace HC.Density

/-! ### Blocks of a matrix, and the commutation that Lemma 3.1 consumes -/

/-- The block `(i, j)` of a matrix cut into square blocks whose side is indexed by `S`. -/
def blk {I J S : Type*} (M : Matrix (I × S) (J × S) ℤ) (i : I) (j : J) : Matrix S S ℤ :=
  Matrix.of fun h h' => M (i, h) (j, h')

theorem blk_apply {I J S : Type*} (M : Matrix (I × S) (J × S) ℤ) (i : I) (j : J) (h h' : S) :
    blk M i j h h' = M (i, h) (j, h') :=
  rfl

/-- Every block of `M` commutes with every block of `M'` (no transpose; the numbers of blocks may differ). -/
def BlocksCommute {I J I' J' S : Type*} [Fintype S] (M : Matrix (I × S) (J × S) ℤ)
    (M' : Matrix (I' × S) (J' × S) ℤ) : Prop :=
  ∀ (i : I) (j : J) (i' : I') (j' : J'), blk M i j * blk M' i' j' = blk M' i' j' * blk M i j

/-- The Kronecker product with `G` on the block index: the block `((k, i), (k', j))` is `G k k'` times the
block `(i, j)` of `M`. -/
def blockKron {K K' I J S : Type*} (G : Matrix K K' ℤ) (M : Matrix (I × S) (J × S) ℤ) :
    Matrix ((K × I) × S) ((K' × J) × S) ℤ :=
  (G ⊗ₖ M).submatrix (Equiv.prodAssoc K I S) (Equiv.prodAssoc K' J S)

theorem blockKron_apply {K K' I J S : Type*} (G : Matrix K K' ℤ) (M : Matrix (I × S) (J × S) ℤ)
    (k : K) (i : I) (h : S) (k' : K') (j : J) (h' : S) :
    blockKron G M ((k, i), h) ((k', j), h') = G k k' * M (i, h) (j, h') :=
  rfl

theorem blk_blockKron {K K' I J S : Type*} (G : Matrix K K' ℤ) (M : Matrix (I × S) (J × S) ℤ)
    (k : K) (i : I) (k' : K') (j : J) : blk (blockKron G M) (k, i) (k', j) = G k k' • blk M i j := by
  ext h h'
  rfl

theorem BlocksCommute.symm {I J I' J' S : Type*} [Fintype S] {M : Matrix (I × S) (J × S) ℤ}
    {M' : Matrix (I' × S) (J' × S) ℤ} (h : BlocksCommute M M') : BlocksCommute M' M := by
  exact fun i' j' i j => (h i j i' j').symm

/-- Commutation survives the Kronecker product with any integer matrix on the block index, on the left. -/
theorem BlocksCommute.kron_left {K K' I J I' J' S : Type*} [Fintype S] {M : Matrix (I × S) (J × S) ℤ}
    {M' : Matrix (I' × S) (J' × S) ℤ} (h : BlocksCommute M M') (G : Matrix K K' ℤ) :
    BlocksCommute (blockKron G M) M' := by
  rintro ⟨k, i⟩ ⟨k', j⟩ i' j'
  rw [blk_blockKron, Matrix.smul_mul, Matrix.mul_smul, h i j i' j']

/-- The same on the right. -/
theorem BlocksCommute.kron_right {K K' I J I' J' S : Type*} [Fintype S] {M : Matrix (I × S) (J × S) ℤ}
    {M' : Matrix (I' × S) (J' × S) ℤ} (h : BlocksCommute M M') (G : Matrix K K' ℤ) :
    BlocksCommute M (blockKron G M') := by
  exact (h.symm.kron_left G).symm

/-- Commutation survives a renaming (or a selection) of the blocks, on the left. -/
theorem BlocksCommute.submatrix_left {I J I' J' I₂ J₂ S : Type*} [Fintype S]
    {M : Matrix (I × S) (J × S) ℤ} {M' : Matrix (I' × S) (J' × S) ℤ} (h : BlocksCommute M M')
    (f : I₂ → I) (g : J₂ → J) : BlocksCommute (M.submatrix (Prod.map f id) (Prod.map g id)) M' := by
  exact fun i j i' j' => h (f i) (g j) i' j'

/-- The same on the right. -/
theorem BlocksCommute.submatrix_right {I J I' J' I₂ J₂ S : Type*} [Fintype S]
    {M : Matrix (I × S) (J × S) ℤ} {M' : Matrix (I' × S) (J' × S) ℤ} (h : BlocksCommute M M')
    (f : I₂ → I') (g : J₂ → J') : BlocksCommute M (M'.submatrix (Prod.map f id) (Prod.map g id)) := by
  exact fun i j i' j' => h i j (f i') (g j')

/-- The Kronecker product on the block index of two Hadamard matrices is Hadamard. -/
theorem isHadamard_blockKron {K I S : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {G : Matrix K K ℤ} {M : Matrix (I × S) (I × S) ℤ} (hG : G.IsHadamard)
    (hM : M.IsHadamard) : (blockKron G M).IsHadamard := by
  exact (isHadamard_submatrix_equiv_iff (Equiv.prodAssoc K I S) (Equiv.prodAssoc K I S)).2
    (hG.kronecker hM)

/-- Every block of `M` is an integer combination of the four matrices `U e`. -/
def SpanBlocks {I J : Type*} (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ)
    (M : Matrix (I × Fin 4) (J × Fin 4) ℤ) : Prop :=
  ∀ (i : I) (j : J), ∃ a : Fin 4 → ℤ, blk M i j = ∑ e, a e • U e

/-- If every `U e` commutes with every `U' f`, blocks spanned by `U` commute with blocks spanned by `U'`. -/
theorem SpanBlocks.blocksCommute {I J I' J' : Type*} {U U' : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ}
    (hUU' : ∀ e f, U e * U' f = U' f * U e) {M : Matrix (I × Fin 4) (J × Fin 4) ℤ}
    {M' : Matrix (I' × Fin 4) (J' × Fin 4) ℤ} (h : SpanBlocks U M) (h' : SpanBlocks U' M') :
    BlocksCommute M M' := by
  intro i j i' j'
  obtain ⟨a, ha⟩ := h i j
  obtain ⟨b, hb⟩ := h' i' j'
  rw [ha, hb, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hUU', smul_comm]

theorem SpanBlocks.kron {K K' I J : Type*} {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ}
    {M : Matrix (I × Fin 4) (J × Fin 4) ℤ} (h : SpanBlocks U M) (G : Matrix K K' ℤ) :
    SpanBlocks U (blockKron G M) := by
  rintro ⟨k, i⟩ ⟨k', j⟩
  obtain ⟨a, ha⟩ := h i j
  refine ⟨fun e => G k k' * a e, ?_⟩
  rw [blk_blockKron, ha, Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => smul_smul _ _ _

theorem SpanBlocks.submatrix {I J I₂ J₂ : Type*} {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ}
    {M : Matrix (I × Fin 4) (J × Fin 4) ℤ} (h : SpanBlocks U M) (f : I₂ → I) (g : J₂ → J) :
    SpanBlocks U (M.submatrix (Prod.map f id) (Prod.map g id)) := by
  exact fun i j => h (f i) (g j)

namespace QuatBlocks

/-! ### The quaternion units (p. 4) -/

/-- Left multiplication by `1, i, j, k` on the quaternions, in the basis `1, i, j, k`. -/
def Lq : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]

/-- Right multiplication by `1, i, j, k` on the quaternions, in the basis `1, i, j, k`. -/
def Rq : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]]

/-- What the paper uses of either family of four units (p. 4): signed permutation matrices (`entry`, `gram`)
with disjoint supports that cover the 16 positions (`support`), and `M_e M_fᵀ + M_f M_eᵀ = 0` for `e ≠ f`. -/
structure IsUnits (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ) : Prop where
  entry : ∀ e h h', U e h h' = 0 ∨ U e h h' = 1 ∨ U e h h' = -1
  support : ∀ h h', ∃! e, U e h h' ≠ 0
  gram : ∀ e, U e * (U e)ᵀ = 1
  anti : ∀ e f, e ≠ f → U e * (U f)ᵀ + U f * (U e)ᵀ = 0

theorem Lq_isUnits : IsUnits Lq := by
  refine ⟨fun e h h' => ?_, ?_, by decide, by decide⟩
  · fin_cases e <;> fin_cases h <;> fin_cases h' <;> decide
  simp only [ExistsUnique]
  decide

theorem Rq_isUnits : IsUnits Rq := by
  refine ⟨fun e h h' => ?_, ?_, by decide, by decide⟩
  · fin_cases e <;> fin_cases h <;> fin_cases h' <;> decide
  simp only [ExistsUnique]
  decide

/-- A left multiplication commutes with a right multiplication (associativity of the quaternions). -/
theorem Lq_mul_Rq (e f : Fin 4) : Lq e * Rq f = Rq f * Lq e := by
  revert e f
  decide

/-! ### The matrix (3.4) -/

/-- The paper's matrix (3.4): `(A + I) ⊗ M_1 + (A - I) ⊗ M_i + B ⊗ M_j + B ⊗ M_k`. -/
def form {ι : Type*} [DecidableEq ι] (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ) (A B : Matrix ι ι ℤ) :
    Matrix (ι × Fin 4) (ι × Fin 4) ℤ :=
  (A + 1) ⊗ₖ U 0 + (A - 1) ⊗ₖ U 1 + B ⊗ₖ U 2 + B ⊗ₖ U 3

theorem form_apply {ι : Type*} [DecidableEq ι] (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ)
    (A B : Matrix ι ι ℤ) (i j : ι) (h h' : Fin 4) :
    form U A B (i, h) (j, h') =
      (A + 1) i j * U 0 h h' + (A - 1) i j * U 1 h h' + B i j * U 2 h h' + B i j * U 3 h h' :=
  rfl

theorem form_eq_sum {ι : Type*} [DecidableEq ι] (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ)
    (A B : Matrix ι ι ℤ) :
    form U A B = ∑ e, (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e ⊗ₖ U e := by
  rw [Fin.sum_univ_four]
  rfl

theorem spanBlocks_form {ι : Type*} [DecidableEq ι] (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ)
    (A B : Matrix ι ι ℤ) : SpanBlocks U (form U A B) := by
  intro i j
  refine ⟨![(A + 1) i j, (A - 1) i j, B i j, B i j], ?_⟩
  rw [Fin.sum_univ_four]
  ext h h'
  rfl

/-- The entries of (3.4) are `1` or `-1` (p. 4): the four coefficient matrices have entries `±1` and the four
supports are disjoint. -/
theorem form_pm {ι : Type*} [DecidableEq ι] {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U)
    {A B : Matrix ι ι ℤ} (hA0 : ∀ i, A i i = 0) (hA1 : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) (x y : ι × Fin 4) :
    form U A B x y = 1 ∨ form U A B x y = -1 := by
  obtain ⟨i, h⟩ := x
  obtain ⟨j, h'⟩ := y
  have hp : (A + 1) i j = 1 ∨ (A + 1) i j = -1 := by
    rw [Matrix.add_apply, Matrix.one_apply]
    rcases eq_or_ne i j with hij | hij
    · subst hij
      simp [hA0]
    · simpa [hij] using hA1 i j hij
  have hm : (A - 1) i j = 1 ∨ (A - 1) i j = -1 := by
    rw [Matrix.sub_apply, Matrix.one_apply]
    rcases eq_or_ne i j with hij | hij
    · subst hij
      simp [hA0]
    · simpa [hij] using hA1 i j hij
  have hb := hB i j
  obtain ⟨e, he, hu⟩ := hU.support h h'
  have h0 : ∀ f, f ≠ e → U f h h' = 0 := fun f hf => by
    by_contra hne
    exact hf (hu f hne)
  have hs := (hU.entry e h h').resolve_left he
  rw [form_apply]
  fin_cases e
  · rw [h0 1 (by decide), h0 2 (by decide), h0 3 (by decide)]
    rcases hp with h1 | h1 <;> rcases hs with h2 | h2 <;> simp at h2 <;> simp [h1, h2]
  · rw [h0 0 (by decide), h0 2 (by decide), h0 3 (by decide)]
    rcases hm with h1 | h1 <;> rcases hs with h2 | h2 <;> simp at h2 <;> simp [h1, h2]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 3 (by decide)]
    rcases hb with h1 | h1 <;> rcases hs with h2 | h2 <;> simp at h2 <;> simp [h1, h2]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide)]
    rcases hb with h1 | h1 <;> rcases hs with h2 | h2 <;> simp at h2 <;> simp [h1, h2]

/-- The Gram identity behind (3.4), p. 5: for symmetric, pairwise commuting coefficients the mixed terms
vanish and `(∑ c_e ⊗ M_e) (∑ c_e ⊗ M_e)ᵀ = (∑ c_e²) ⊗ I`. -/
theorem kronSum_gram {ι : Type*} [Fintype ι] {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U)
    {c : Fin 4 → Matrix ι ι ℤ} (hc : ∀ e, (c e)ᵀ = c e) (hcc : ∀ e f, c e * c f = c f * c e) :
    (∑ e, c e ⊗ₖ U e) * (∑ e, c e ⊗ₖ U e)ᵀ = (∑ e, c e * c e) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  have key : ∀ e f, (c e * c f) ⊗ₖ (U e * (U f)ᵀ) + (c f * c e) ⊗ₖ (U f * (U e)ᵀ) =
      if e = f then (c e * c e) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ) +
        (c e * c e) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ) else 0 := by
    intro e f
    split_ifs with h
    · subst h
      rw [hU.gram]
    · rw [hcc f e, ← kronecker_add, hU.anti e f h, kronecker_zero]
  have hexp : (∑ e, c e ⊗ₖ U e) * (∑ e, c e ⊗ₖ U e)ᵀ =
      ∑ e, ∑ f, (c e * c f) ⊗ₖ (U e * (U f)ᵀ) := by
    rw [transpose_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [Paley.kron_transpose, hc, ← mul_kronecker_mul]
  have h01 := key 0 1
  have h02 := key 0 2
  have h03 := key 0 3
  have h12 := key 1 2
  have h13 := key 1 3
  have h23 := key 2 3
  rw [ite_eq_right (by decide)] at h01 h02 h03 h12 h13 h23
  rw [hexp]
  simp only [Fin.sum_univ_four, hU.gram, add_kronecker]
  linear_combination (norm := abel) h01 + h02 + h03 + h12 + h13 + h23

/-- Row Gram matrix of (3.4): `2 (A² + B² + I) ⊗ I` (p. 5). -/
theorem form_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ}
    (hU : IsUnits U) {A B : Matrix ι ι ℤ} (hAs : Aᵀ = A) (hBs : Bᵀ = B) (hAB : A * B = B * A) {n : ℕ}
    (hsq : A * A + B * B = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    form U A B * (form U A B)ᵀ =
      ((2 * (n + 1) : ℕ) : ℤ) • (1 : Matrix (ι × Fin 4) (ι × Fin 4) ℤ) := by
  have hc : ∀ e, ((![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e)ᵀ =
      (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e := by
    intro e
    fin_cases e <;> simp [hAs, hBs]
  have hcc : ∀ e f, (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e *
      (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) f =
      (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) f *
      (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e := by
    intro e f
    fin_cases e <;> fin_cases f <;>
      simp [mul_add, add_mul, mul_sub, sub_mul, hAB] <;> abel
  have hsum : ∑ e, (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e *
      (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e =
      ((2 * (n + 1) : ℕ) : ℤ) • (1 : Matrix ι ι ℤ) := by
    have e1 : ∑ e, (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e *
        (![A + 1, A - 1, B, B] : Fin 4 → Matrix ι ι ℤ) e =
        (2 : ℤ) • (A * A + B * B) + (2 : ℤ) • (1 : Matrix ι ι ℤ) := by
      rw [Fin.sum_univ_four]
      change (A + 1) * (A + 1) + (A - 1) * (A - 1) + B * B + B * B = _
      noncomm_ring
    rw [e1, hsq, smul_smul, ← add_smul]
    exact congrArg (· • (1 : Matrix ι ι ℤ)) (by push_cast; ring)
  rw [form_eq_sum, kronSum_gram hU hc hcc, hsum, smul_kronecker, one_kronecker_one]

/-- (3.4) is a Hadamard matrix of order `4 |ι|` when `A² + B² = n I` and `2 |ι| = n + 1`. -/
theorem form_isHadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U) {A B : Matrix ι ι ℤ}
    (hA0 : ∀ i, A i i = 0) (hA1 : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) (hAs : Aᵀ = A) (hBs : Bᵀ = B) (hAB : A * B = B * A) {n : ℕ}
    (hsq : A * A + B * B = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hcard : 2 * Fintype.card ι = n + 1) :
    (form U A B).IsHadamard := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine isHadamard_of_pm _ (form_pm hU hA0 hA1 hB) ?_
  rw [form_gram hU hAs hBs hAB hsq, Fintype.card_prod, Fintype.card_fin]
  congr 2
  omega

/-- The sum of the four units, as a matrix with one block. `formOne Lq` is the paper's `X_1` (p. 5). -/
def formOne (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℤ :=
  (1 : Matrix (Fin 1) (Fin 1) ℤ) ⊗ₖ (∑ e, U e)

theorem spanBlocks_formOne (U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ) : SpanBlocks U (formOne U) := by
  intro i j
  refine ⟨fun _ => 1, ?_⟩
  obtain rfl := Subsingleton.elim i j
  ext h h'
  simp [blk, formOne]

/-- `X_1` is a Hadamard matrix of order 4: "by the same identities" (p. 5). -/
theorem formOne_isHadamard {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U) :
    (formOne U).IsHadamard := by
  refine isHadamard_of_pm _ ?_ ?_
  · rintro ⟨i, h⟩ ⟨j, h'⟩
    obtain rfl := Subsingleton.elim i j
    obtain ⟨e, he, hu⟩ := hU.support h h'
    have h0 : ∀ f, f ≠ e → U f h h' = 0 := fun f hf => by
      by_contra hne
      exact hf (hu f hne)
    have hv : formOne U (i, h) (i, h') = U e h h' := by
      rw [formOne, kronecker_apply, one_apply_eq, one_mul, Matrix.sum_apply]
      exact Finset.sum_eq_single e (fun f _ hf => h0 f hf) fun h => absurd (Finset.mem_univ e) h
    rw [hv]
    exact (hU.entry e h h').resolve_left he
  · have hs : formOne U = ∑ e, (1 : Matrix (Fin 1) (Fin 1) ℤ) ⊗ₖ U e := by
      simp only [formOne, Fin.sum_univ_four, kronecker_add]
    rw [hs, kronSum_gram hU (c := fun _ => 1) (fun _ => transpose_one) fun _ _ => rfl]
    simp only [Fin.sum_univ_four, mul_one, add_kronecker, one_kronecker_one, Fintype.card_prod,
      Fintype.card_fin]
    module

/-! ### The lines of the plane over `ZMod p` and the block form (3.3) -/

noncomputable section

/-- The nonzero squares of `ZMod p`. -/
abbrev Sq (p : ℕ) [Fact p.Prime] : Type := {j : ZMod p // quadraticChar (ZMod p) j = 1}

/-- One point for each pair of lines `{x, T x}`: `none` is the line of `(1, 0)`, `some j` the line of `(j, 1)`. -/
abbrev Half (p : ℕ) [Fact p.Prime] : Type := Option (Sq p)

/-- The chosen line of a pair, as a point of `Option (ZMod p)` (the index type of `HC.Paley.conf`). -/
def inc {p : ℕ} [Fact p.Prime] : Half p → Option (ZMod p)
  | none => none
  | some j => some j.1

/-- The image under `T(x₁, x₂) = (lam x₂, x₁)` of the chosen line: `(1, 0) ↦ (0, 1)`, `(j, 1) ↦ (lam, j)`. -/
def incT {p : ℕ} [Fact p.Prime] (lam : ZMod p) : Half p → Option (ZMod p)
  | none => some 0
  | some j => some (lam / j.1)

/-- The paper's `A` in (3.3). -/
def PA (p : ℕ) [Fact p.Prime] : Matrix (Half p) (Half p) ℤ :=
  Matrix.of fun a b => Paley.conf (F := ZMod p) (inc a) (inc b)

/-- The paper's `B` in (3.3). -/
def PB (p : ℕ) [Fact p.Prime] (lam : ZMod p) : Matrix (Half p) (Half p) ℤ :=
  Matrix.of fun a b => Paley.conf (F := ZMod p) (inc a) (incT lam b)

theorem PA_apply {p : ℕ} [Fact p.Prime] (a b : Half p) :
    PA p a b = Paley.conf (F := ZMod p) (inc a) (inc b) :=
  rfl

theorem PB_apply {p : ℕ} [Fact p.Prime] (lam : ZMod p) (a b : Half p) :
    PB p lam a b = Paley.conf (F := ZMod p) (inc a) (incT lam b) :=
  rfl

theorem sq_val_ne_zero {p : ℕ} [Fact p.Prime] (j : Sq p) : j.1 ≠ 0 := by
  intro h
  have := j.2
  rw [h, quadraticChar_zero] at this
  exact zero_ne_one this

theorem chi_div {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    quadraticChar (ZMod p) (a / b) = quadraticChar (ZMod p) a * quadraticChar (ZMod p) b := by
  rw [div_eq_mul_inv, map_mul, Paley.chi_inv]

theorem inc_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (inc : Half p → Option (ZMod p)) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · simp [inc] at h
  · simp [inc] at h
  · exact congrArg some (Subtype.ext (Option.some_injective _ h))

theorem incT_injective {p : ℕ} [Fact p.Prime] {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) :
    Function.Injective (incT lam : Half p → Option (ZMod p)) := by
  have hl : lam ≠ 0 := by
    rintro rfl
    simp at hlam
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd (Option.some_injective _ h).symm (div_ne_zero hl (sq_val_ne_zero b))
  · exact absurd (Option.some_injective _ h) (div_ne_zero hl (sq_val_ne_zero a))
  · have h1 : lam / a.1 = lam / b.1 := Option.some_injective _ h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    exact congrArg some (Subtype.ext (inv_injective (mul_left_cancel₀ hl h1)))

/-- The two halves are disjoint: `T` sends a chosen line to a line that is not chosen. -/
theorem incT_ne_inc {p : ℕ} [Fact p.Prime] {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) (a b : Half p) : incT lam a ≠ inc b := by
  rcases a with _ | a <;> rcases b with _ | b <;> intro h
  · simp [incT, inc] at h
  · exact sq_val_ne_zero b (Option.some_injective _ h).symm
  · simp [incT, inc] at h
  · have h1 : lam / a.1 = b.1 := Option.some_injective _ h
    have h2 := chi_div lam a.1
    rw [h1, hlam, a.2, b.2] at h2
    norm_num at h2

/-- The chosen lines and their images under `T` are all the `p + 1` lines, each once. -/
theorem halfSum_bijective {p : ℕ} [Fact p.Prime] {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) :
    Function.Bijective (Sum.elim inc (incT lam) : Half p ⊕ Half p → Option (ZMod p)) := by
  have hl : lam ≠ 0 := by
    rintro rfl
    simp at hlam
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg _ (inc_injective p h)
    · exact absurd h.symm (incT_ne_inc hlam b a)
    · exact absurd h (incT_ne_inc hlam a b)
    · exact congrArg _ (incT_injective hlam h)
  · rintro (_ | y)
    · exact ⟨Sum.inl none, rfl⟩
    · by_cases hy : y = 0
      · exact ⟨Sum.inr none, by rw [hy]; rfl⟩
      · rcases quadraticChar_dichotomy hy with h | h
        · exact ⟨Sum.inl (some ⟨y, h⟩), rfl⟩
        · refine ⟨Sum.inr (some ⟨lam / y, by rw [chi_div, hlam, h]; norm_num⟩), ?_⟩
          exact congrArg some (div_div_cancel₀ hl)

theorem card_half {p : ℕ} [Fact p.Prime] {lam : ZMod p} (hlam : quadraticChar (ZMod p) lam = -1) :
    2 * Fintype.card (Half p) = p + 1 := by
  have h := Fintype.card_of_bijective (halfSum_bijective hlam)
  rw [Fintype.card_sum, Fintype.card_option (α := ZMod p), ZMod.card] at h
  omega

/-- Applying `T` to one argument or to the other gives the same entry (p. 4). True for every `lam`. -/
theorem conf_incT_inc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (lam : ZMod p) (a b : Half p) :
    Paley.conf (F := ZMod p) (incT lam a) (inc b) = Paley.conf (F := ZMod p) (inc a) (incT lam b) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hneg : ∀ x : ZMod p, quadraticChar (ZMod p) (-x) = quadraticChar (ZMod p) x := fun x => by
    rw [Paley.chi_neg, Paley.chi_neg_one_of_one hq, one_mul]
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · change quadraticChar (ZMod p) (b.1 - 0) = 1
    rw [sub_zero, b.2]
  · change 1 = quadraticChar (ZMod p) (0 - a.1)
    rw [zero_sub, hneg, a.2]
  · change quadraticChar (ZMod p) (b.1 - lam / a.1) = quadraticChar (ZMod p) (lam / b.1 - a.1)
    have ha := sq_val_ne_zero a
    have hb := sq_val_ne_zero b
    have h1 : b.1 - lam / a.1 = (a.1 * b.1 - lam) / a.1 := by field_simp
    have h2 : lam / b.1 - a.1 = -((a.1 * b.1 - lam) / b.1) := by field_simp; ring
    rw [h1, h2, hneg, chi_div, chi_div, a.2, b.2]

/-- Applying `T` to both arguments changes the sign (p. 4). -/
theorem conf_incT_incT {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) (a b : Half p) :
    Paley.conf (F := ZMod p) (incT lam a) (incT lam b) = -Paley.conf (F := ZMod p) (inc a) (inc b) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hneg : ∀ x : ZMod p, quadraticChar (ZMod p) (-x) = quadraticChar (ZMod p) x := fun x => by
    rw [Paley.chi_neg, Paley.chi_neg_one_of_one hq, one_mul]
  rcases a with _ | a <;> rcases b with _ | b
  · change quadraticChar (ZMod p) (0 - 0) = -0
    simp
  · change quadraticChar (ZMod p) (lam / b.1 - 0) = -1
    rw [sub_zero, chi_div, hlam, b.2, mul_one]
  · change quadraticChar (ZMod p) (0 - lam / a.1) = -1
    rw [zero_sub, hneg, chi_div, hlam, a.2, mul_one]
  · change quadraticChar (ZMod p) (lam / b.1 - lam / a.1) = -quadraticChar (ZMod p) (b.1 - a.1)
    have ha := sq_val_ne_zero a
    have hb := sq_val_ne_zero b
    have h1 : lam / b.1 - lam / a.1 = -(lam * (b.1 - a.1) / (a.1 * b.1)) := by field_simp; ring
    rw [h1, hneg, chi_div, map_mul, map_mul, hlam, a.2, b.2]
    ring

theorem PA_transpose {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) : (PA p)ᵀ = PA p := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  ext a b
  exact congrFun (congrFun (Paley.conf_transpose hq) (inc a)) (inc b)

theorem PB_transpose {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (lam : ZMod p) :
    (PB p lam)ᵀ = PB p lam := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  ext a b
  exact (congrFun (congrFun (Paley.conf_transpose hq) (incT lam a)) (inc b)).trans
    (conf_incT_inc hp4 lam a b)

theorem PA_diag {p : ℕ} [Fact p.Prime] (a : Half p) : PA p a a = 0 := by
  exact Paley.conf_diag (inc a)

theorem PA_pm {p : ℕ} [Fact p.Prime] {a b : Half p} (h : a ≠ b) : PA p a b = 1 ∨ PA p a b = -1 := by
  exact Paley.conf_pm ((inc_injective p).ne h)

theorem PB_pm {p : ℕ} [Fact p.Prime] {lam : ZMod p} (hlam : quadraticChar (ZMod p) lam = -1)
    (a b : Half p) : PB p lam a b = 1 ∨ PB p lam a b = -1 := by
  exact Paley.conf_pm (incT_ne_inc hlam b a).symm

/-- The block form (3.3): on the chosen lines followed by their images, the conference matrix is
`[[A, B], [B, -A]]`. -/
theorem conf_submatrix {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) :
    (Paley.conf (F := ZMod p)).submatrix (Sum.elim (inc (p := p)) (incT lam))
        (Sum.elim (inc (p := p)) (incT lam)) =
      fromBlocks (PA p) (PB p lam) (PB p lam) (-PA p) := by
  ext (a | a) (b | b)
  · rfl
  · rfl
  · exact conf_incT_inc hp4 lam a b
  · exact conf_incT_incT hp4 hlam a b

/-- Squaring `[[A, B], [B, -A]]`: the identities of (3.3). -/
theorem sq_of_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℤ} {c : ℤ}
    (h : fromBlocks A B B (-A) * fromBlocks A B B (-A) = c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) :
    A * A + B * B = c • (1 : Matrix ι ι ℤ) ∧ A * B = B * A := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2.1
  rw [smul_zero, Matrix.mul_neg, ← sub_eq_add_neg] at h2
  exact sub_eq_zero.1 h2

/-- The square of the block form (3.3) is `p I`: the common hypothesis of `PA_sq_add` and `PA_mul_PB`. -/
theorem paleyBlocks_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) :
    fromBlocks (PA p) (PB p lam) (PB p lam) (-PA p) *
        fromBlocks (PA p) (PB p lam) (PB p lam) (-PA p) =
      (p : ℤ) • (1 : Matrix (Half p ⊕ Half p) (Half p ⊕ Half p) ℤ) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hC := Paley.conf_mul_transpose (Paley.ringChar_ne_two (F := ZMod p) (Or.inl hq))
  rw [Paley.conf_transpose hq, ZMod.card] at hC
  have hφ := halfSum_bijective hlam
  rw [← conf_submatrix hp4 hlam, ← submatrix_mul _ _ _ _ _ hφ, hC]
  ext x y
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, hφ.1.eq_iff]

/-- `A² + B² = p I` (3.3). -/
theorem PA_sq_add {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) :
    PA p * PA p + PB p lam * PB p lam = (p : ℤ) • (1 : Matrix (Half p) (Half p) ℤ) := by
  exact (sq_of_fromBlocks (paleyBlocks_sq hp4 hlam)).1

/-- `A B = B A` (3.3). -/
theorem PA_mul_PB {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p}
    (hlam : quadraticChar (ZMod p) lam = -1) : PA p * PB p lam = PB p lam * PA p := by
  exact (sq_of_fromBlocks (paleyBlocks_sq hp4 hlam)).2

/-- The matrix (3.4) built on the lines is a Hadamard matrix of order `4 w = 2 (p + 1)`. -/
theorem form_paley_isHadamard {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U) {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 1) {lam : ZMod p} (hlam : quadraticChar (ZMod p) lam = -1) :
    (form U (PA p) (PB p lam)).IsHadamard := by
  exact form_isHadamard hU PA_diag (fun a b h => PA_pm h) (PB_pm hlam) (PA_transpose hp4)
    (PB_transpose hp4 lam) (PA_mul_PB hp4 hlam) (PA_sq_add hp4 hlam) (card_half hlam)

end

/-! ### Passage to `Fin`, and Lemma 3.2 as published -/

/-- For `w` odd with `2 w - 1` prime: a Hadamard matrix of order `4 w`, cut into `w × w` blocks of side 4, every
block an integer combination of the four units `U`. -/
theorem exists_form {U : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ} (hU : IsUnits U) {w : ℕ} (hw : Odd w)
    (hp : (2 * w - 1).Prime) :
    ∃ X : Matrix (Fin w × Fin 4) (Fin w × Fin 4) ℤ, X.IsHadamard ∧ SpanBlocks U X := by
  have : Fact (2 * w - 1).Prime := ⟨hp⟩
  have hp4 : (2 * w - 1) % 4 = 1 := by
    obtain ⟨m, rfl⟩ := hw
    have := hp.two_le
    omega
  have hq : Fintype.card (ZMod (2 * w - 1)) % 4 = 1 := by rw [ZMod.card]; exact hp4
  obtain ⟨lam, hlam⟩ := quadraticChar_exists_neg_one (Paley.ringChar_ne_two (Or.inl hq))
  have hc : Fintype.card (Fin w) = Fintype.card (Half (2 * w - 1)) := by
    have := card_half hlam
    have := hp.two_le
    rw [Fintype.card_fin]
    omega
  let e : Fin w ≃ Half (2 * w - 1) := Fintype.equivOfCardEq hc
  refine ⟨(form U (PA _) (PB _ lam)).submatrix (Prod.map e id) (Prod.map e id), ?_,
    (spanBlocks_form U _ _).submatrix e e⟩
  exact (isHadamard_submatrix_equiv_iff (e.prodCongr (Equiv.refl (Fin 4)))
    (e.prodCongr (Equiv.refl (Fin 4)))).2 (form_paley_isHadamard hU hp4 hlam)

/-- The `X_w` of Lemma 3.2. -/
theorem exists_left {w : ℕ} (hw : Odd w) (hp : (2 * w - 1).Prime) :
    ∃ X : Matrix (Fin w × Fin 4) (Fin w × Fin 4) ℤ, X.IsHadamard ∧ SpanBlocks Lq X := by
  exact exists_form Lq_isUnits hw hp

/-- The `Y_w` of Lemma 3.2. -/
theorem exists_right {w : ℕ} (hw : Odd w) (hp : (2 * w - 1).Prime) :
    ∃ Y : Matrix (Fin w × Fin 4) (Fin w × Fin 4) ℤ, Y.IsHadamard ∧ SpanBlocks Rq Y := by
  exact exists_form Rq_isUnits hw hp

/-- Lemma 3.2 of the paper (pp. 4-5). For every odd `w` with `2 w - 1` prime there are Hadamard matrices `X_w`,
`Y_w` of order `4 w` (cut into blocks of side 4) such that every block of any `X_w` commutes with every block of
any `Y_w'`; and `X_1`, the sum of the four left units, may be included among the `X`. -/
theorem quatBlocks :
    ∃ X Y : (w : ℕ) → Odd w → (2 * w - 1).Prime → Matrix (Fin w × Fin 4) (Fin w × Fin 4) ℤ,
      (∀ w hw hp, (X w hw hp).IsHadamard) ∧
      (∀ w hw hp, (Y w hw hp).IsHadamard) ∧
      (formOne Lq).IsHadamard ∧
      (∀ w hw hp w' hw' hp', BlocksCommute (X w hw hp) (Y w' hw' hp')) ∧
      ∀ w' hw' hp', BlocksCommute (formOne Lq) (Y w' hw' hp') := by
  choose X hX hXs using fun (w : ℕ) (hw : Odd w) (hp : (2 * w - 1).Prime) => exists_left hw hp
  choose Y hY hYs using fun (w : ℕ) (hw : Odd w) (hp : (2 * w - 1).Prime) => exists_right hw hp
  exact ⟨X, Y, hX, hY, formOne_isHadamard Lq_isUnits,
    fun w hw hp w' hw' hp' => (hXs w hw hp).blocksCommute Lq_mul_Rq (hYs w' hw' hp'),
    fun w' hw' hp' => (spanBlocks_formOne Lq).blocksCommute Lq_mul_Rq (hYs w' hw' hp')⟩

end QuatBlocks

end HC.Density
