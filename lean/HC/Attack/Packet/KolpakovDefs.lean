/-
Kolpakov's packets, checked by machine. Part 1: definitions and tools (part 2, with the lemmas: Kolpakov.lean).

The mathematics of this file is NOT ours. The definition of a packet, the two operations on packets and the passage
to Hadamard matrices are due to Alexander Kolpakov, "Hadamard orders in short intervals", hexagonmath 2612.00445 v3
(10 December 2026), Section 2, pp. 2-3: definition, Lemma 4 (i) and (ii), Lemma 5. The proofs below follow that text.
C. Young (hexagonmath 2612.06253, Section 2.1) gives the same rules. What is added here is only the Lean version,
inside the group ring setting of this library.

Differences of form with the published definition, all recorded here:
* the variable `z` is the generator `T` of `ℤ[ZMod N]`, for every `N ≥ a`, as in `Sub.KLen` (for `N ≥ 2 a` nothing
  wraps around in the Gram matrix, so this is the published polynomial identity);
* the Gram identity is written `V V* = 2 a I` instead of `V* V = 2 a I` (equivalent for square matrices);
* the coefficients are integer matrices (the published conditions force entries `0, 1, -1`);
* the length `a = 0` is allowed.
-/
import HC.Sub.Final

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix Kronecker

namespace HC
namespace Packet

open Asym HC.Sub

noncomputable
section

/-! ### Definitions -/

/-- In every row of `M` and for each of the two colours there is exactly one nonzero entry in the columns of that
colour, and it is `1` or `-1`. -/
def RowSp {ρ ι : Type*} (χ : ι → Bool) (M : Matrix ρ ι ℤ) : Prop :=
  ∀ (i : ρ) (c : Bool), ∃ j, χ j = c ∧ (M i j = 1 ∨ M i j = -1) ∧ ∀ j', χ j' = c → j' ≠ j → M i j' = 0

/-- The published condition on a coefficient matrix: one sign per colour in every row and in every column. -/
def Sparse {ι : Type*} (χ : ι → Bool) (M : Matrix ι ι ℤ) : Prop := RowSp χ M ∧ RowSp χ Mᵀ

/-- The two colour classes have the same size. -/
def Balanced {ι : Type*} [Fintype ι] (χ : ι → Bool) : Prop :=
  Fintype.card {i // χ i = true} = Fintype.card {i // χ i = false}

/-- An integer matrix seen over `ℤ[ZMod N]`. -/
def lift (N : ℕ) {ρ ι : Type*} (M : Matrix ρ ι ℤ) : Matrix ρ ι (A N) := M.map fun z => (z : A N)

/-- The polynomial matrix `V_0 + V_1 T + ... + V_(a-1) T^(a-1)`. -/
def poly (N a : ℕ) {ι : Type*} (V : ℕ → Matrix ι ι ℤ) : Matrix ι ι (A N) :=
  ∑ s ∈ Finset.range a, mono ((s : ℕ) : ZMod N) • lift N (V s)

/-- `V` (its first `a` coefficients) is a packet of length `a` for the colouring `χ`, over `ℤ[ZMod N]`. -/
def IsPacket (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (a : ℕ)
    (V : ℕ → Matrix ι ι ℤ) : Prop :=
  (∀ s < a, Sparse χ (V s)) ∧
    poly N a V * dag (poly N a V) = ((2 * a : ℕ) : A N) • (1 : Matrix ι ι (A N))

/-- `PLen w a`: in every `ℤ[ZMod N]` with `a ≤ N` there is a Kolpakov packet of length `a` and width `2 ^ w`. The
balance of the colouring forces `w ≥ 1` (`PLen.pos`). -/
def PLen (w a : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N], a ≤ N →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (χ : ι → Bool) (V : ℕ → Matrix ι ι ℤ),
      Fintype.card ι = 2 ^ w ∧ Balanced χ ∧ IsPacket N χ a V

/-! ### Sparse matrices -/

/-- The projection onto the indices of colour `c`. -/
def proj {ι : Type*} [DecidableEq ι] (χ : ι → Bool) (c : Bool) : Matrix ι ι ℤ :=
  Matrix.diagonal fun i => if χ i = c then 1 else 0

theorem proj_transpose {ι : Type*} [DecidableEq ι] (χ : ι → Bool) (c : Bool) :
    (proj χ c)ᵀ = proj χ c := Matrix.diagonal_transpose _

/-- The intermediate-index argument: `A D_c B` has again one sign per colour in every row. -/
theorem RowSp.mul {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → Bool} {M M' : Matrix ι ι ℤ}
    (h : RowSp χ M) (h' : RowSp χ M') (d : Bool) : RowSp χ (M * (proj χ d * M')) := by
  intro i c
  obtain ⟨j, hj, hs, h0⟩ := h i d
  obtain ⟨k, hk, hs', h0'⟩ := h' j c
  have key : ∀ l, (M * (proj χ d * M')) i l = M i j * M' j l := by
    intro l
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [proj, Matrix.diagonal_mul, ite_eq_left hj, one_mul]
    · intro j' _ hne
      rw [proj, Matrix.diagonal_mul]
      by_cases hc : χ j' = d
      · rw [h0 j' hc hne, zero_mul]
      · rw [ite_eq_right hc, zero_mul, mul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  refine ⟨k, hk, ?_, fun l hl hne => ?_⟩
  · rw [key]
    rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;> rw [hs, hs'] <;> norm_num
  · rw [key, h0' l hl hne, mul_zero]

theorem Sparse.mul {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → Bool} {M M' : Matrix ι ι ℤ}
    (h : Sparse χ M) (h' : Sparse χ M') (d : Bool) : Sparse χ (M * (proj χ d * M')) := by
  refine ⟨h.1.mul h'.1 d, ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul, proj_transpose, Matrix.mul_assoc]
  exact h'.2.mul h.2 d

theorem Sparse.transpose {ι : Type*} {χ : ι → Bool} {M : Matrix ι ι ℤ} (h : Sparse χ M) :
    Sparse χ Mᵀ := ⟨h.2, h.1⟩

theorem RowSp.neg {ρ ι : Type*} {χ : ι → Bool} {M : Matrix ρ ι ℤ} (h : RowSp χ M) : RowSp χ (-M) := by
  intro i c
  obtain ⟨j, hj, hs, h0⟩ := h i c
  refine ⟨j, hj, ?_, fun j' hc hne => by rw [Matrix.neg_apply, h0 j' hc hne, neg_zero]⟩
  rw [Matrix.neg_apply]
  rcases hs with hs | hs <;> rw [hs] <;> norm_num

theorem Sparse.neg {ι : Type*} {χ : ι → Bool} {M : Matrix ι ι ℤ} (h : Sparse χ M) : Sparse χ (-M) :=
  ⟨h.1.neg, by rw [Matrix.transpose_neg]; exact h.2.neg⟩

theorem RowSp.submatrix {ι κ : Type*} {χ : ι → Bool} {M : Matrix ι ι ℤ} (h : RowSp χ M) (f : κ ≃ ι) :
    RowSp (χ ∘ f) (M.submatrix f f) := by
  intro i c
  obtain ⟨j, hj, hs, h0⟩ := h (f i) c
  refine ⟨f.symm j, by simpa using hj, by simpa using hs, fun j' hc hne => ?_⟩
  exact h0 (f j') hc fun h => hne (by rw [← h, Equiv.symm_apply_apply])

/-- Two diagonal blocks. -/
theorem RowSp.blocks_diag {ι : Type*} {χ : ι → Bool} {M M' : Matrix ι ι ℤ} (h : RowSp χ M)
    (h' : RowSp χ M') : RowSp (Sum.elim χ χ) (Matrix.fromBlocks M 0 0 M') := by
  rintro (i | i) c
  · obtain ⟨j, hj, hs, h0⟩ := h i c
    refine ⟨Sum.inl j, hj, hs, ?_⟩
    rintro (j' | j') hc hne
    · exact h0 j' hc fun h => hne (by rw [h])
    · rfl
  · obtain ⟨j, hj, hs, h0⟩ := h' i c
    refine ⟨Sum.inr j, hj, hs, ?_⟩
    rintro (j' | j') hc hne
    · rfl
    · exact h0 j' hc fun h => hne (by rw [h])

/-- Two off-diagonal blocks. -/
theorem RowSp.blocks_anti {ι : Type*} {χ : ι → Bool} {M M' : Matrix ι ι ℤ} (h : RowSp χ M)
    (h' : RowSp χ M') : RowSp (Sum.elim χ χ) (Matrix.fromBlocks 0 M M' 0) := by
  rintro (i | i) c
  · obtain ⟨j, hj, hs, h0⟩ := h i c
    refine ⟨Sum.inr j, hj, hs, ?_⟩
    rintro (j' | j') hc hne
    · rfl
    · exact h0 j' hc fun h => hne (by rw [h])
  · obtain ⟨j, hj, hs, h0⟩ := h' i c
    refine ⟨Sum.inl j, hj, hs, ?_⟩
    rintro (j' | j') hc hne
    · exact h0 j' hc fun h => hne (by rw [h])
    · rfl

theorem Sparse.blocks_diag {ι : Type*} {χ : ι → Bool} {M M' : Matrix ι ι ℤ} (h : Sparse χ M)
    (h' : Sparse χ M') : Sparse (Sum.elim χ χ) (Matrix.fromBlocks M 0 0 M') := by
  refine ⟨h.1.blocks_diag h'.1, ?_⟩
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  exact h.2.blocks_diag h'.2

theorem Sparse.blocks_anti {ι : Type*} {χ : ι → Bool} {M M' : Matrix ι ι ℤ} (h : Sparse χ M)
    (h' : Sparse χ M') : Sparse (Sum.elim χ χ) (Matrix.fromBlocks 0 M M' 0) := by
  refine ⟨h.1.blocks_anti h'.1, ?_⟩
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  exact h'.2.blocks_anti h.2

/-- The colouring of a product index set: the sum modulo two of the two colours. -/
def xcol {ι κ : Type*} (χ : ι → Bool) (ψ : κ → Bool) (p : ι × κ) : Bool := xor (χ p.1) (ψ p.2)

theorem RowSp.kron_one {ι κ : Type*} [DecidableEq κ] {χ : ι → Bool} {M : Matrix ι ι ℤ}
    (h : RowSp χ M) (ψ : κ → Bool) : RowSp (xcol χ ψ) (M ⊗ₖ (1 : Matrix κ κ ℤ)) := by
  rintro ⟨i, x⟩ c
  obtain ⟨j, hj, hs, h0⟩ := h i (xor c (ψ x))
  refine ⟨(j, x), by simp [xcol, hj], by simpa [Matrix.kroneckerMap_apply] using hs, ?_⟩
  rintro ⟨j', x'⟩ hc hne
  rw [Matrix.kroneckerMap_apply]
  by_cases hx : x = x'
  · subst hx
    rw [h0 j' (by simp only [xcol] at hc; rw [← hc]; simp) (fun h => hne (by rw [h])), zero_mul]
  · rw [Matrix.one_apply_ne hx, mul_zero]

theorem RowSp.one_kron {ι κ : Type*} [DecidableEq ι] {ψ : κ → Bool} {M : Matrix κ κ ℤ}
    (h : RowSp ψ M) (χ : ι → Bool) : RowSp (xcol χ ψ) ((1 : Matrix ι ι ℤ) ⊗ₖ M) := by
  rintro ⟨x, i⟩ c
  obtain ⟨j, hj, hs, h0⟩ := h i (xor (χ x) c)
  refine ⟨(x, j), by simp [xcol, hj], by simpa [Matrix.kroneckerMap_apply] using hs, ?_⟩
  rintro ⟨x', j'⟩ hc hne
  rw [Matrix.kroneckerMap_apply]
  by_cases hx : x = x'
  · subst hx
    rw [h0 j' (by simp only [xcol] at hc; rw [← hc]; simp) (fun h => hne (by rw [h])), mul_zero]
  · rw [Matrix.one_apply_ne hx, zero_mul]

theorem Sparse.kron_one {ι κ : Type*} [DecidableEq κ] {χ : ι → Bool} {M : Matrix ι ι ℤ}
    (h : Sparse χ M) (ψ : κ → Bool) : Sparse (xcol χ ψ) (M ⊗ₖ (1 : Matrix κ κ ℤ)) := by
  refine ⟨h.1.kron_one ψ, ?_⟩
  have := h.2.kron_one ψ
  rwa [← Matrix.transpose_one, Matrix.kroneckerMap_transpose] at this

theorem Sparse.one_kron {ι κ : Type*} [DecidableEq ι] {ψ : κ → Bool} {M : Matrix κ κ ℤ}
    (h : Sparse ψ M) (χ : ι → Bool) : Sparse (xcol χ ψ) ((1 : Matrix ι ι ℤ) ⊗ₖ M) := by
  refine ⟨h.1.one_kron χ, ?_⟩
  have := h.2.one_kron χ
  rwa [← Matrix.transpose_one, Matrix.kroneckerMap_transpose] at this

/-! ### Polynomial matrices -/

theorem lift_mul {N : ℕ} {ι : Type*} [Fintype ι] (M M' : Matrix ι ι ℤ) :
    lift N (M * M') = lift N M * lift N M' :=
  Matrix.map_mul (f := Int.castRingHom (A N))

theorem lift_zero {N : ℕ} {ι : Type*} : lift N (0 : Matrix ι ι ℤ) = 0 := by
  ext i j : 1; simp [lift]

theorem lift_smul_one {N : ℕ} {ι : Type*} [DecidableEq ι] (k : ℕ) :
    lift N (((k : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = ((k : ℕ) : A N) • (1 : Matrix ι ι (A N)) := by
  ext i j : 1
  change (((((k : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) i j : ℤ) : A N) = _
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, Matrix.one_apply_eq, Int.cast_one]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, Int.cast_zero]

theorem dag_lift {N : ℕ} {ι : Type*} (M : Matrix ι ι ℤ) : dag (lift N M) = lift N Mᵀ := by
  ext i j : 1
  rw [dag_apply]
  exact inv_intCast _

theorem poly_apply {N a : ℕ} {ι : Type*} (V : ℕ → Matrix ι ι ℤ) (i j : ι) :
    poly N a V i j = ∑ s ∈ Finset.range a, mono ((s : ℕ) : ZMod N) * ((V s i j : ℤ) : A N) := by
  rw [poly, Matrix.sum_apply]
  rfl

theorem poly_congr {N a : ℕ} {ι : Type*} {V V' : ℕ → Matrix ι ι ℤ} (h : ∀ s < a, V s = V' s) :
    poly N a V = poly N a V' := by
  unfold poly
  exact Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_range.1 hs)]

theorem poly_zero_len {N : ℕ} {ι : Type*} (V : ℕ → Matrix ι ι ℤ) : poly N 0 V = 0 := by
  simp [poly]

theorem poly_eq_zero {N a : ℕ} {ι : Type*} {V : ℕ → Matrix ι ι ℤ} (h : ∀ s < a, V s = 0) :
    poly N a V = 0 := by
  unfold poly
  exact Finset.sum_eq_zero fun s hs => by rw [h s (Finset.mem_range.1 hs), lift_zero, smul_zero]

/-- Concatenation of two pieces. -/
theorem poly_add {N : ℕ} {ι : Type*} (m n : ℕ) (V : ℕ → Matrix ι ι ℤ) :
    poly N (m + n) V = poly N m V + mono ((m : ℕ) : ZMod N) • poly N n fun s => V (m + s) := by
  rw [poly, Finset.sum_range_add, poly, poly, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, ← mono_add, Nat.cast_add]

/-- Concatenation of `m` blocks of length `n`. -/
theorem poly_mul_len {N : ℕ} {ι : Type*} (m n : ℕ) (V : ℕ → Matrix ι ι ℤ) :
    poly N (m * n) V
      = ∑ q ∈ Finset.range m, mono ((q * n : ℕ) : ZMod N) • poly N n fun s => V (q * n + s) := by
  induction m with
  | zero => simp [poly]
  | succ m ih => rw [Nat.succ_mul, poly_add, ih, Finset.sum_range_succ]

theorem lift_mul_poly {N a : ℕ} {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (V : ℕ → Matrix ι ι ℤ) :
    lift N M * poly N a V = poly N a fun s => M * V s := by
  rw [poly, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, lift_mul]

theorem poly_map_dil {N a : ℕ} {ι : Type*} (c : ℕ) (V : ℕ → Matrix ι ι ℤ) :
    (poly N a V).map (dil N c)
      = ∑ s ∈ Finset.range a, mono ((s * c : ℕ) : ZMod N) • lift N (V s) := by
  ext i j : 1
  rw [Matrix.map_apply, poly_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, dil_mono, map_intCast, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm c]
  rfl

/-- Reversal: `T^(n-1) X*` has the transposed coefficients in the opposite order. -/
theorem poly_reflect {N : ℕ} {ι : Type*} (n : ℕ) (V : ℕ → Matrix ι ι ℤ) :
    mono (((n : ℕ) : ZMod N) - 1) • dag (poly N n V) = poly N n fun s => (V (n - 1 - s))ᵀ := by
  ext i j : 1
  rw [Matrix.smul_apply, dag_apply, poly_apply, poly_apply, map_sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs := Finset.mem_range.1 hs
  rw [map_mul, inv_mono, inv_intCast, ← mul_assoc, ← mono_add, Matrix.transpose_apply]
  congr 2
  rw [Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- The delay `diag(T^(g χ))`. -/
def del (N : ℕ) {ι : Type*} [DecidableEq ι] (χ : ι → Bool) (g : ZMod N) : Matrix ι ι (A N) :=
  Matrix.diagonal fun i => if χ i = true then mono g else 1

theorem del_gram {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (g : ZMod N) :
    del N χ g * dag (del N χ g) = (1 : A N) • (1 : Matrix ι ι (A N)) := by
  rw [del, dag_diagonal, Matrix.diagonal_mul_diagonal, one_smul, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  split_ifs
  · exact mono_mul_inv_mono _
  · rw [map_one, mul_one]

theorem del_mul_poly {N a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (g : ZMod N)
    (V : ℕ → Matrix ι ι ℤ) :
    del N χ g * poly N a V
      = poly N a (fun s => proj χ false * V s) + mono g • poly N a (fun s => proj χ true * V s) := by
  ext i j : 1
  rw [del, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, poly_apply, poly_apply, poly_apply]
  simp only [proj, Matrix.diagonal_mul]
  cases χ i <;> simp

/-- The other Gram identity. It holds at length `0` too, where the matrix is `0`. -/
theorem IsPacket.gram' {N a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → Bool}
    {V : ℕ → Matrix ι ι ℤ} (h : IsPacket N χ a V) :
    dag (poly N a V) * poly N a V = ((2 * a : ℕ) : A N) • (1 : Matrix ι ι (A N)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [poly_zero_len, Matrix.mul_zero, Nat.mul_zero, Nat.cast_zero, zero_smul]
  · exact gram_comm (isRegular_natCast (by omega)) h.2

/-! ### Change of index set, canonical colouring -/

theorem IsPacket.submatrix {N a : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {χ : ι → Bool} {V : ℕ → Matrix ι ι ℤ} (h : IsPacket N χ a V) (f : κ ≃ ι) :
    IsPacket N (χ ∘ f) a fun s => (V s).submatrix f f := by
  have hp : poly N a (fun s => (V s).submatrix f f) = (poly N a V).submatrix f f := by
    ext i j : 1
    rw [Matrix.submatrix_apply, poly_apply, poly_apply]
    rfl
  refine ⟨fun s hs => ⟨(h.1 s hs).1.submatrix f, (h.1 s hs).2.submatrix f⟩, ?_⟩
  rw [hp, dag_submatrix, Matrix.submatrix_mul_equiv, h.2]
  ext i j : 1
  simp [Matrix.one_apply]

/-- A colouring is balanced as soon as a permutation of the indices exchanges the colours. -/
theorem balanced_of_flip {ι : Type*} [Fintype ι] {χ : ι → Bool} (σ : ι ≃ ι)
    (h : ∀ i, χ (σ i) = !χ i) : Balanced χ :=
  Fintype.card_congr (σ.subtypeEquiv fun i => by rw [h]; simp)

theorem Balanced.card {ι : Type*} [Fintype ι] {χ : ι → Bool} (h : Balanced χ) (c : Bool) :
    2 * Fintype.card {i // χ i = c} = Fintype.card ι := by
  have h1 := Fintype.card_congr (Equiv.sigmaFiberEquiv χ)
  rw [Fintype.card_sigma, Fintype.sum_bool] at h1
  unfold Balanced at h
  cases c <;> omega

/-- The width exponent of a packet is at least `1`. -/
theorem PLen.pos {w a : ℕ} (h : PLen w a) : 0 < w := by
  obtain ⟨ι, _, _, χ, V, hc, hb, -⟩ := h (a + 1) (Nat.le_succ a)
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have := hb.card true
    rw [hc, pow_zero] at this
    omega
  · exact hw

/-- "Simultaneously permuting rows and columns lets us match any prescribed balanced colouring": a packet can be put
on `Bool × κ`, coloured by the first coordinate. -/
theorem PLen.exists_on {v a : ℕ} (h : PLen (v + 1) a) (κ : Type) [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = 2 ^ v) (N : ℕ) [NeZero N] (hN : a ≤ N) :
    ∃ V : ℕ → Matrix (Bool × κ) (Bool × κ) ℤ, IsPacket N Prod.fst a V := by
  obtain ⟨ι, _, _, χ, V, hc, hb, hV⟩ := h N hN
  have hcard : ∀ c, Fintype.card κ = Fintype.card {i // χ i = c} := by
    intro c
    have := hb.card c
    rw [hc, pow_succ] at this
    omega
  let e : ∀ c, κ ≃ {i // χ i = c} := fun c => Fintype.equivOfCardEq (hcard c)
  let f : Bool × κ ≃ ι := (Equiv.sigmaEquivProd Bool κ).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv χ))
  have hf : χ ∘ f = Prod.fst := funext fun p => (e p.1 p.2).2
  have := hV.submatrix f
  rw [hf] at this
  exact ⟨_, this⟩

theorem balanced_fst (κ : Type*) [Fintype κ] : Balanced (Prod.fst : Bool × κ → Bool) :=
  balanced_of_flip (Equiv.prodCongr Equiv.boolNot (Equiv.refl κ)) fun _ => rfl

theorem card_bool_prod {κ : Type*} [Fintype κ] {v : ℕ} (hκ : Fintype.card κ = 2 ^ v) :
    Fintype.card (Bool × κ) = 2 ^ (v + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, hκ, pow_succ, mul_comm]

end

end Packet
end HC
