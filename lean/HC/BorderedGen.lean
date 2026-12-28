/-
Bordered Goethals-Seidel arrays for a general target on the quotient. The mathematics is known.
Nothing in the mathematics is claimed as ours. The proofs were written here; the notes (K) below give none.

Sources:
(S2) E. Hasani, A. Nellore, R. Ward (byline of the PDF: Claude), hexagon:2611.00637v1, Theorem 5, p. 7. This special
     case (sums -4(q-1) on the subgroup and 4 off it) is already in HC.Bordered, with Theorem 6 of arXiv:2610.27175v3.
     Proposition 2 (pp. 5-6) of S2 is the case m = 1 with n even (G = Z/2w, sums -4, row sums (2, 0, 0, 0), explicit border, proof).
     So width 4 does not need n odd; `width_four` below is stated for n odd only.
(K)  K. Kumar, research notes, github.com/vatskishan03/Hadamard, file NOTES.md of the folder "search", section 18: the border problem for a set
     T of characters of the quotient, and the case of all characters, which we call W. Stated there without proof. The raw
     text of section 18 was read. The paragraph on this family has Q cyclic; here Q is any finite abelian group. He
     finds the borders by computer for q = 3 and |K| even.
(WW) J. Wallis, A. L. Whiteman 1972, Theorem 12, p. 243: a border of width 4 for groups of odd order, from
     supplementary difference sets of equal size; the case m = 1, k odd (their m is not the m of this file).

Setting. G and Q are finite abelian groups, `π : G → Q` is additive and surjective, k is the size of its kernel, m = |Q|.
Four sequences on G with values 1 and -1 fill the Goethals-Seidel array; the border is constant on the cosets of the kernel.

What is proved.
(A) `general_isHadamard`, `general_hasOrder`: `τ : Q → ℤ` is any function, the four autocorrelations sum to `-τ (π s)` at
    every `s ≠ 0`, the border has any width w. If `F Fᵀ = I₄ ⊗ (τ (x - y))`, `k E Eᵀ + C Cᵀ = (4|G| + w) I` and the linear
    relation holds, the bordered matrix is Hadamard of order 4|G| + w. The value `τ 0 = w` is not a hypothesis: it follows
    from the equation on `F Fᵀ`, for every k (`target_zero`). In (K) τ is 4 times a sum of characters; here τ is arbitrary,
    but the equation on `F Fᵀ` already restricts it, so this is a change of form.
    `bordered_hasOrder_of_general` proves `HC.Bordered.bordered_hasOrder` again from (A), with the same statement.
(B) `full_isHadamard`, `full_hasOrder`: the case W. Sums -4m on the non-zero elements of the kernel and 0 off it, width 4m;
    F, E and C are Hadamard matrices of order 4m with `K₀ Eᵀ + F Cᵀ = 0`, where K₀ is the array of the coset sums. Order
    4|G| + 4m. It is enough that C has entries 1 and -1 (`full_corner_isHadamard`).
(C) `free_isHadamard`, `free_hasOrder`, `free_cyclic`: in the case W with k odd, every coset sum is 1 or -1
    (`cosetSum_pm`), K₀ is Hadamard of order 4m (`gsQ_isHadamard`), and the border F = -K₀, C = E works for every Hadamard
    matrix E of order 4m, for instance E = K₀. So no hypothesis on a border is left. `width_four` is the case m = 1 for
    G = ZMod n, n odd: order 4n + 4.
    For m = 1 this is Theorem 12 of (WW). For m > 1 we did not find (C) stated; it follows at once from (K), and we
    make no claim on it.
(D) Instances of orders 16, 24 and 48, by `decide` on the hypotheses (data found by a small script of ours). These orders
    are classical. The instances only show that the hypotheses can be met.

Not covered: k even in (C) (by hand: the coset sums are then even, so K₀ is not a sign matrix; (B) applies then if a
border is given); the converse of (A).
-/
import HC.Bordered

open Matrix

namespace HC
namespace BorderedGen

open HC.Bordered

/-! ### Fibres of the quotient map -/

section Kernel
variable {G Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup Q] [Fintype Q]

theorem card_ker_mul (π : G →+ Q) (hπ : Function.Surjective π) :
    Nat.card π.ker * Fintype.card Q = Fintype.card G := by
  have h := AddSubgroup.card_mul_index π.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hπ, AddSubgroup.card_top] at h
  simpa only [Nat.card_eq_fintype_card] using h

theorem sum_pull_ker [DecidableEq Q] (π : G →+ Q) (hπ : Function.Surjective π) (u : Q → ℤ) :
    ∑ z, u (π z) = (Nat.card π.ker : ℤ) * ∑ c, u c := by
  have hq : (Fintype.card Q : ℤ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hk : (Nat.card π.ker : ℤ) * Fintype.card Q = Fintype.card G := by exact_mod_cast card_ker_mul π hπ
  apply mul_left_cancel₀ hq
  rw [sum_pull π hπ u, ← hk]; ring

end Kernel

section General
variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The target and the array of the coset sums -/

omit [DecidableEq G] [Fintype Q] [DecidableEq Q] in
/-- The four autocorrelations sum to `-τ (π s)` at every `s ≠ 0`. Nothing is asked at `s = 0`. -/
def Target (π : G →+ Q) (τ : Q → ℤ) (a b c d : G → ℤ) : Prop :=
  ∀ s : G, s ≠ 0 → pafG a s + pafG b s + pafG c s + pafG d s = -τ (π s)

omit [Fintype Q] [DecidableEq Q] in
/-- The matrix with entry `δ_ij τ (x - y)` at `((i, x), (j, y))`. -/
def blockT (τ : Q → ℤ) : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ :=
  fun p r => if p.1 = r.1 then τ (p.2 - r.2) else 0

omit [Fintype Q] [DecidableEq Q] [DecidableEq ι] in
/-- The value of `τ` at `0` is the width of the border. It is forced by the Gram equation of `F` and the signs of `F`,
for every size of the kernel. -/
theorem target_zero (τ : Q → ℤ) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F) (hFF : F * Fᵀ = blockT τ) :
    τ 0 = Fintype.card ι := by
  have h := congrFun (congrFun hFF (0, 0)) (0, 0)
  have h1 : ∀ j, F (0, 0) j * F (0, 0) j = 1 := fun j => by
    rcases hF (0, 0) j with h | h <;> rw [h] <;> norm_num
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h1, blockT, ↓reduceIte, sub_self, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h.symm

variable {π : G →+ Q} {τ : Q → ℤ} {a b c d : G → ℤ}

omit [Fintype Q] [DecidableEq Q] in
theorem target_value
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : Target π τ a b c d) (s : G) :
    pafG a s + pafG b s + pafG c s + pafG d s =
      (if s = 0 then 4 * (Fintype.card G : ℤ) + τ 0 else 0) - τ (π s) := by
  by_cases hs : s = 0
  · subst hs
    simp only [pafG_zero a ha, pafG_zero b hb, pafG_zero c hc, pafG_zero d hd, ↓reduceIte, map_zero]
    ring
  · rw [h s hs]; simp only [hs, ↓reduceIte, zero_sub]

omit [DecidableEq G] in
/-- The autocorrelation of the coset sums is the coset sum of the autocorrelation. -/
theorem pafG_cosetSum (π : G →+ Q) (f : G → ℤ) (e : Q) :
    pafG (cosetSum π f) e = ∑ s, if π s = e then pafG f s else 0 := by
  have h1 : pafG (cosetSum π f) e = ∑ x, f x * cosetSum π f (π x + e) :=
    (sum_mul_pull π f fun t => cosetSum π f (t + e)).symm
  have h2 : ∀ x, cosetSum π f (π x + e) = ∑ s, if π s = e then f (x + s) else 0 := fun x => by
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun s => ?_).symm
    simp
  rw [h1]
  simp only [h2, Finset.mul_sum, pafG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : π s = e <;> simp [hs]

/-- The four autocorrelations of the coset sums. -/
theorem target_cosetSum (hπ : Function.Surjective π)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : Target π τ a b c d) (e : Q) :
    pafG (cosetSum π a) e + pafG (cosetSum π b) e + pafG (cosetSum π c) e + pafG (cosetSum π d) e =
      (if e = 0 then 4 * (Fintype.card G : ℤ) + τ 0 else 0) - Nat.card π.ker * τ e := by
  simp only [pafG_cosetSum, ← Finset.sum_add_distrib]
  have h1 : ∀ s : G, ((if π s = e then pafG a s else 0) + (if π s = e then pafG b s else 0)
      + (if π s = e then pafG c s else 0) + (if π s = e then pafG d s else 0)) =
      (if s = 0 then (if e = 0 then 4 * (Fintype.card G : ℤ) + τ 0 else 0) else 0)
        - (if π s = e then τ e else 0) := fun s => by
    have hv := target_value ha hb hc hd h s
    by_cases hs : π s = e
    · simp only [hs, ↓reduceIte]
      rw [hv, hs]
      by_cases h0 : s = 0
      · have he : e = 0 := by rw [← hs, h0, map_zero]
        simp [h0, he]
      · simp [h0]
    · by_cases h0 : s = 0
      · have he : e ≠ 0 := fun he => hs (by rw [h0, map_zero, he])
        simp [hs, he]
      · simp [hs, h0]
  simp only [h1, Finset.sum_sub_distrib]
  rw [sum_pull_ker π hπ fun t => if t = e then τ e else 0]
  simp

/-- Gram matrix of the array `K₀` of the coset sums: `K₀ K₀ᵀ = (4|G| + τ 0) I - k (I₄ ⊗ (τ (x - y)))`. -/
theorem gsQ_gram (hπ : Function.Surjective π)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : Target π τ a b c d) :
    gsQ π a b c d * (gsQ π a b c d)ᵀ =
      (4 * Fintype.card G + τ 0 : ℤ) • (1 : Matrix _ _ ℤ) - (Nat.card π.ker : ℤ) • blockT τ := by
  ext ⟨I, x⟩ ⟨J, y⟩
  rw [gsQ, gsG_gram, target_cosetSum hπ ha hb hc hd h]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, blockT, Prod.mk.injEq, sub_eq_zero]
  by_cases hIJ : I = J <;> by_cases hxy : x = y <;> simp [hIJ, hxy]

omit [DecidableEq G] [DecidableEq ι] in
/-- The linear relation can be read on the quotient. -/
theorem lin_iff (hπ : Function.Surjective π) (a b c d : G → ℤ) (C : Matrix ι ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ)
    (F : Matrix (Fin 4 × Q) ι ℤ) :
    gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Cᵀ = 0 ↔ gsQ π a b c d * Eᵀ + F * Cᵀ = 0 := by
  have h1 : (pullCols π E)ᵀ = pullRows π Eᵀ := rfl
  have h2 : pullRows π F * Cᵀ = pullRows π (F * Cᵀ) := rfl
  rw [h1, h2, gsG_mul_pullRows]
  constructor
  · intro h
    ext ⟨I, e⟩ j
    obtain ⟨x, rfl⟩ := hπ e
    exact congrFun (congrFun h (I, x)) j
  · intro h
    ext p j
    exact congrFun (congrFun h (p.1, π p.2)) j

/-! ### (A) The reduction to the quotient -/

/-- **(A)** The border problem for a general target `τ` on the quotient. The border is constant on cosets; the equations
are on the quotient, with `k` the size of the kernel. That `τ 0` is the width is a consequence (`target_zero`). -/
theorem general_isHadamard (π : G →+ Q) (hπ : Function.Surjective π) (τ : Q → ℤ) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hτ : Target π τ a b c d)
    (C : Matrix ι ι ℤ) (hC : PM C)
    (E : Matrix ι (Fin 4 × Q) ℤ) (hE : PM E) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F)
    (hFF : F * Fᵀ = blockT τ)
    (hEC : (Nat.card π.ker : ℤ) • (E * Eᵀ) + C * Cᵀ =
      (4 * Fintype.card G + Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ))
    (hlin : gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Cᵀ = 0) :
    (borderedMatrix π a b c d C E F).IsHadamard := by
  have hτ0 := target_zero τ F hF hFF
  have h11 : pullCols π E * (pullCols π E)ᵀ = (Nat.card π.ker : ℤ) • (E * Eᵀ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, pullCols, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum (s := (Finset.univ : Finset (Fin 4)))]
    exact Finset.sum_congr rfl fun I _ => sum_pull_ker π hπ fun e => E i (I, e) * E j (I, e)
  have h22 : pullRows π F * (pullRows π F)ᵀ + gsG a b c d * (gsG a b c d)ᵀ =
      (4 * Fintype.card G + Fintype.card ι : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    ext ⟨I, x⟩ ⟨J, y⟩
    have h1 : (pullRows π F * (pullRows π F)ᵀ) (I, x) (J, y) = (F * Fᵀ) (I, π x) (J, π y) := rfl
    rw [Matrix.add_apply, h1, hFF, gsG_gram, target_value ha hb hc hd hτ, hτ0]
    simp only [blockT, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, map_sub, sub_eq_zero]
    by_cases hIJ : I = J <;> by_cases hxy : x = y <;> simp [hIJ, hxy]
  have h12 : C * (pullRows π F)ᵀ + pullCols π E * (gsG a b c d)ᵀ = 0 := by
    have := congrArg Matrix.transpose hlin
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [add_comm]; exact this
  refine isHadamard_of _ ?_ ?_
  · rintro (i | ⟨I, x⟩) (j | ⟨J, y⟩)
    · exact hC _ _
    · exact hE _ _
    · exact hF _ _
    · exact gsG_pm a b c d ha hb hc hd _ _
  · have hcard : (Fintype.card (ι ⊕ (Fin 4 × G)) : ℤ) = 4 * Fintype.card G + Fintype.card ι := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hcard, borderedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h11, h12, h22,
      add_comm (C * Cᵀ), hEC, add_comm (pullRows π F * Cᵀ), hlin, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero, smul_zero]

omit [AddCommGroup G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q] in
theorem hasOrder_of_block (H : Matrix (ι ⊕ (Fin 4 × G)) (ι ⊕ (Fin 4 × G)) ℤ) (hH : H.IsHadamard) :
    HasOrder (4 * Fintype.card G + Fintype.card ι) := by
  have hcard : Fintype.card (ι ⊕ (Fin 4 × G)) = 4 * Fintype.card G + Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq hcard) (Fintype.equivFinOfCardEq hcard)⟩

/-- **(A)** as an order: `4|G| + w`, with `w = |ι|` the width of the border. -/
theorem general_hasOrder (π : G →+ Q) (hπ : Function.Surjective π) (τ : Q → ℤ) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hτ : Target π τ a b c d)
    (C : Matrix ι ι ℤ) (hC : PM C)
    (E : Matrix ι (Fin 4 × Q) ℤ) (hE : PM E) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F)
    (hFF : F * Fᵀ = blockT τ)
    (hEC : (Nat.card π.ker : ℤ) • (E * Eᵀ) + C * Cᵀ =
      (4 * Fintype.card G + Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ))
    (hlin : gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Cᵀ = 0) :
    HasOrder (4 * Fintype.card G + Fintype.card ι) :=
  hasOrder_of_block _ (general_isHadamard π hπ τ a b c d ha hb hc hd hτ C hC E hE F hF hFF hEC hlin)

theorem gram_of_isHadamard {A : Matrix ι ι ℤ} (hA : A.IsHadamard) :
    A * Aᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) := by
  have := hA.mul_conjTranspose
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem pm_of_isHadamard {A : Matrix ι ι ℤ} (hA : A.IsHadamard) : PM A :=
  fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j)

/-- `HC.Bordered.bordered_hasOrder`, with the same statement, as a corollary of (A): `τ` is `4(q-1)` at `0` and `-4`
elsewhere. -/
theorem bordered_hasOrder_of_general (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : Core π a b c d) (hw : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (K : Matrix ι ι ℤ) (hK : K.IsHadamard)
    (E : Matrix ι (Fin 4 × Q) ℤ) (hE : PM E) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F)
    (hEE : E * Eᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix ι ι ℤ))
    (hFF : F * Fᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • blockJ Q)
    (hlin : gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Kᵀ = 0) :
    HasOrder (4 * Fintype.card G + 4 * (Fintype.card Q - 1)) := by
  have hk : (Nat.card π.ker : ℤ) * Fintype.card Q = Fintype.card G := by exact_mod_cast card_ker_mul π hπ
  have hwidth : 4 * (Fintype.card Q - 1) = Fintype.card ι := by omega
  rw [hwidth]
  refine general_hasOrder π hπ (fun e => if e = 0 then 4 * ((Fintype.card Q : ℤ) - 1) else -4) a b c d ha hb hc hd
    (fun s hs => ?_) K (pm_of_isHadamard hK) E hE F hF ?_ ?_ hlin
  · rw [hcore s hs]
    by_cases h : π s = 0 <;> simp [h]
  · rw [hFF]
    ext ⟨I, x⟩ ⟨J, y⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, blockJ, blockT, Prod.mk.injEq,
      sub_eq_zero]
    by_cases hIJ : I = J <;> by_cases hxy : x = y <;> simp [hIJ, hxy]
    ring
  · rw [hEE, gram_of_isHadamard hK, smul_smul, ← add_smul, ← hk]
    congr 1; ring

/-! ### (B) Sum 0 off the kernel, width `4m` -/

/-- The condition of the case W: with `m = |Q|`, the four autocorrelations sum to `-4m` on the non-zero elements of the
kernel and to `0` off the kernel. -/
def FullCore (π : G →+ Q) (a b c d : G → ℤ) : Prop :=
  ∀ s : G, s ≠ 0 → pafG a s + pafG b s + pafG c s + pafG d s =
    if π s = 0 then -(4 * (Fintype.card Q : ℤ)) else 0

omit [DecidableEq G] in
theorem fullCore_target (h : FullCore π a b c d) :
    Target π (fun e => if e = 0 then 4 * (Fintype.card Q : ℤ) else 0) a b c d := fun s hs => by
  rw [h s hs]; by_cases hs : π s = 0 <;> simp [hs]

theorem blockT_full : blockT (fun e : Q => if e = 0 then 4 * (Fintype.card Q : ℤ) else 0) =
    (4 * Fintype.card Q : ℤ) • (1 : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) := by
  ext ⟨I, x⟩ ⟨J, y⟩
  simp only [blockT, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, sub_eq_zero]
  by_cases hIJ : I = J <;> by_cases hxy : x = y <;> simp [hIJ, hxy]

/-- In the case W the array of the coset sums satisfies `K₀ K₀ᵀ = 4m I`, for every size of the kernel. -/
theorem gsQ_gram_full (hπ : Function.Surjective π)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : FullCore π a b c d) :
    gsQ π a b c d * (gsQ π a b c d)ᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix _ _ ℤ) := by
  have hk : (Nat.card π.ker : ℤ) * Fintype.card Q = Fintype.card G := by exact_mod_cast card_ker_mul π hπ
  rw [gsQ_gram hπ ha hb hc hd (fullCore_target h), blockT_full, smul_smul, ← sub_smul, ← hk]
  congr 1; simp only [↓reduceIte]; ring

omit [AddCommGroup Q] [DecidableEq Q] in
theorem card_block : (Fintype.card (Fin 4 × Q) : ℤ) = 4 * Fintype.card Q := by
  simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring

/-- **(B)**, the case W. `F`, `E`, `C` are Hadamard matrices of order `4m`, linked by the linear relation, written on the
quotient with the array of the coset sums. -/
theorem full_isHadamard (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : FullCore π a b c d)
    (F E C : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) (hF : F.IsHadamard) (hE : E.IsHadamard) (hC : C.IsHadamard)
    (hlin : gsQ π a b c d * Eᵀ + F * Cᵀ = 0) :
    (borderedMatrix π a b c d C E F).IsHadamard := by
  have hk : (Nat.card π.ker : ℤ) * Fintype.card Q = Fintype.card G := by exact_mod_cast card_ker_mul π hπ
  refine general_isHadamard π hπ _ a b c d ha hb hc hd (fullCore_target hcore) C (pm_of_isHadamard hC)
    E (pm_of_isHadamard hE) F (pm_of_isHadamard hF) ?_ ?_ ((lin_iff hπ a b c d C E F).mpr hlin)
  · rw [blockT_full, gram_of_isHadamard hF, card_block]
  · rw [gram_of_isHadamard hE, gram_of_isHadamard hC, card_block, smul_smul, ← add_smul, ← hk]
    congr 1; ring

/-- **(B)** as an order: `4|G| + 4m`, `m = |Q|`. -/
theorem full_hasOrder (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : FullCore π a b c d)
    (F E C : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) (hF : F.IsHadamard) (hE : E.IsHadamard) (hC : C.IsHadamard)
    (hlin : gsQ π a b c d * Eᵀ + F * Cᵀ = 0) :
    HasOrder (4 * Fintype.card G + 4 * Fintype.card Q) := by
  have := hasOrder_of_block _ (full_isHadamard π hπ a b c d ha hb hc hd hcore F E C hF hE hC hlin)
  rwa [Fintype.card_prod, Fintype.card_fin] at this

/-- In (B) it is enough to ask that `C` has entries `1` and `-1`: the linear relation then makes it Hadamard. -/
theorem full_corner_isHadamard (hπ : Function.Surjective π)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : FullCore π a b c d)
    (F E C : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) (hF : F.IsHadamard) (hE : E.IsHadamard) (hC : PM C)
    (hlin : gsQ π a b c d * Eᵀ + F * Cᵀ = 0) : C.IsHadamard := by
  set K₀ := gsQ π a b c d with hK₀
  set q : ℤ := 4 * Fintype.card Q with hqdef
  have hq : q ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
    positivity
  have hKK : K₀ * K₀ᵀ = q • (1 : Matrix _ _ ℤ) := gsQ_gram_full hπ ha hb hc hd hcore
  have hKK' : K₀ᵀ * K₀ = q • (1 : Matrix _ _ ℤ) := by
    have := gram_comm rfl K₀ᵀ q hq (by rw [Matrix.transpose_transpose]; exact hKK)
    rwa [Matrix.transpose_transpose] at this
  have hFF := gram_of_isHadamard hF
  have hFF' : Fᵀ * F = q • (1 : Matrix _ _ ℤ) := by
    have := gram_comm rfl Fᵀ q hq (by rw [Matrix.transpose_transpose, hFF, card_block])
    rwa [Matrix.transpose_transpose] at this
  have hEE := gram_of_isHadamard hE
  rw [card_block] at hEE
  have h1 : F * Cᵀ = -(K₀ * Eᵀ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hlin
  have h2 : C * Fᵀ = -(E * K₀ᵀ) := by
    have := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul] using this
  refine isHadamard_of C hC ?_
  rw [card_block]
  have h : q • (C * Cᵀ) = q • (q • (1 : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ)) := by
    calc q • (C * Cᵀ) = C * (Fᵀ * F) * Cᵀ := by
          rw [hFF', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (C * Fᵀ) * (F * Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = E * (K₀ᵀ * K₀) * Eᵀ := by
          rw [h1, h2]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = q • (q • (1 : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ)) := by
          rw [hKK', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hEE]
  exact smul_right_injective _ hq h

/-! ### (C) A kernel of odd size: no hypothesis on the border -/

omit [DecidableEq G] in
/-- A coset sum of a sign function is odd when the kernel has odd size. -/
theorem cosetSum_odd (hπ : Function.Surjective π) (hodd : Odd (Nat.card π.ker)) (f : G → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (e : Q) : Odd (cosetSum π f e) := by
  have h1 : ∀ x, ∃ t : ℤ, f x = 1 + 2 * t := fun x => by
    rcases hf x with h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  choose g hg using h1
  have h2 : cosetSum π f e = (Nat.card π.ker : ℤ) + 2 * ∑ x, if π x = e then g x else 0 := by
    have h3 := sum_pull_ker π hπ fun t => if t = e then (1 : ℤ) else 0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h3
    rw [← h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : π x = e <;> simp [hx, hg x]
  rw [h2]
  exact Odd.add_even (by exact_mod_cast hodd) (even_two_mul _)

/-- In the case W with a kernel of odd size, every coset sum of the four sequences is `1` or `-1`. -/
theorem cosetSum_pm (hπ : Function.Surjective π) (hodd : Odd (Nat.card π.ker))
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : FullCore π a b c d) (e : Q) :
    (cosetSum π a e = 1 ∨ cosetSum π a e = -1) ∧ (cosetSum π b e = 1 ∨ cosetSum π b e = -1) ∧
      (cosetSum π c e = 1 ∨ cosetSum π c e = -1) ∧ (cosetSum π d e = 1 ∨ cosetSum π d e = -1) := by
  have hk : (Nat.card π.ker : ℤ) * Fintype.card Q = Fintype.card G := by exact_mod_cast card_ker_mul π hπ
  have sq : ∀ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∀ t, 1 ≤ cosetSum π f t * cosetSum π f t := fun f hf t => by
    have h0 : cosetSum π f t ≠ 0 := fun h0 => by
      have := cosetSum_odd hπ hodd f hf t
      rw [h0] at this; exact absurd this (by decide)
    have := mul_self_pos.mpr h0
    omega
  have hs := target_cosetSum hπ ha hb hc hd (fullCore_target h) 0
  simp only [pafG, add_zero, ↓reduceIte, ← Finset.sum_add_distrib] at hs
  have hz : ∑ t, (cosetSum π a t * cosetSum π a t + cosetSum π b t * cosetSum π b t
      + cosetSum π c t * cosetSum π c t + cosetSum π d t * cosetSum π d t - 4) = 0 := by
    rw [Finset.sum_sub_distrib, hs, ← hk]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
    have := sq a ha t; have := sq b hb t; have := sq c hc t; have := sq d hd t; linarith).mp hz e (Finset.mem_univ e)
  have := sq a ha e; have := sq b hb e; have := sq c hc e; have := sq d hd e
  exact ⟨mul_self_eq_one_iff.mp (by linarith), mul_self_eq_one_iff.mp (by linarith),
    mul_self_eq_one_iff.mp (by linarith), mul_self_eq_one_iff.mp (by linarith)⟩

/-- In the case W with a kernel of odd size, the array `K₀` of the coset sums is a Hadamard matrix of order `4m`. -/
theorem gsQ_isHadamard (hπ : Function.Surjective π) (hodd : Odd (Nat.card π.ker))
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : FullCore π a b c d) :
    (gsQ π a b c d).IsHadamard := by
  have hpm := cosetSum_pm hπ hodd ha hb hc hd h
  refine isHadamard_of _ (gsG_pm _ _ _ _ (fun e => (hpm e).1) (fun e => (hpm e).2.1) (fun e => (hpm e).2.2.1)
    fun e => (hpm e).2.2.2) ?_
  rw [card_block]
  exact gsQ_gram_full hπ ha hb hc hd h

/-- **(C)** The border built from `K₀` and any Hadamard matrix `E` of order `4m`: left border `-K₀`, top border `E`,
corner `E`. -/
theorem free_isHadamard (π : G →+ Q) (hπ : Function.Surjective π) (hodd : Odd (Nat.card π.ker)) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (hcore : FullCore π a b c d)
    (E : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) (hE : E.IsHadamard) :
    (borderedMatrix π a b c d E E (-gsQ π a b c d)).IsHadamard := by
  have hK := gsQ_isHadamard hπ hodd ha hb hc hd hcore
  have hN : (-gsQ π a b c d).IsHadamard := by
    refine isHadamard_of _ (fun i j => GS.pm_neg (pm_of_isHadamard hK i j)) ?_
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, gram_of_isHadamard hK]
  exact full_isHadamard π hπ a b c d ha hb hc hd hcore _ E E hN hE hE (by rw [Matrix.neg_mul, add_neg_cancel])

/-- **(C)** as an order: `4|G| + 4m`, `m = |Q|`, with no hypothesis on a border (take `E = K₀`). -/
theorem free_hasOrder (π : G →+ Q) (hπ : Function.Surjective π) (hodd : Odd (Nat.card π.ker)) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (hcore : FullCore π a b c d) :
    HasOrder (4 * Fintype.card G + 4 * Fintype.card Q) := by
  have := hasOrder_of_block _ (free_isHadamard π hπ hodd a b c d ha hb hc hd hcore _
    (gsQ_isHadamard hπ hodd ha hb hc hd hcore))
  rwa [Fintype.card_prod, Fintype.card_fin] at this

end General

/-! ### The cyclic case, and width 4 -/

section Cyclic

/-- (C) for `G = ZMod n` and the subgroup of the multiples of `m`, `m ∣ n`, with `n / m` odd. -/
theorem free_cyclic {n m : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n) (hodd : Odd (n / m)) (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s =
      if ZMod.castHom hm (ZMod m) s = 0 then -(4 * (m : ℤ)) else 0) :
    HasOrder (4 * n + 4 * m) := by
  have hk := card_ker_mul (red hm) (red_surjective hm)
  rw [ZMod.card, ZMod.card] at hk
  have hk' : n / m = Nat.card (red hm).ker := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne m)) hk.symm
  have := free_hasOrder (red hm) (red_surjective hm) (hk' ▸ hodd) a b c d ha hb hc hd
    (fun s hs => by rw [ZMod.card]; exact hpaf s hs)
  simpa only [ZMod.card] using this

/-- The case `m = 1`: `n` odd, the four autocorrelations sum to `-4` at every non-zero shift, order `4n + 4`. The
classical border of width 4 (Wallis and Whiteman 1972, Theorem 12). -/
theorem width_four {n : ℕ} [NeZero n] (hn : Odd n) (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = -4) :
    HasOrder (4 * n + 4) :=
  free_cyclic (m := 1) (one_dvd n) (by rwa [Nat.div_one]) a b c d ha hb hc hd fun s hs => by
    rw [hpaf s hs, ite_eq_left (Subsingleton.elim _ _)]; norm_num

end Cyclic

/-! ### (D) Instances -/

def a16 : ZMod 3 → ℤ := ![1, 1, -1]
def b16 : ZMod 3 → ℤ := ![1, 1, -1]
def c16 : ZMod 3 → ℤ := ![1, 1, -1]
def d16 : ZMod 3 → ℤ := ![1, 1, -1]

def a24 : ZMod 5 → ℤ := ![1, 1, -1, 1, -1]
def b24 : ZMod 5 → ℤ := ![1, 1, -1, 1, -1]
def c24 : ZMod 5 → ℤ := ![1, 1, 1, -1, -1]
def d24 : ZMod 5 → ℤ := ![1, 1, 1, -1, -1]

def a48 : ZMod 9 → ℤ := ![1, 1, -1, 1, -1, 1, -1, 1, -1]
def b48 : ZMod 9 → ℤ := ![1, 1, 1, -1, -1, 1, 1, -1, -1]
def c48 : ZMod 9 → ℤ := ![1, 1, 1, 1, -1, 1, -1, -1, -1]
def d48 : ZMod 9 → ℤ := ![1, 1, 1, 1, 1, 1, -1, -1, -1]

/-- Order 16 = 4*3 + 4 (`G = ZMod 3`, `m = 1`). -/
theorem hasOrder_sixteen_via_width_four : HasOrder 16 :=
  width_four (n := 3) (by decide) a16 b16 c16 d16 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Order 24 = 4*5 + 4 (`G = ZMod 5`, `m = 1`). -/
theorem hasOrder_twentyfour_via_width_four : HasOrder 24 :=
  width_four (n := 5) (by decide) a24 b24 c24 d24 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Order 48 = 4*9 + 12 (`G = ZMod 9`, kernel `{0, 3, 6}`, `m = 3`). -/
theorem hasOrder_fortyeight_via_free : HasOrder 48 :=
  free_cyclic (n := 9) (m := 3) (by decide) (by decide) a48 b48 c48 d48 (by decide) (by decide) (by decide) (by decide)
    (by decide)
end BorderedGen
end HC
