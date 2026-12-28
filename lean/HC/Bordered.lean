/-
Bordered Goethals-Seidel arrays. A port of a known theorem; nothing here is ours.

Sources, both opened and read for this port (S1 pp. 3-6, S2 pp. 4-9; S2 is a preprint, not peer reviewed):
(S1) R. Egan, I. Kotsireas, S. London, P. Ó Catháin, "Recent progress in the construction of Hadamard matrices",
     arXiv:2610.27175v3, Theorem 6, pp. 5-6 (its condition (3) is on p. 4, its array is Theorem 3, p. 3).
(S2) E. Hasani, A. Nellore, R. Ward (byline of the PDF: Claude), hexagon:2611.00637v1, Theorem 5, p. 7,
     with Lemma 4, p. 7, and the core condition (4), p. 6. By its p. 4, the constructions, proofs and text are the
     system's, and the three named proposed corrections to the text.

What is covered.
- Theorem 6 of S1 (`bordered_isHadamard`, `bordered_hasOrder`) and Theorem 5 of S2 (`frame_corner_isHadamard`,
  `frame_isHadamard`, `frame_hasOrder`), for ANY finite abelian group G with a surjective additive map `π` onto a
  finite abelian group Q. The subgroup of the sources (S in S1, N in S2) is the kernel of `π`. The general case is
  no harder than the cyclic one: the nine sum lemmas f1 to f9 of HC.GoethalsSeidel hold
  with the same proofs.
- The cyclic case G = ZMod n, Q = ZMod m, m dividing n, is a corollary, stated with the library's `paf` and
  `GS.gsMatrix` (`bordered_cyclic`, `frame_cyclic`).
- The remark of S2, p. 7, after the proof of Theorem 5, that the frame conditions are also necessary, is NOT ported.

Small cases of the hypotheses. Write q for the size of Q, b for the width.
- q = 1 (the sources exclude it: S1 asks a proper subgroup, S2 an even index). Then b = 0, the core condition says that
  the autocorrelations sum to 0 at every non-zero shift, and the statements give the plain Goethals-Seidel theorem.
  It is allowed here and it is true: `goethalsSeidel_of_frame` recovers the plain theorem from the case m = 1.
- q odd, q > 1: a sign vector of odd length has no zero sum, so no frame exists and the theorem says nothing. S2 asks
  for q even; that hypothesis is not needed and is not stated.
- q = 2: b = 4. See the instance of order 20.
- n = m (trivial kernel): the case "s in the subgroup, s not 0" is empty and the core condition asks for the sum 4 at
  every non-zero shift. True and allowed.

Redundant hypotheses. By hand reasoning only, not proved in this file: for a non-empty border, each of the following
can be dropped when it is dropped alone.
- Theorem 5: the zero sums of `D`, or the zero sums of `E`.
- Theorem 6: `hEE`, or `hFF`, or the width condition `hw`.
- Surjectivity of `π`, in both theorems: dropping it adds only the case q = 2 with the zero map, where the conclusion
  is still true.
The sources state these hypotheses, or their equivalents, and they are kept here.

Instances, proved here by `decide` on the hypotheses (data found by a small script of ours):
- order 20: G = ZMod 4, Q = ZMod 2, width 4, through Theorem 6 (`hasOrder_twenty_via_bordered`) and through Theorem 5
  (`hasOrder_twenty_via_frame`);
- order 44: G = ZMod 8, Q = ZMod 4, width 12, through Theorem 5 (`hasOrder_fortyfour_via_frame`).
These orders are classical. The instances only show that the hypotheses can be met.
-/
import HC.GoethalsSeidel

open Matrix

namespace HC
namespace Bordered

/-! ### Autocorrelation and the Goethals-Seidel array over a finite abelian group -/

section Group
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Periodic autocorrelation over a finite abelian group; on `ZMod n` it is `HC.paf`. -/
def pafG (f : G → ℤ) (s : G) : ℤ := ∑ x, f x * f (x + s)

/-- `SG f g e = ∑ w, f w * g (w + e)`. -/
def SG (f g : G → ℤ) (e : G) : ℤ := ∑ w, f w * g (w + e)
/-- `TG f g e = ∑ w, f w * g (e - w)`. -/
def TG (f g : G → ℤ) (e : G) : ℤ := ∑ w, f w * g (e - w)

section forms
variable (f g : G → ℤ) (x y : G)

theorem f1 : ∑ z, f (z - x) * g (z - y) = SG f g (x - y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> abel).symm
theorem f2 : ∑ z, f (z - x) * g (-y - z) = TG f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> abel).symm
theorem f3 : ∑ z, f (z - x) * g (y + z) = SG f g (x + y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> abel).symm
theorem f4 : ∑ z, f (-x - z) * g (z - y) = TG f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> abel).symm
theorem f5 : ∑ z, f (-x - z) * g (-y - z) = SG f g (x - y) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> abel).symm
theorem f6 : ∑ z, f (-x - z) * g (y + z) = TG f g (y - x) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> abel).symm
theorem f7 : ∑ z, f (x + z) * g (z - y) = SG f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> abel).symm
theorem f8 : ∑ z, f (x + z) * g (-y - z) = TG f g (x - y) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> abel).symm
theorem f9 : ∑ z, f (x + z) * g (y + z) = SG f g (y - x) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> abel).symm

theorem TG_swap (e : G) : TG f g e = TG g f e :=
  Fintype.sum_equiv (Equiv.subLeft e) _ _ fun w => by
    simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring

theorem SG_swap (e : G) : SG f g e = SG g f (-e) :=
  Fintype.sum_equiv (Equiv.addRight e) _ _ fun w => by
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

theorem SG_self (e : G) : SG f f e = pafG f e := rfl

theorem pafG_neg (e : G) : pafG f (-e) = pafG f e := by
  rw [← SG_self, SG_swap, SG_self, neg_neg]

theorem pafG_yx (x y : G) : pafG f (y - x) = pafG f (x - y) := by
  rw [← pafG_neg, neg_sub]

theorem pafG_zero (hf : ∀ x, f x = 1 ∨ f x = -1) : pafG f 0 = Fintype.card G := by
  unfold pafG
  have : ∀ x, f x * f x = 1 := fun x => by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  simp only [add_zero, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem sum_a : ∑ z, f (z - x) = ∑ z, f z := Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
theorem sum_b : ∑ z, f (x - z) = ∑ z, f z := Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
theorem sum_c : ∑ z, f (x + z) = ∑ z, f z := Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
theorem sum_d : ∑ z, f (z + x) = ∑ z, f z := Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
theorem sum_e : ∑ z, f (-z - x) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1; abel

end forms

omit [Fintype G] in
/-- The Goethals-Seidel array by blocks, with the signs of `HC.GS.entry`. -/
def entryG (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ
  | 0, 0, x, z => a (z - x)
  | 0, 1, x, z => b (-x - z)
  | 0, 2, x, z => c (-x - z)
  | 0, 3, x, z => d (-x - z)
  | 1, 0, x, z => -b (-x - z)
  | 1, 1, x, z => a (z - x)
  | 1, 2, x, z => d (x + z)
  | 1, 3, x, z => -c (x + z)
  | 2, 0, x, z => -c (-x - z)
  | 2, 1, x, z => -d (x + z)
  | 2, 2, x, z => a (z - x)
  | 2, 3, x, z => b (x + z)
  | 3, 0, x, z => -d (-x - z)
  | 3, 1, x, z => c (x + z)
  | 3, 2, x, z => -b (x + z)
  | 3, 3, x, z => a (z - x)

omit [Fintype G] in
/-- The Goethals-Seidel matrix over `G`; on `ZMod n` it is `HC.GS.gsMatrix` (`gsG_eq_gsMatrix`). -/
def gsG (a b c d : G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
  fun p r => entryG a b c d p.1 r.1 p.2 r.2

omit [Fintype G] in
theorem gsG_pm (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) : PM (gsG a b c d) := by
  rintro ⟨I, x⟩ ⟨J, z⟩
  fin_cases I <;> fin_cases J <;> simp only [gsG, entryG] <;>
    first
    | exact ha _ | exact hb _ | exact hc _ | exact hd _
    | exact GS.pm_neg (hb _) | exact GS.pm_neg (hc _) | exact GS.pm_neg (hd _)

/-- Gram identity of the array with no hypothesis: block diagonal, with the sum of the four autocorrelations at
`x - y` in each diagonal block. -/
theorem gsG_gram (a b c d : G → ℤ) (I J : Fin 4) (x y : G) :
    (gsG a b c d * (gsG a b c d)ᵀ) (I, x) (J, y) =
      if I = J then pafG a (x - y) + pafG b (x - y) + pafG c (x - y) + pafG d (x - y) else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four, gsG]
  have e1 : -(-x - y) = x + y := by abel
  fin_cases I <;> fin_cases J <;>
    simp only [entryG, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, Fin.reduceFinMk, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one] <;>
    (try simp only [SG_self, pafG_yx _ x y]) <;>
    (try simp only [TG_swap b a, TG_swap c a, TG_swap d a, TG_swap c b, TG_swap d b, TG_swap d c,
        SG_swap b a, SG_swap c a, SG_swap d a, SG_swap c b, SG_swap d b, SG_swap d c,
        neg_sub, e1]) <;>
    (try simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]) <;>
    ring

end Group

theorem pafG_eq_paf {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (s : ZMod n) : pafG f s = paf f s := rfl

theorem gsG_eq_gsMatrix {n : ℕ} [NeZero n] (a b c d : ZMod n → ℤ) : gsG a b c d = GS.gsMatrix a b c d := by
  ext ⟨I, x⟩ ⟨J, z⟩
  fin_cases I <;> fin_cases J <;> rfl

/-! ### General matrix lemmas -/

/-- A sign matrix with `A Aᵀ = (order) I` is Hadamard; the empty matrix is included. -/
theorem isHadamard_of {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) (hA : PM A)
    (h : A * Aᵀ = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ)) : A.IsHadamard := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨fun i => isEmptyElim i, by ext i; exact isEmptyElim i, by ext i; exact isEmptyElim i⟩
  · refine IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
    · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; exact hA i j
    · rw [conjTranspose_eq_transpose_of_trivial]; exact h
    · exact IsRegular.of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)

/-- For a square integer matrix, `Aᵀ A = c I` with `c ≠ 0` gives `A Aᵀ = c I`. -/
theorem gram_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hcard : Fintype.card m = Fintype.card n) (A : Matrix m n ℤ) (c : ℤ) (hc : c ≠ 0)
    (h : Aᵀ * A = c • (1 : Matrix n n ℤ)) : A * Aᵀ = c • (1 : Matrix m m ℤ) := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  let B : Matrix m n ℚ := A.map (Int.castRingHom ℚ)
  have h1 : Bᵀ * B = (c : ℚ) • (1 : Matrix n n ℚ) := by
    ext i j
    have h6 : (((Aᵀ * A) i j : ℤ) : ℚ) = (Bᵀ * B) i j := by simp [B, Matrix.mul_apply]
    rw [← h6, h]
    by_cases hij : i = j <;> simp [hij]
  have h2 : ((c : ℚ)⁻¹ • Bᵀ) * B = 1 := by
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hc', one_smul]
  have h3 : B * ((c : ℚ)⁻¹ • Bᵀ) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard.symm)).mp h2
  have h4 : B * Bᵀ = (c : ℚ) • (1 : Matrix m m ℚ) := by
    rw [Matrix.mul_smul] at h3
    rw [← h3, smul_smul, mul_inv_cancel₀ hc', one_smul]
  ext i j
  have h5 := congrFun (congrFun h4 i) j
  have h6 : (((A * Aᵀ) i j : ℤ) : ℚ) = (B * Bᵀ) i j := by
    simp [B, Matrix.mul_apply]
  have h7 : (((c • (1 : Matrix m m ℤ)) i j : ℤ) : ℚ) = ((c : ℚ) • (1 : Matrix m m ℚ)) i j := by
    by_cases hij : i = j <;> simp [hij]
  exact_mod_cast h6.trans (h5.trans h7.symm)

/-! ### Block algebra over the quotient -/

section Quotient
variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] in
/-- `I₄ ⊗ J`: all ones on each of the four diagonal blocks. -/
def blockJ (Q : Type*) : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ := fun p r => if p.1 = r.1 then 1 else 0

omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] in
open scoped Kronecker in
theorem blockJ_eq_kronecker :
    blockJ Q = (1 : Matrix (Fin 4) (Fin 4) ℤ) ⊗ₖ (Matrix.of fun _ _ : Q => (1 : ℤ)) := by
  ext ⟨I, x⟩ ⟨J, y⟩
  simp [blockJ, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [AddCommGroup Q] [DecidableEq Q] in
theorem blockJ_mul_apply {κ : Type*} (D : Matrix (Fin 4 × Q) κ ℤ) (I : Fin 4) (x : Q) (j : κ) :
    (blockJ Q * D) (I, x) j = ∑ z, D (I, z) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockJ, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; simp [Ne.symm hJ]
  · simp

omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] in
theorem blockJ_transpose : (blockJ Q)ᵀ = blockJ Q := by
  ext p r; simp [blockJ, eq_comm]

omit [DecidableEq Q] in
/-- The array commutes with `I₄ ⊗ J`. -/
theorem gsG_blockJ (a b c d : Q → ℤ) : gsG a b c d * blockJ Q = blockJ Q * gsG a b c d := by
  ext ⟨I, x⟩ ⟨J, y⟩
  have h : (gsG a b c d * blockJ Q) (I, x) (J, y) = (blockJ Q * (gsG a b c d)ᵀ) (J, y) (I, x) := by
    rw [← blockJ_transpose, ← Matrix.transpose_mul, blockJ_transpose, Matrix.transpose_apply]
  rw [h, blockJ_mul_apply, blockJ_mul_apply]
  simp only [Matrix.transpose_apply, gsG]
  fin_cases I <;> fin_cases J <;>
    simp only [entryG, Finset.sum_neg_distrib,
      sum_a, sum_b, sum_c, sum_d, sum_e]

omit [AddCommGroup Q] in
/-- Frame identity: `4(q-1)` pairwise orthogonal sign columns, each with zero sum on each of the four segments, satisfy
`D Dᵀ = 4q I - 4 (I₄ ⊗ J)`. -/
theorem frame_gram [Nonempty Q] (hb : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (D : Matrix (Fin 4 × Q) ι ℤ) (hpm : PM D) (hbal : ∀ I j, ∑ c, D (I, c) j = 0)
    (horth : ∀ i j, i ≠ j → ∑ p, D p i * D p j = 0) :
    Dᵀ * D = (4 * Fintype.card Q : ℤ) • (1 : Matrix ι ι ℤ) ∧
    D * Dᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • blockJ Q := by
  have hDD : Dᵀ * D = (4 * Fintype.card Q : ℤ) • (1 : Matrix ι ι ℤ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have : ∀ p, D p i * D p i = 1 := fun p => by
        rcases hpm p i with h | h <;> rw [h] <;> norm_num
      simp [this]
    · rw [horth i j hij]; simp [hij]
  refine ⟨hDD, ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 4 × Q) (Fin 4) ℤ, ∀ p J, U p J = if p.1 = J then 2 else 0 := ⟨_, fun _ _ => rfl⟩
  have hUU : Uᵀ * U = (4 * Fintype.card Q : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext I J
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, hU,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases I <;> fin_cases J <;> simp <;> ring
  have hDU : Dᵀ * U = 0 := by
    ext i J
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, hU, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hIJ : I = J
    · simp only [hIJ, ↓reduceIte]
      have := hbal J i
      linear_combination (exp := 1) 2 * this + (Finset.sum_mul Finset.univ (fun c => D (J, c) i) 2).symm
    · simp [hIJ]
  have hUD : Uᵀ * D = 0 := by
    have := congrArg Matrix.transpose hDU
    simpa [Matrix.transpose_mul] using this
  have hUU' : U * Uᵀ = (4 : ℤ) • blockJ Q := by
    ext ⟨I, x⟩ ⟨J, y⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU, blockJ, Matrix.smul_apply, smul_eq_mul]
    fin_cases I <;> fin_cases J <;> simp
  have hcard : Fintype.card (Fin 4 × Q) = Fintype.card (ι ⊕ Fin 4) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega
  have hq : (4 * Fintype.card Q : ℤ) ≠ 0 := by
    have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
    positivity
  have key := gram_comm hcard (Matrix.fromCols D U) (4 * Fintype.card Q : ℤ) hq (by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hDD, hUU, hDU, hUD,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero])
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, hUU'] at key
  exact eq_sub_of_add_eq key

omit [AddCommGroup Q] in
/-- Block algebra for the frame theorem, over the quotient only. `K` is any matrix that commutes with `I₄ ⊗ J` and
satisfies `K Kᵀ D = w D`. -/
theorem corner_algebra [Nonempty Q] (hb : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (K : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ) (hK : K * blockJ Q = blockJ Q * K)
    (D : Matrix (Fin 4 × Q) ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ) (C : Matrix ι ι ℤ)
    (hDpm : PM D) (hDbal : ∀ I j, ∑ c, D (I, c) j = 0) (hDorth : ∀ i j, i ≠ j → ∑ p, D p i * D p j = 0)
    (hEpm : PM E) (hEbal : ∀ I i, ∑ c, E i (I, c) = 0) (hEorth : ∀ i j, i ≠ j → ∑ p, E i p * E j p = 0)
    (hC : (4 * Fintype.card Q : ℤ) • C = -(E * Kᵀ * D)) (w : ℤ) (hw : K * (Kᵀ * D) = w • D) :
    K * Eᵀ + D * Cᵀ = 0 ∧ Cᵀ * C = w • (1 : Matrix ι ι ℤ) := by
  obtain ⟨hDD, hDD'⟩ := frame_gram hb D hDpm hDbal hDorth
  obtain ⟨-, hEE'⟩ := frame_gram hb Eᵀ (fun p i => hEpm i p) hEbal hEorth
  rw [Matrix.transpose_transpose] at hEE'
  set q : ℤ := 4 * Fintype.card Q with hqdef
  have hq : q ≠ 0 := by
    have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
    positivity
  have hJE : blockJ Q * Eᵀ = 0 := by
    ext ⟨I, x⟩ j; rw [blockJ_mul_apply]; exact hEbal I j
  have hJD : blockJ Q * D = 0 := by
    ext ⟨I, x⟩ j; rw [blockJ_mul_apply]; exact hDbal I j
  have hDJ : Dᵀ * blockJ Q = 0 := by
    have := congrArg Matrix.transpose hJD
    simpa [Matrix.transpose_mul, blockJ_transpose] using this
  have hCt : q • Cᵀ = -(Dᵀ * (K * Eᵀ)) := by
    rw [← Matrix.transpose_smul, hC, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  constructor
  · have h : q • (K * Eᵀ + D * Cᵀ) = 0 := by
      rw [smul_add, ← Matrix.mul_smul D, hCt, Matrix.mul_neg, ← Matrix.mul_assoc D, hDD', Matrix.sub_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_assoc (blockJ Q), ← hK,
        Matrix.mul_assoc K, hJE, Matrix.mul_zero, smul_zero, sub_zero, add_neg_cancel]
    exact (smul_eq_zero.mp h).resolve_left hq
  · have h : (q * q) • (Cᵀ * C) = (q * q) • (w • (1 : Matrix ι ι ℤ)) := by
      calc (q * q) • (Cᵀ * C) = (q • Cᵀ) * (q • C) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = Dᵀ * (K * ((Eᵀ * E) * (Kᵀ * D))) := by
            rw [hCt, hC]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = q • (Dᵀ * (K * (Kᵀ * D))) - (4 : ℤ) • (Dᵀ * ((K * blockJ Q) * (Kᵀ * D))) := by
            rw [hEE']
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.mul_assoc]
        _ = q • (Dᵀ * (K * (Kᵀ * D))) := by
            have : Dᵀ * ((K * blockJ Q) * (Kᵀ * D)) = 0 := by
              rw [hK, Matrix.mul_assoc (blockJ Q), ← Matrix.mul_assoc Dᵀ (blockJ Q), hDJ, Matrix.zero_mul]
            rw [this, smul_zero, sub_zero]
        _ = (q * q) • (w • (1 : Matrix ι ι ℤ)) := by
            rw [hw, Matrix.mul_smul, hDD, smul_smul, smul_smul, smul_smul]; congr 1; ring
    exact smul_right_injective _ (mul_ne_zero hq hq) h

end Quotient

/-! ### Pull-back from the quotient to the group -/

section PullBack
variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
variable {κ : Type*}

omit [DecidableEq G] [Fintype Q] in
/-- Coset sums of `f` (the compression of a block to the quotient). -/
def cosetSum (π : G →+ Q) (f : G → ℤ) : Q → ℤ := fun c => ∑ x, if π x = c then f x else 0

omit [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q] in
/-- Pull-back of the row index: row `(I, x)` is row `(I, π x)`. -/
def pullRows (π : G →+ Q) (D : Matrix (Fin 4 × Q) κ ℤ) : Matrix (Fin 4 × G) κ ℤ := fun p j => D (p.1, π p.2) j

omit [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q] in
/-- Pull-back of the column index. -/
def pullCols (π : G →+ Q) (E : Matrix κ (Fin 4 × Q) ℤ) : Matrix κ (Fin 4 × G) ℤ := fun i p => E i (p.1, π p.2)

omit [DecidableEq G] in
theorem sum_mul_pull (π : G →+ Q) (g : G → ℤ) (u : Q → ℤ) :
    ∑ z, g z * u (π z) = ∑ c, (∑ z, if π z = c then g z else 0) * u c := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

section folds
variable (π : G →+ Q) (f : G → ℤ) (u : Q → ℤ) (x : G)

omit [DecidableEq G] in
theorem p1 : ∑ z, f (z - x) * u (π z) = ∑ c, cosetSum π f (c - π x) * u c := by
  rw [sum_mul_pull]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => ?_
  simp [sub_left_inj]
omit [DecidableEq G] in
theorem p2 : ∑ z, f (-x - z) * u (π z) = ∑ c, cosetSum π f (-π x - c) * u c := by
  rw [sum_mul_pull]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => ?_
  simp [sub_right_inj]
omit [DecidableEq G] in
theorem p3 : ∑ z, f (x + z) * u (π z) = ∑ c, cosetSum π f (π x + c) * u c := by
  rw [sum_mul_pull]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_
  simp
omit [DecidableEq G] in
theorem p4 : ∑ z, f (x - z) * u (π z) = ∑ c, cosetSum π f (π x - c) * u c := by
  rw [sum_mul_pull]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun w => ?_
  simp [sub_right_inj]
omit [DecidableEq G] in
theorem p5 : ∑ z, f (-z - x) * u (π z) = ∑ c, cosetSum π f (-c - π x) * u c := by
  have h : ∀ z, f (-z - x) = f (-x - z) := fun z => by congr 1; abel
  have h' : ∀ c, cosetSum π f (-c - π x) = cosetSum π f (-π x - c) := fun c => by congr 1; abel
  simp only [h, h', p2]
omit [DecidableEq G] in
theorem p6 : ∑ z, f (z + x) * u (π z) = ∑ c, cosetSum π f (c + π x) * u c := by
  simp only [add_comm _ x, add_comm _ (π x), p3]

end folds

/-- The array of the coset sums, over the quotient. -/
def gsQ (π : G →+ Q) (a b c d : G → ℤ) : Matrix (Fin 4 × Q) (Fin 4 × Q) ℤ :=
  gsG (cosetSum π a) (cosetSum π b) (cosetSum π c) (cosetSum π d)

omit [DecidableEq G] in
/-- S2, Lemma 4: the array sends a pull-back to the pull-back of the image under the array of the coset sums. -/
theorem gsG_mul_pullRows (π : G →+ Q) (a b c d : G → ℤ) (D : Matrix (Fin 4 × Q) κ ℤ) :
    gsG a b c d * pullRows π D = pullRows π (gsQ π a b c d * D) := by
  ext ⟨I, x⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, pullRows, gsQ, gsG]
  refine Finset.sum_congr rfl fun J _ => ?_
  have := fun f => p1 π f (fun c => D (J, c) j) x
  have := fun f => p2 π f (fun c => D (J, c) j) x
  have := fun f => p3 π f (fun c => D (J, c) j) x
  fin_cases I <;> fin_cases J <;>
    simp_all only [entryG, neg_mul, Finset.sum_neg_distrib, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one]

omit [DecidableEq G] in
/-- S2, Lemma 4, for the transposed array. -/
theorem gsG_transpose_mul_pullRows (π : G →+ Q) (a b c d : G → ℤ) (D : Matrix (Fin 4 × Q) κ ℤ) :
    (gsG a b c d)ᵀ * pullRows π D = pullRows π ((gsQ π a b c d)ᵀ * D) := by
  ext ⟨I, x⟩ j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, pullRows, gsQ, gsG]
  refine Finset.sum_congr rfl fun J _ => ?_
  have := fun f => p4 π f (fun c => D (J, c) j) x
  have := fun f => p5 π f (fun c => D (J, c) j) x
  have := fun f => p6 π f (fun c => D (J, c) j) x
  fin_cases I <;> fin_cases J <;>
    simp_all only [entryG, neg_mul, Finset.sum_neg_distrib, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one]

omit [DecidableEq G] in
/-- Each coset has `|G| / |Q|` elements, written without a division. -/
theorem sum_pull (π : G →+ Q) (hπ : Function.Surjective π) (u : Q → ℤ) :
    (Fintype.card Q : ℤ) * ∑ z, u (π z) = (Fintype.card G : ℤ) * ∑ c, u c := by
  classical
  have hfib : ∀ c : Q, (Finset.univ.filter fun z => π z = c).card = (Finset.univ.filter fun z => π z = 0).card :=
    fun c => AddMonoidHom.card_fiber_eq_of_mem_range π (hπ c) (hπ 0)
  set k := (Finset.univ.filter fun z => π z = 0).card
  have h1 : ∀ u : Q → ℤ, ∑ z, u (π z) = (k : ℤ) * ∑ c, u c := by
    intro u
    have := sum_mul_pull π (fun _ => 1) u
    simp only [one_mul] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hfib c]; simp
  have h2 := h1 fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  rw [h1 u, h2]; ring

end PullBack

/-! ### The core condition -/

section Core
variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

omit [DecidableEq G] in
/-- Condition (3) of S1 and (4) of S2, for the subgroup `ker π` of index `q = |Q|`: at `s ≠ 0` the four
autocorrelations sum to `-4(q-1)` on the subgroup and to `4` off it. -/
def Core (π : G →+ Q) (a b c d : G → ℤ) : Prop :=
  ∀ s : G, s ≠ 0 → pafG a s + pafG b s + pafG c s + pafG d s =
    if π s = 0 then -(4 * ((Fintype.card Q : ℤ) - 1)) else 4

variable {π : G →+ Q} {a b c d : G → ℤ}

theorem core_value
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (h : Core π a b c d) (x y : G) :
    pafG a (x - y) + pafG b (x - y) + pafG c (x - y) + pafG d (x - y) =
      (4 * Fintype.card G + 4 * ((Fintype.card Q : ℤ) - 1)) * (if x = y then 1 else 0)
        - 4 * Fintype.card Q * (if π x = π y then 1 else 0) + 4 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, pafG_zero a ha, pafG_zero b hb, pafG_zero c hc, pafG_zero d hd, ↓reduceIte]
    ring
  · rw [h _ (sub_ne_zero.mpr hxy)]
    simp only [map_sub, sub_eq_zero]
    by_cases hπ : π x = π y <;> simp only [hxy, hπ, ↓reduceIte] <;> ring

/-- The matrix form in S1, Theorem 6: with `X = (a (y - x))` and so on, and `P` the element by coset incidence matrix,
`X Xᵀ + Y Yᵀ + Z Zᵀ + W Wᵀ = (4v + b) I - 4q P Pᵀ + 4 J` is the same as the core condition. -/
theorem core_iff_matrix
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) :
    (let grp : (G → ℤ) → Matrix G G ℤ := fun f => Matrix.of fun x y => f (y - x)
     let P : Matrix G Q ℤ := Matrix.of fun x e => if π x = e then 1 else 0
     grp a * (grp a)ᵀ + grp b * (grp b)ᵀ + grp c * (grp c)ᵀ + grp d * (grp d)ᵀ =
      (4 * Fintype.card G + 4 * ((Fintype.card Q : ℤ) - 1)) • (1 : Matrix G G ℤ)
        - (4 * Fintype.card Q : ℤ) • (P * Pᵀ) + (4 : ℤ) • (Matrix.of fun _ _ => 1)) ↔ Core π a b c d := by
  have hL : ∀ (f : G → ℤ) (x y : G), ((Matrix.of fun x y : G => f (y - x)) *
      (Matrix.of fun x y : G => f (y - x))ᵀ) x y = pafG f (x - y) := fun f x y => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, f1, SG_self]
  have hP : ∀ x y : G, ((Matrix.of fun (x : G) (e : Q) => if π x = e then (1 : ℤ) else 0) *
      (Matrix.of fun (x : G) (e : Q) => if π x = e then (1 : ℤ) else 0)ᵀ) x y =
      if π x = π y then 1 else 0 := fun x y => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [eq_comm]
  constructor
  · intro h s hs
    have := congrFun (congrFun h s) 0
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hL, hP, smul_eq_mul, Matrix.of_apply,
      Matrix.one_apply, sub_zero, hs, map_zero, ↓reduceIte] at this
    rw [this]
    by_cases hπ : π s = 0 <;> simp only [hπ, ↓reduceIte] <;> ring
  · intro h
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hL, hP, smul_eq_mul, Matrix.of_apply,
      Matrix.one_apply, core_value ha hb hc hd h, mul_one]

end Core

/-! ### Theorem 6 of S1 -/

section Main
variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bordered matrix: corner `K`, top border `E` and left border `F` pulled back from the quotient, core the
Goethals-Seidel array. -/
def borderedMatrix (π : G →+ Q) (a b c d : G → ℤ) (K : Matrix ι ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ)
    (F : Matrix (Fin 4 × Q) ι ℤ) : Matrix (ι ⊕ (Fin 4 × G)) (ι ⊕ (Fin 4 × G)) ℤ :=
  Matrix.fromBlocks K (pullCols π E) (pullRows π F) (gsG a b c d)

/-- **S1, Theorem 6** (Egan, Kotsireas, London, Ó Catháin, arXiv:2610.27175v3, pp. 5-6), for a finite abelian group `G`
and the subgroup `ker π`. The width is `|ι| = 4(q-1)`, `q = |Q|`. -/
theorem bordered_isHadamard (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : Core π a b c d) (hw : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (K : Matrix ι ι ℤ) (hK : K.IsHadamard)
    (E : Matrix ι (Fin 4 × Q) ℤ) (hE : PM E) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F)
    (hEE : E * Eᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix ι ι ℤ))
    (hFF : F * Fᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • blockJ Q)
    (hlin : gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Kᵀ = 0) :
    (borderedMatrix π a b c d K E F).IsHadamard := by
  have hq : (Fintype.card Q : ℤ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hw' : (Fintype.card ι : ℤ) = 4 * ((Fintype.card Q : ℤ) - 1) := by
    have : (Fintype.card ι : ℤ) + 4 = 4 * Fintype.card Q := by exact_mod_cast hw
    linarith
  have hKK : K * Kᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) := by
    have := hK.mul_conjTranspose
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h11 : pullCols π E * (pullCols π E)ᵀ = (4 * Fintype.card G : ℤ) • (1 : Matrix ι ι ℤ) := by
    ext i j
    have h1 : (Fintype.card Q : ℤ) * (pullCols π E * (pullCols π E)ᵀ) i j =
        (Fintype.card G : ℤ) * (E * Eᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, pullCols, Finset.mul_sum (s := (Finset.univ : Finset (Fin 4)))]
      exact Finset.sum_congr rfl fun I _ => sum_pull π hπ fun e => E i (I, e) * E j (I, e)
    rw [hEE] at h1
    apply mul_left_cancel₀ hq
    rw [h1]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have h22 : pullRows π F * (pullRows π F)ᵀ + gsG a b c d * (gsG a b c d)ᵀ =
      (4 * Fintype.card G + Fintype.card ι : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    ext ⟨I, x⟩ ⟨J, y⟩
    have h1 : (pullRows π F * (pullRows π F)ᵀ) (I, x) (J, y) = (F * Fᵀ) (I, π x) (J, π y) := rfl
    rw [Matrix.add_apply, h1, hFF, gsG_gram, core_value ha hb hc hd hcore, hw']
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, blockJ, Prod.mk.injEq]
    by_cases hIJ : I = J
    · simp only [hIJ, true_and, ↓reduceIte]; ring
    · simp only [hIJ, false_and, ↓reduceIte]; ring
  have h12 : K * (pullRows π F)ᵀ + pullCols π E * (gsG a b c d)ᵀ = 0 := by
    have := congrArg Matrix.transpose hlin
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_zero] at this
    rw [add_comm]; exact this
  refine isHadamard_of _ ?_ ?_
  · rintro (i | ⟨I, x⟩) (j | ⟨J, y⟩)
    · exact Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem i j)
    · exact hE _ _
    · exact hF _ _
    · exact gsG_pm a b c d ha hb hc hd _ _
  · have hcard : (Fintype.card (ι ⊕ (Fin 4 × G)) : ℤ) = 4 * Fintype.card G + Fintype.card ι := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hcard, borderedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hKK, h11, h12, h22,
      add_comm (pullRows π F * Kᵀ), hlin, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero,
      ← add_smul, add_comm (Fintype.card ι : ℤ)]

omit [AddCommGroup G] [AddCommGroup Q] [DecidableEq Q] in
theorem hasOrder_of_isHadamard (hw : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (H : Matrix (ι ⊕ (Fin 4 × G)) (ι ⊕ (Fin 4 × G)) ℤ) (hH : H.IsHadamard) :
    HasOrder (4 * Fintype.card G + 4 * (Fintype.card Q - 1)) := by
  have hcard : Fintype.card (ι ⊕ (Fin 4 × G)) = 4 * Fintype.card G + 4 * (Fintype.card Q - 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  exact ⟨_, hH.reindex (Fintype.equivFinOfCardEq hcard) (Fintype.equivFinOfCardEq hcard)⟩

/-- S1, Theorem 6, as an order: `4|G| + 4(q-1)`. -/
theorem bordered_hasOrder (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : Core π a b c d) (hw : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (K : Matrix ι ι ℤ) (hK : K.IsHadamard)
    (E : Matrix ι (Fin 4 × Q) ℤ) (hE : PM E) (F : Matrix (Fin 4 × Q) ι ℤ) (hF : PM F)
    (hEE : E * Eᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix ι ι ℤ))
    (hFF : F * Fᵀ = (4 * Fintype.card Q : ℤ) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • blockJ Q)
    (hlin : gsG a b c d * (pullCols π E)ᵀ + pullRows π F * Kᵀ = 0) :
    HasOrder (4 * Fintype.card G + 4 * (Fintype.card Q - 1)) :=
  hasOrder_of_isHadamard hw _
    (bordered_isHadamard π hπ a b c d ha hb hc hd hcore hw K hK E hE F hF hEE hFF hlin)

/-! ### Theorem 5 of S2 -/

/-- A frame in the sense of S2, p. 7. The columns of `D` and the rows of `E` are pairwise orthogonal words (sign
vectors with zero sum on each of the four segments), and `C = -(1/4q) E Kβᵀ D` has entries `1` and `-1`, where `Kβ` is
the array of the coset sums. The formula is written `4q C = -(E Kβᵀ D)`, over the integers; it determines `C`. -/
structure IsFrame (π : G →+ Q) (a b c d : G → ℤ) (D : Matrix (Fin 4 × Q) ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ)
    (C : Matrix ι ι ℤ) : Prop where
  D_pm : PM D
  D_balanced : ∀ I j, ∑ e, D (I, e) j = 0
  D_orth : ∀ i j, i ≠ j → ∑ p, D p i * D p j = 0
  E_pm : PM E
  E_balanced : ∀ I i, ∑ e, E i (I, e) = 0
  E_orth : ∀ i j, i ≠ j → ∑ p, E i p * E j p = 0
  C_pm : PM C
  C_formula : (4 * Fintype.card Q : ℤ) • C = -(E * (gsQ π a b c d)ᵀ * D)

omit [DecidableEq G] [Fintype ι] [DecidableEq ι] in
/-- The formula of S2 as printed, with a division, over the rationals. -/
theorem corner_formula_iff (π : G →+ Q) (a b c d : G → ℤ) (D : Matrix (Fin 4 × Q) ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ)
    (C : Matrix ι ι ℤ) :
    (4 * Fintype.card Q : ℤ) • C = -(E * (gsQ π a b c d)ᵀ * D) ↔
      ∀ i j, (C i j : ℚ) = -(1 / (4 * Fintype.card Q)) * ((E * (gsQ π a b c d)ᵀ * D) i j : ℤ) := by
  have hq : (Fintype.card Q : ℚ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have key : ∀ x y : ℤ, (4 * Fintype.card Q : ℤ) * x = -y ↔ (x : ℚ) = -(1 / (4 * Fintype.card Q)) * (y : ℤ) := by
    intro x y
    rw [← @Int.cast_inj ℚ]
    push_cast
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp
  constructor
  · intro h i j
    exact (key _ _).mp (congrFun (congrFun h i) j)
  · intro h
    ext i j
    exact (key _ _).mpr (h i j)

omit [Fintype ι] [DecidableEq ι] in
/-- `Kβ Kβᵀ D = b D` for a matrix `D` with balanced columns (S2, proof of Theorem 5, steps 1 and 3). -/
theorem gsQ_gram_mul (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : Core π a b c d) (D : Matrix (Fin 4 × Q) ι ℤ) (hbal : ∀ I j, ∑ e, D (I, e) j = 0) :
    gsQ π a b c d * ((gsQ π a b c d)ᵀ * D) = (4 * ((Fintype.card Q : ℤ) - 1)) • D := by
  have hq : (Fintype.card Q : ℤ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hpull : pullRows π (gsQ π a b c d * ((gsQ π a b c d)ᵀ * D)) =
      (gsG a b c d * (gsG a b c d)ᵀ) * pullRows π D := by
    rw [Matrix.mul_assoc, gsG_transpose_mul_pullRows, gsG_mul_pullRows]
  ext ⟨I, e⟩ j
  obtain ⟨x, rfl⟩ := hπ e
  have h1 : (gsQ π a b c d * ((gsQ π a b c d)ᵀ * D)) (I, π x) j =
      ((gsG a b c d * (gsG a b c d)ᵀ) * pullRows π D) (I, x) j := by rw [← hpull]; rfl
  rw [h1, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gsG_gram, core_value ha hb hc hd hcore, pullRows, ite_mul, zero_mul]
  rw [Finset.sum_eq_single I (fun J _ hJ => by simp [Ne.symm hJ]) (by simp)]
  simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]
  have s1 : ∑ z, (if x = z then (1 : ℤ) else 0) * D (I, π z) j = D (I, π x) j := by simp
  have s2 : (Fintype.card Q : ℤ) * ∑ z, (if π x = π z then (1 : ℤ) else 0) * D (I, π z) j =
      Fintype.card G * D (I, π x) j := by
    rw [sum_pull π hπ fun e => (if π x = e then (1 : ℤ) else 0) * D (I, e) j]; simp
  have s3 : ∑ z, D (I, π z) j = 0 := by
    apply mul_left_cancel₀ hq
    rw [sum_pull π hπ fun e => D (I, e) j, hbal, mul_zero, mul_zero]
  have s4 : ∀ z, ((4 * (Fintype.card G : ℤ) + 4 * ((Fintype.card Q : ℤ) - 1)) * (if x = z then 1 else 0)
        - 4 * Fintype.card Q * (if π x = π z then 1 else 0) + 4) * D (I, π z) j =
      (4 * (Fintype.card G : ℤ) + 4 * ((Fintype.card Q : ℤ) - 1)) * ((if x = z then (1 : ℤ) else 0) * D (I, π z) j)
        - 4 * (Fintype.card Q * ((if π x = π z then (1 : ℤ) else 0) * D (I, π z) j)) + 4 * D (I, π z) j :=
    fun z => by ring
  simp only [s4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3]
  ring

variable (π : G →+ Q) (hπ : Function.Surjective π) (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcore : Core π a b c d) (hw : Fintype.card ι + 4 = 4 * Fintype.card Q)
    (D : Matrix (Fin 4 × Q) ι ℤ) (E : Matrix ι (Fin 4 × Q) ℤ) (C : Matrix ι ι ℤ)
    (hfr : IsFrame π a b c d D E C)

include hπ ha hb hc hd hcore hw hfr

/-- **S2, Theorem 5**, second conclusion: the corner is a Hadamard matrix (of order `|ι| = 4(q-1)`). -/
theorem frame_corner_isHadamard : C.IsHadamard := by
  have : Nonempty Q := ⟨0⟩
  have hw' : (Fintype.card ι : ℤ) = 4 * ((Fintype.card Q : ℤ) - 1) := by
    have : (Fintype.card ι : ℤ) + 4 = 4 * Fintype.card Q := by exact_mod_cast hw
    linarith
  obtain ⟨-, h⟩ := corner_algebra hw (gsQ π a b c d) (gsG_blockJ _ _ _ _) D E C hfr.D_pm hfr.D_balanced hfr.D_orth
    hfr.E_pm hfr.E_balanced hfr.E_orth hfr.C_formula _ (gsQ_gram_mul π hπ a b c d ha hb hc hd hcore D hfr.D_balanced)
  have hT : Cᵀ.IsHadamard := isHadamard_of _ (fun i j => hfr.C_pm j i) (by
    rw [Matrix.transpose_transpose, h, hw'])
  simpa using hT.transpose

/-- **S2, Theorem 5** (Hasani, Nellore, Ward, byline Claude, hexagon:2611.00637v1, p. 7), main conclusion: the bordered
matrix is Hadamard. -/
theorem frame_isHadamard : (borderedMatrix π a b c d C E D).IsHadamard := by
  have : Nonempty Q := ⟨0⟩
  obtain ⟨h, -⟩ := corner_algebra hw (gsQ π a b c d) (gsG_blockJ _ _ _ _) D E C hfr.D_pm hfr.D_balanced hfr.D_orth
    hfr.E_pm hfr.E_balanced hfr.E_orth hfr.C_formula _ (gsQ_gram_mul π hπ a b c d ha hb hc hd hcore D hfr.D_balanced)
  have hEE := (frame_gram hw Eᵀ (fun p i => hfr.E_pm i p) hfr.E_balanced hfr.E_orth).1
  rw [Matrix.transpose_transpose] at hEE
  refine bordered_isHadamard π hπ a b c d ha hb hc hd hcore hw C
    (frame_corner_isHadamard π hπ a b c d ha hb hc hd hcore hw D E C hfr) E hfr.E_pm D hfr.D_pm hEE
    (frame_gram hw D hfr.D_pm hfr.D_balanced hfr.D_orth).2 ?_
  have h1 : (pullCols π E)ᵀ = pullRows π Eᵀ := rfl
  have h2 : pullRows π D * Cᵀ = pullRows π (D * Cᵀ) := rfl
  rw [h1, h2, gsG_mul_pullRows]
  ext p j
  exact congrFun (congrFun h (p.1, π p.2)) j

/-- **S2, Theorem 5**, as orders: `4|G| + 4(q-1)` for the bordered matrix, and `4(q-1)` for the corner. -/
theorem frame_hasOrder :
    HasOrder (4 * Fintype.card G + 4 * (Fintype.card Q - 1)) ∧ HasOrder (4 * (Fintype.card Q - 1)) := by
  refine ⟨hasOrder_of_isHadamard hw _ (frame_isHadamard π hπ a b c d ha hb hc hd hcore hw D E C hfr), ?_⟩
  have hcard : Fintype.card ι = 4 * (Fintype.card Q - 1) := by omega
  exact ⟨_, (frame_corner_isHadamard π hπ a b c d ha hb hc hd hcore hw D E C hfr).reindex
    (Fintype.equivFinOfCardEq hcard) (Fintype.equivFinOfCardEq hcard)⟩

end Main

/-! ### The cyclic case -/

section Cyclic
variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
/-- The quotient map `ZMod n → ZMod m` for `m ∣ n`; its kernel is the subgroup of the multiples of `m`. -/
def red (hm : m ∣ n) : ZMod n →+ ZMod m := (ZMod.castHom hm (ZMod m)).toAddMonoidHom

omit [NeZero n] [NeZero m] in
theorem red_surjective (hm : m ∣ n) : Function.Surjective (red hm) := ZMod.castHom_surjective hm

theorem core_cyclic (hm : m ∣ n) (a b c d : ZMod n → ℤ)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s =
      if ZMod.castHom hm (ZMod m) s = 0 then -(4 * ((m : ℤ) - 1)) else 4) : Core (red hm) a b c d := by
  intro s hs
  rw [ZMod.card]
  exact h s hs

/-- S1, Theorem 6, for `G = ZMod n` and the subgroup of the multiples of `m`, `m ∣ n`, with the library's `paf` and
`GS.gsMatrix`. Order `4n + 4(m-1)`. -/
theorem bordered_cyclic (hm : m ∣ n) (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s =
      if ZMod.castHom hm (ZMod m) s = 0 then -(4 * ((m : ℤ) - 1)) else 4)
    (K : Matrix (Fin (4 * (m - 1))) (Fin (4 * (m - 1))) ℤ) (hK : K.IsHadamard)
    (E : Matrix (Fin (4 * (m - 1))) (Fin 4 × ZMod m) ℤ) (hE : PM E)
    (F : Matrix (Fin 4 × ZMod m) (Fin (4 * (m - 1))) ℤ) (hF : PM F)
    (hEE : E * Eᵀ = (4 * m : ℤ) • (1 : Matrix _ _ ℤ))
    (hFF : F * Fᵀ = (4 * m : ℤ) • (1 : Matrix _ _ ℤ) - (4 : ℤ) • blockJ (ZMod m))
    (hlin : GS.gsMatrix a b c d * (pullCols (red hm) E)ᵀ + pullRows (red hm) F * Kᵀ = 0) :
    HasOrder (4 * n + 4 * (m - 1)) := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have := bordered_hasOrder (red hm) (red_surjective hm) a b c d ha hb hc hd (core_cyclic hm a b c d hpaf)
    (by rw [Fintype.card_fin, ZMod.card]; omega) K hK E hE F hF (by rw [ZMod.card]; exact hEE)
    (by rw [ZMod.card]; exact hFF) (by rw [gsG_eq_gsMatrix]; exact hlin)
  simpa only [ZMod.card] using this

/-- S2, Theorem 5, for `G = ZMod n` and the subgroup of the multiples of `m`, `m ∣ n`. Orders `4n + 4(m-1)` and
`4(m-1)`. -/
theorem frame_cyclic (hm : m ∣ n) (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s =
      if ZMod.castHom hm (ZMod m) s = 0 then -(4 * ((m : ℤ) - 1)) else 4)
    (D : Matrix (Fin 4 × ZMod m) (Fin (4 * (m - 1))) ℤ) (E : Matrix (Fin (4 * (m - 1))) (Fin 4 × ZMod m) ℤ)
    (C : Matrix (Fin (4 * (m - 1))) (Fin (4 * (m - 1))) ℤ) (hfr : IsFrame (red hm) a b c d D E C) :
    HasOrder (4 * n + 4 * (m - 1)) ∧ HasOrder (4 * (m - 1)) := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have := frame_hasOrder (red hm) (red_surjective hm) a b c d ha hb hc hd (core_cyclic hm a b c d hpaf)
    (by rw [Fintype.card_fin, ZMod.card]; omega) D E C hfr
  simpa only [ZMod.card] using this

/-- The smallest case `m = 1`: the border is empty and the plain Goethals-Seidel theorem comes back. -/
theorem goethalsSeidel_of_frame : GoethalsSeidelStatement := by
  intro n _ a b c d ha hb hc hd h
  have h0 : ∀ i : Fin (4 * (1 - 1)), False := fun i => absurd i.2 (by norm_num)
  have := (frame_cyclic (n := n) (m := 1) (one_dvd n) a b c d ha hb hc hd
    (fun s hs => by rw [h s hs, ite_eq_left (Subsingleton.elim _ _)]; norm_num)
    (fun _ i => (h0 i).elim) (fun i _ => (h0 i).elim) (fun i _ => (h0 i).elim)
    ⟨fun _ i => (h0 i).elim, fun _ i => (h0 i).elim, fun i => (h0 i).elim, fun i => (h0 i).elim,
      fun _ i => (h0 i).elim, fun i => (h0 i).elim, fun i => (h0 i).elim, by ext i; exact (h0 i).elim⟩).1
  simpa using this

end Cyclic

/-! ### Instances: the hypotheses can be met -/

theorem pm_of_decide {k l : Type*} {A : Matrix k l ℤ} (h : ∀ i j, decide (A i j = 1 ∨ A i j = -1) = true) : PM A :=
  fun i j => of_decide_eq_true (h i j)

def a20 : ZMod 4 → ℤ := ![1, 1, 1, 1]
def b20 : ZMod 4 → ℤ := ![1, 1, -1, 1]
def c20 : ZMod 4 → ℤ := ![-1, 1, 1, -1]
def d20 : ZMod 4 → ℤ := ![1, 1, -1, -1]
/-- Rows of the top border, cut in four segments. -/
def E20 : Matrix (Fin 4) (Fin 4 × ZMod 2) ℤ := fun i p => (
   ![![![-1, 1], ![-1, 1], ![-1, 1], ![-1, 1]],
    ![![-1, 1], ![1, -1], ![1, -1], ![-1, 1]],
    ![![-1, 1], ![-1, 1], ![1, -1], ![1, -1]],
    ![![1, -1], ![-1, 1], ![1, -1], ![-1, 1]]]
    : Fin 4 → Fin 4 → ZMod 2 → ℤ) i p.1 p.2
/-- Columns of the left border, one per line, cut in four segments. -/
def D20 : Matrix (Fin 4 × ZMod 2) (Fin 4) ℤ := fun p j => (
   ![![![-1, 1], ![-1, 1], ![-1, 1], ![1, -1]],
    ![![-1, 1], ![-1, 1], ![1, -1], ![-1, 1]],
    ![![1, -1], ![-1, 1], ![-1, 1], ![-1, 1]],
    ![![-1, 1], ![1, -1], ![-1, 1], ![-1, 1]]]
    : Fin 4 → Fin 4 → ZMod 2 → ℤ) j p.1 p.2
def C20 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, -1, -1, 1],
    ![-1, -1, 1, 1],
    ![-1, 1, -1, 1],
    ![1, 1, 1, 1]]

theorem paf20 : ∀ s : ZMod 4, s ≠ 0 → paf a20 s + paf b20 s + paf c20 s + paf d20 s =
    if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) s = 0 then -(4 * (((2 : ℕ) : ℤ) - 1)) else 4 := by decide

theorem frame20 : IsFrame (red (by decide : 2 ∣ 4)) a20 b20 c20 d20 D20 E20 C20 where
  D_pm := pm_of_decide (by decide)
  D_balanced := by decide
  D_orth := by decide
  E_pm := pm_of_decide (by decide)
  E_balanced := by decide
  E_orth := by decide
  C_pm := pm_of_decide (by decide)
  C_formula := by rw [ZMod.card]; decide

/-- Order 20 = 4*4 + 4 through S2, Theorem 5 (`G = ZMod 4`, `Q = ZMod 2`). -/
theorem hasOrder_twenty_via_frame : HasOrder 20 :=
  (frame_cyclic (n := 4) (m := 2) (by decide) a20 b20 c20 d20 (by decide) (by decide) (by decide) (by decide)
    paf20 D20 E20 C20 frame20).1

theorem C20_isHadamard : C20.IsHadamard := isHadamard_of C20 (pm_of_decide (by decide)) (by decide)

/-- Order 20 through S1, Theorem 6, every hypothesis checked directly. -/
theorem hasOrder_twenty_via_bordered : HasOrder 20 :=
  bordered_cyclic (n := 4) (m := 2) (by decide) a20 b20 c20 d20 (by decide) (by decide) (by decide) (by decide)
    paf20 C20 C20_isHadamard E20 (pm_of_decide (by decide)) D20 (pm_of_decide (by decide)) (by decide) (by decide) (by decide)

def a44 : ZMod 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, -1]
def b44 : ZMod 8 → ℤ := ![1, 1, 1, 1, 1, -1, -1, -1]
def c44 : ZMod 8 → ℤ := ![1, 1, 1, 1, -1, 1, -1, -1]
def d44 : ZMod 8 → ℤ := ![-1, 1, -1, -1, 1, -1, 1, 1]
/-- Rows of the top border, cut in four segments. -/
def E44 : Matrix (Fin 12) (Fin 4 × ZMod 4) ℤ := fun i p => (
   ![![![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, -1, 1, 1]],
    ![![-1, 1, -1, 1], ![-1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, -1, 1]],
    ![![-1, -1, 1, 1], ![1, -1, -1, 1], ![1, -1, -1, 1], ![1, -1, 1, -1]],
    ![![-1, 1, -1, 1], ![-1, -1, 1, 1], ![1, -1, 1, -1], ![-1, 1, 1, -1]],
    ![![1, -1, -1, 1], ![-1, -1, 1, 1], ![-1, -1, 1, 1], ![1, -1, -1, 1]],
    ![![1, -1, 1, -1], ![-1, 1, -1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1]],
    ![![1, -1, 1, -1], ![-1, -1, 1, 1], ![1, 1, -1, -1], ![-1, -1, 1, 1]],
    ![![1, -1, -1, 1], ![-1, 1, -1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]],
    ![![-1, -1, 1, 1], ![-1, 1, 1, -1], ![1, -1, -1, 1], ![-1, 1, -1, 1]],
    ![![1, 1, -1, -1], ![-1, 1, 1, -1], ![1, -1, -1, 1], ![1, -1, 1, -1]],
    ![![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, -1, 1, 1]],
    ![![-1, -1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, 1, -1], ![1, -1, 1, -1]]]
    : Fin 12 → Fin 4 → ZMod 4 → ℤ) i p.1 p.2
/-- Columns of the left border, one per line, cut in four segments. -/
def D44 : Matrix (Fin 4 × ZMod 4) (Fin 12) ℤ := fun p j => (
   ![![![-1, 1, 1, -1], ![-1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]],
    ![![1, 1, -1, -1], ![1, -1, -1, 1], ![-1, 1, -1, 1], ![-1, -1, 1, 1]],
    ![![1, -1, -1, 1], ![1, 1, -1, -1], ![1, 1, -1, -1], ![-1, 1, 1, -1]],
    ![![-1, -1, 1, 1], ![1, -1, -1, 1], ![1, -1, 1, -1], ![-1, -1, 1, 1]],
    ![![-1, 1, -1, 1], ![1, -1, 1, -1], ![-1, 1, 1, -1], ![1, -1, 1, -1]],
    ![![-1, 1, -1, 1], ![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, 1, 1, -1]],
    ![![-1, 1, 1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![-1, 1, 1, -1]],
    ![![1, 1, -1, -1], ![1, -1, -1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1]],
    ![![1, -1, 1, -1], ![1, 1, -1, -1], ![-1, -1, 1, 1], ![1, -1, 1, -1]],
    ![![-1, -1, 1, 1], ![1, -1, -1, 1], ![-1, 1, -1, 1], ![1, 1, -1, -1]],
    ![![1, -1, 1, -1], ![-1, -1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, 1, -1]],
    ![![-1, 1, 1, -1], ![1, 1, -1, -1], ![-1, 1, 1, -1], ![-1, 1, -1, 1]]]
    : Fin 12 → Fin 4 → ZMod 4 → ℤ) j p.1 p.2
def C44 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![![1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    ![-1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    ![1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1],
    ![1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1],
    ![-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1],
    ![-1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1],
    ![-1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1],
    ![-1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1],
    ![1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1],
    ![1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1],
    ![-1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1],
    ![-1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1]]

theorem paf44 : ∀ s : ZMod 8, s ≠ 0 → paf a44 s + paf b44 s + paf c44 s + paf d44 s =
    if ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) s = 0 then -(4 * (((4 : ℕ) : ℤ) - 1)) else 4 := by decide

theorem frame44 : IsFrame (red (by decide : 4 ∣ 8)) a44 b44 c44 d44 D44 E44 C44 where
  D_pm := pm_of_decide (by decide)
  D_balanced := by decide
  D_orth := by decide
  E_pm := pm_of_decide (by decide)
  E_balanced := by decide
  E_orth := by decide
  C_pm := pm_of_decide (by decide)
  C_formula := by rw [ZMod.card]; decide

/-- Order 44 = 4*8 + 12 through S2, Theorem 5 (`G = ZMod 8`, `Q = ZMod 4`, width 12). -/
theorem hasOrder_fortyfour_via_frame : HasOrder 44 :=
  (frame_cyclic (n := 8) (m := 4) (by decide) a44 b44 c44 d44 (by decide) (by decide) (by decide) (by decide)
    paf44 D44 E44 C44 frame44).1

end Bordered
end HC
