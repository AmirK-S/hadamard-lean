/-
Lifting the bits of the matrix indices, one at a time (section 3 of Part IV; the paper lifts all of them at once,
we do an induction, with the same matrices up to the order of the tensor factors).
Formalises Puniru, "Real Hadamard orders with a prescribed odd part", v1.0, Part IV, p. 21; credit for
the construction: Puniru, and H. Verma, arXiv:2612.27940, for the nilpotent matrix idea.
-/
import HC.Attack.SkewLinear.Cell
import HC.Sub.Witness

open Matrix
open scoped Kronecker

namespace HC.SkewLinear

open Asym (A Sig dag arc)
open Skew (cst cst_mul cst_add cst_neg cst_zero cst_one cst_kron cst_smul_one cst_apply dag_cst dag_kron dag_add
  neg_kron kron_neg pm_mul)

theorem cst_transpose_mul {v : ℕ} {κ : Type*} [Fintype κ] (X Y : Matrix κ κ ℤ) :
    cst v X * dag (cst v Y) = cst v (X * Yᵀ) := by rw [dag_cst, cst_mul]

theorem dag_sum {v : ℕ} {κ : Type*} {s : Type*} [Fintype s] (f : s → Matrix κ κ (A v)) :
    dag (∑ i, f i) = ∑ i, dag (f i) := by
  ext1 p q
  simp [Skew.dag_apply, Matrix.sum_apply]

theorem kron_sum {R m ι s : Type*} [CommRing R] [Fintype s] (X : Matrix m m R) (f : s → Matrix ι ι R) :
    X ⊗ₖ (∑ i, f i) = ∑ i, X ⊗ₖ f i := by
  ext1 p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The product of two lifted blocks, from the relations of the cell. -/
theorem lift_mul {R m ι : Type*} [CommRing R] [Fintype m] [Fintype ι] {a b : Fin 2 → Fin 2 → Matrix m m R}
    {G : Fin 2 → Fin 2 → Matrix m m R} (x y : Fin 2 → Fin 2 → Matrix ι ι R)
    (h : ∀ i j u v, a i j * b u v = if j = v then G i u else 0) :
    (∑ i, ∑ j, a i j ⊗ₖ x i j) * (∑ u, ∑ v, b u v ⊗ₖ y u v) =
      ∑ i, ∑ u, G i u ⊗ₖ ∑ j, x i j * y u j := by
  simp only [Fin.sum_univ_two, add_mul, mul_add, ← Matrix.mul_kronecker_mul, h, Matrix.kronecker_add]
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, Matrix.zero_kronecker]
  abel

/-- **Section 3, no bit lifted yet.** A witness is a state with `d = 0`. -/
theorem state_zero {w a v : ℕ} [NeZero v] (h : Sub.KLen w a) (hv : a ≤ v) : State v a 0 w := by
  obtain ⟨ι, _, _, X, hc, hS, hG⟩ := h v hv
  refine ⟨ι, inferInstance, inferInstance, Fin 1, inferInstance, inferInstance, 0, 1,
    fun b c => Matrix.of fun _ _ => X b c, hc, by simp, ?_, fun b c _ _ => hS b c, ?_, ?_⟩
  · refine ⟨by simp, by simp, ?_, by simp, by simp, ?_, by simp, by simp⟩
    · intro p q h; exact absurd (Subsingleton.elim p q) h
    · intro p q; left; rw [Subsingleton.elim p q, Matrix.one_apply_eq]
  · intro b b'
    have h1 := congrFun (congrFun hG b) b'
    rw [Matrix.mul_apply, Matrix.smul_apply, hc] at h1
    ext1 p q
    rw [Matrix.sum_apply]
    trans ∑ c, X b c * dag X c b'
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      rfl
    rw [h1, Subsingleton.elim p q]
    by_cases hb : b = b'
    · subst hb
      rw [Matrix.one_apply_eq, ite_eq_left rfl, Matrix.smul_apply, Matrix.one_apply_eq, pow_zero, one_mul]
    · rw [Matrix.one_apply_ne hb, ite_eq_right hb, smul_zero, Matrix.zero_apply]
  · intro b c
    rw [cst_zero, cst_one]
    simp

/-- The lifted entry is one entry of one block, up to sign. -/
theorem lift_sig {κ μ : Type} [Fintype κ] [DecidableEq κ] (C : Cell κ) {v : ℕ} {S : Finset (ZMod v)}
    {x : Fin 2 → Fin 2 → Matrix μ μ (A v)} (hx : ∀ i j p q, Sig S (x i j p q)) (p q : κ × μ) :
    Sig S ((∑ i, ∑ j, cst v (C.M i j) ⊗ₖ x i j) p q) := by
  obtain ⟨k, p⟩ := p
  obtain ⟨l, q⟩ := q
  obtain ⟨i, j, hpm, h0⟩ := C.cover k l
  have e : (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ x i j) (k, p) (l, q) = (C.M i j k l : A v) * x i j p q := by
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, cst_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · intro j' _ hj
      rw [h0 i j' (Or.inr hj), Int.cast_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [h0 i' j' (Or.inl hi), Int.cast_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [e]
  exact Skew.sig_pm_mul (hx i j p q) hpm

/-- **Section 3, one bit.** -/
theorem State.step {κ : Type} [Fintype κ] [DecidableEq κ] (C : Cell κ) {v l d r : ℕ} [NeZero v]
    (h : State v l d (r + 1)) : State v l (d + 1) r := by
  obtain ⟨β, _, _, μ, _, _, Q, R, X, hβ, hμ, hF, hS, hG, hQR⟩ := h
  have hcard : Fintype.card (Fin 2 × Fin (2 ^ r)) = Fintype.card β := by
    rw [hβ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_succ']
  let e : Fin 2 × Fin (2 ^ r) ≃ β := Fintype.equivOfCardEq hcard
  have hgram : ∀ i j u w, cst v (C.M i j) * cst v (C.M u w)ᵀ = if j = w then cst v (C.G i u) else 0 := by
    intro i j u w
    rw [← cst_mul, C.gram]
    split
    · rfl
    · exact cst_zero
  refine ⟨Fin (2 ^ r), inferInstance, inferInstance, κ × μ, inferInstance, inferInstance,
    C.Q ⊗ₖ (1 : Matrix μ μ ℤ) + C.R ⊗ₖ Q, C.R ⊗ₖ R,
    fun b c => ∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (e (i, b)) (e (j, c)), Fintype.card_fin _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, C.card, hμ, pow_succ']
  · rw [pow_succ']
    exact C.frame.kron C.frame rfl hF
  · intro b c p q
    exact lift_sig C (fun i j => hS _ _) p q
  · intro b b'
    have h1 : ∀ c, (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (e (i, b)) (e (j, c))) *
        dag (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (e (i, b')) (e (j, c))) =
        ∑ i, ∑ u, cst v (C.G i u) ⊗ₖ ∑ j, X (e (i, b)) (e (j, c)) * dag (X (e (u, b')) (e (j, c))) := by
      intro c
      simp only [dag_sum, dag_kron, dag_cst]
      exact lift_mul _ (fun u j => dag (X (e (u, b')) (e (j, c)))) hgram
    have h2 : ∀ i u, ∑ c, ∑ j, X (e (i, b)) (e (j, c)) * dag (X (e (u, b')) (e (j, c))) =
        if e (i, b) = e (u, b') then ((2048 ^ d * 2 ^ (r + 1) * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0 := by
      intro i u
      rw [← hG, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have h3 : cst v (C.G 0 0) + cst v (C.G 1 1) = (1024 : A v) • (1 : Matrix κ κ (A v)) := by
      rw [← cst_add, C.tot, cst_smul_one]; norm_num
    have h4 : ∑ c, ((∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (e (i, b)) (e (j, c))) *
        dag (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (e (i, b')) (e (j, c)))) =
        ∑ i, ∑ u, cst v (C.G i u) ⊗ₖ
          (if e (i, b) = e (u, b') then ((2048 ^ d * 2 ^ (r + 1) * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0) := by
      rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← kron_sum, h2]
    rw [h4]
    simp only [e.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hb : b = b'
    · simp only [hb, and_true, ite_true, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ite_false,
        Matrix.kronecker_zero, add_zero, zero_add]
      rw [← Matrix.add_kronecker, h3, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        smul_smul]
      congr 1
      push_cast
      ring
    · simp [hb]
  · intro b c
    have hQ : ∀ i j, cst v C.Q * cst v (C.M i j) = -(cst v (C.M i j) * cst v C.Q) := fun i j => by
      rw [← cst_mul, C.QM, cst_neg, cst_mul]
    have hR : ∀ i j, cst v C.R * cst v (C.M i j) = cst v (C.M i j) * cst v C.R := fun i j => by
      rw [← cst_mul, C.RM, cst_mul]
    constructor
    · rw [cst_add, cst_kron, cst_kron, cst_one]
      simp only [Fin.sum_univ_two, add_mul, mul_add, ← Matrix.mul_kronecker_mul, hQ, hR, (hQR _ _).1,
        Matrix.one_mul, Matrix.mul_one, neg_kron, kron_neg]
      abel
    · rw [cst_kron]
      simp only [Fin.sum_univ_two, add_mul, mul_add, ← Matrix.mul_kronecker_mul, hR, (hQR _ _).2]

/-- **Section 3, all bits.** -/
theorem State.lift {v l : ℕ} [NeZero v] : ∀ (r d : ℕ), State v l d r → State v l (d + r) 0
  | 0, _, h => h
  | r + 1, d, h => by
    have h1 := State.lift r (d + 1) (h.step cell)
    rwa [show d + 1 + r = d + (r + 1) by ring] at h1

/-- **Section 3, conclusion.** The square matrix `T` of order `2048 ^ w`, with `T T† = 2048 ^ w a` and (7). -/
theorem exists_lift {w a v : ℕ} [NeZero v] (h : Sub.KLen w a) (hv : a ≤ v) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q R : Matrix μ μ ℤ) (T : Matrix μ μ (A v)),
      Fintype.card μ = 2048 ^ w ∧ Frame (2048 ^ w) Q R ∧ (∀ p q, Sig (arc a) (T p q)) ∧
      T * dag T = ((2048 ^ w * a : ℕ) : A v) • (1 : Matrix μ μ (A v)) ∧
      cst v Q * T = -(T * cst v Q) ∧ cst v R * T = T * cst v R := by
  have h1 := State.lift w 0 (state_zero h hv)
  rw [zero_add] at h1
  obtain ⟨β, _, _, μ, _, _, Q, R, X, hβ, hμ, hF, hS, hG, hQR⟩ := h1
  rw [pow_zero] at hβ
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.mp hβ
  have hu : (Finset.univ : Finset β) = {b} := by ext c; simp [hb c]
  refine ⟨μ, inferInstance, inferInstance, Q, R, X b b, hμ, hF, hS b b, ?_, hQR b b⟩
  have h2 := hG b b
  rwa [hu, Finset.sum_singleton, ite_eq_left rfl, pow_zero, mul_one] at h2

end HC.SkewLinear

/-- info: 'HC.SkewLinear.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.exists_lift
