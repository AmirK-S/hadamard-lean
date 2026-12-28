/-
The transfer of Part IV for a cell of ANY order `d` (the files Defs, Lift, Main do it for `d = 2048`): a cell of
order `d` and a witness of width `2 ^ w`, length `a`, give an amicable pair of order `16 d ^ w (2 a + 1)`.
Credit: the construction and the transfer are Puniru's, "Real Hadamard orders with a prescribed odd part", working
paper v1.0, Part IV, pp. 19-22; the matrices `U, P, C, F` of order 16 are of H. Verma's type,
arXiv:2612.27940. The file Cell256.lean gives a smaller cell (the factors `1, i, r` of order 2
in place of the halves of order 16).
The proofs are those of Lift.lean and Main.lean with 2048 replaced by `d`. No hypothesis on `d` is needed: `d` is
even for every cell (`CellD.exists_half`), and `d = 0` is harmless.
-/
import HC.Attack.SkewLinear.Main

open Matrix
open scoped Kronecker

namespace HC.SkewLinear

open Asym (A Sig inv dag arc mono)
open Skew (cst pos base cst_mul cst_add cst_neg cst_zero cst_one cst_kron cst_smul_one cst_apply dag_cst dag_kron
  neg_kron kron_neg)

/-- `Cell` with the order `d` as a parameter: four integer matrices `M i j` with disjoint supports covering the
square, `M i j (M u v)ᵀ = δ_jv G i u`, `G 0 0 + G 1 1 = d / 2`, and an amicable pair `Q, R` of order `d` with
`Q M = -M Q`, `R M = M R`. -/
structure CellD (d : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] where
  M : Fin 2 → Fin 2 → Matrix κ κ ℤ
  G : Fin 2 → Fin 2 → Matrix κ κ ℤ
  Q : Matrix κ κ ℤ
  R : Matrix κ κ ℤ
  card : Fintype.card κ = d
  frame : Frame d Q R
  cover : ∀ k l, ∃ i j, (M i j k l = 1 ∨ M i j k l = -1) ∧
    ∀ i' j', (i' ≠ i ∨ j' ≠ j) → M i' j' k l = 0
  gram : ∀ i j u v, M i j * (M u v)ᵀ = if j = v then G i u else 0
  tot : G 0 0 + G 1 1 = ((d / 2 : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)
  QM : ∀ i j, Q * M i j = -(M i j * Q)
  RM : ∀ i j, R * M i j = M i j * R

/-- The order of a cell is even: a row of the four matrices together has `d` signs, and squared norm `2 (d / 2)`. -/
theorem CellD.exists_half {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (C : CellD d κ) :
    ∃ g : ℕ, d = 2 * g ∧ C.G 0 0 + C.G 1 1 = (g : ℤ) • (1 : Matrix κ κ ℤ) := by
  refine ⟨d / 2, ?_, C.tot⟩
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · have h := C.card
    rw [Fintype.card_eq_zero] at h
    omega
  have h1 : ∀ l, ∑ i, ∑ j, C.M i j k l * C.M i j k l = 1 := by
    intro l
    obtain ⟨i, j, hpm, h0⟩ := C.cover k l
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rcases hpm with h | h <;> rw [h] <;> norm_num
    · intro j' _ hj
      rw [h0 i j' (Or.inr hj), zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi
      exact Finset.sum_eq_zero fun j' _ => by rw [h0 i' j' (Or.inl hi), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∀ i j, ∑ l, C.M i j k l * C.M i j k l = C.G i i k k := by
    intro i j
    have h := congrFun (congrFun (C.gram i j i j) k) k
    rw [ite_eq_left rfl, Matrix.mul_apply] at h
    exact h
  have h3 : ∑ l : κ, ∑ i, ∑ j, C.M i j k l * C.M i j k l = (d : ℤ) := by
    rw [Finset.sum_congr rfl fun l _ => h1 l]
    simp [C.card]
  have h4 := congrFun (congrFun C.tot k) k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, h2] at h3
  omega

/-- `State` with the order `d` of the cell as a parameter, after `e` steps, `r` bits remaining. -/
def StateD (d v l e r : ℕ) [NeZero v] : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (Q R : Matrix μ μ ℤ) (X : β → β → Matrix μ μ (A v)),
    Fintype.card β = 2 ^ r ∧ Fintype.card μ = d ^ e ∧ Frame (d ^ e) Q R ∧
    (∀ b c p q, Sig (arc l) (X b c p q)) ∧
    (∀ b b', ∑ c, X b c * dag (X b' c) =
      if b = b' then ((d ^ e * 2 ^ r * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0) ∧
    ∀ b c, cst v Q * X b c = -(X b c * cst v Q) ∧ cst v R * X b c = X b c * cst v R

/-- No bit lifted yet: the order of the cell does not enter. -/
theorem stateD_zero (d : ℕ) {w a v : ℕ} [NeZero v] (h : Sub.KLen w a) (hv : a ≤ v) : StateD d v a 0 w := by
  have h1 := state_zero h hv
  unfold State at h1
  unfold StateD
  rw [pow_zero] at h1 ⊢
  exact h1

/-- The lifted entry is one entry of one block, up to sign. -/
theorem CellD.lift_sig {κ μ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (C : CellD d κ) {v : ℕ} {S : Finset (ZMod v)}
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
theorem StateD.step {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (C : CellD d κ) {v l e r : ℕ} [NeZero v]
    (h : StateD d v l e (r + 1)) : StateD d v l (e + 1) r := by
  obtain ⟨β, _, _, μ, _, _, Q, R, X, hβ, hμ, hF, hS, hG, hQR⟩ := h
  have hcard : Fintype.card (Fin 2 × Fin (2 ^ r)) = Fintype.card β := by
    rw [hβ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_succ']
  let φ : Fin 2 × Fin (2 ^ r) ≃ β := Fintype.equivOfCardEq hcard
  obtain ⟨g, hdg, htot⟩ := C.exists_half
  have hd : (d : A v) = 2 * (g : A v) := by rw [hdg]; push_cast; rfl
  have hgram : ∀ i j u w, cst v (C.M i j) * cst v (C.M u w)ᵀ = if j = w then cst v (C.G i u) else 0 := by
    intro i j u w
    rw [← cst_mul, C.gram]
    split
    · rfl
    · exact cst_zero
  refine ⟨Fin (2 ^ r), inferInstance, inferInstance, κ × μ, inferInstance, inferInstance,
    C.Q ⊗ₖ (1 : Matrix μ μ ℤ) + C.R ⊗ₖ Q, C.R ⊗ₖ R,
    fun b c => ∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (φ (i, b)) (φ (j, c)), Fintype.card_fin _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, C.card, hμ, pow_succ']
  · rw [pow_succ']
    exact C.frame.kron C.frame rfl hF
  · intro b c p q
    exact C.lift_sig (fun i j => hS _ _) p q
  · intro b b'
    have h1 : ∀ c, (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (φ (i, b)) (φ (j, c))) *
        dag (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (φ (i, b')) (φ (j, c))) =
        ∑ i, ∑ u, cst v (C.G i u) ⊗ₖ ∑ j, X (φ (i, b)) (φ (j, c)) * dag (X (φ (u, b')) (φ (j, c))) := by
      intro c
      simp only [dag_sum, dag_kron, dag_cst]
      exact lift_mul _ (fun u j => dag (X (φ (u, b')) (φ (j, c)))) hgram
    have h2 : ∀ i u, ∑ c, ∑ j, X (φ (i, b)) (φ (j, c)) * dag (X (φ (u, b')) (φ (j, c))) =
        if φ (i, b) = φ (u, b') then ((d ^ e * 2 ^ (r + 1) * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0 := by
      intro i u
      rw [← hG, ← φ.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have h3 : cst v (C.G 0 0) + cst v (C.G 1 1) = (g : A v) • (1 : Matrix κ κ (A v)) := by
      rw [← cst_add, htot, cst_smul_one, Int.cast_natCast]
    have h4 : ∑ c, ((∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (φ (i, b)) (φ (j, c))) *
        dag (∑ i, ∑ j, cst v (C.M i j) ⊗ₖ X (φ (i, b')) (φ (j, c)))) =
        ∑ i, ∑ u, cst v (C.G i u) ⊗ₖ
          (if φ (i, b) = φ (u, b') then ((d ^ e * 2 ^ (r + 1) * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0) := by
      rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← kron_sum, h2]
    rw [h4]
    simp only [φ.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hb : b = b'
    · simp only [hb, and_true, ite_true, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ite_false,
        Matrix.kronecker_zero, add_zero, zero_add]
      rw [← Matrix.add_kronecker, h3, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        smul_smul]
      congr 1
      push_cast
      rw [hd]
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
theorem StateD.lift {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (C : CellD d κ) {v l : ℕ} [NeZero v] :
    ∀ (r e : ℕ), StateD d v l e r → StateD d v l (e + r) 0
  | 0, _, h => h
  | r + 1, e, h => by
    have h1 := StateD.lift C r (e + 1) (h.step C)
    rwa [show e + 1 + r = e + (r + 1) by ring] at h1

/-- **Section 3, conclusion.** The square matrix `T` of order `d ^ w`, with `T T† = d ^ w a` and (7). -/
theorem CellD.exists_lift {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (C : CellD d κ) {w a v : ℕ} [NeZero v] (h : Sub.KLen w a) (hv : a ≤ v) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q R : Matrix μ μ ℤ) (T : Matrix μ μ (A v)),
      Fintype.card μ = d ^ w ∧ Frame (d ^ w) Q R ∧ (∀ p q, Sig (arc a) (T p q)) ∧
      T * dag T = ((d ^ w * a : ℕ) : A v) • (1 : Matrix μ μ (A v)) ∧
      cst v Q * T = -(T * cst v Q) ∧ cst v R * T = T * cst v R := by
  have h1 := StateD.lift C w 0 (stateD_zero d h hv)
  rw [zero_add] at h1
  obtain ⟨β, _, _, μ, _, _, Q, R, X, hβ, hμ, hF, hS, hG, hQR⟩ := h1
  rw [pow_zero] at hβ
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.mp hβ
  have hu : (Finset.univ : Finset β) = {b} := by ext c; simp [hb c]
  refine ⟨μ, inferInstance, inferInstance, Q, R, X b b, hμ, hF, hS b b, ?_, hQR b b⟩
  have h2 := hG b b
  rwa [hu, Finset.sum_singleton, ite_eq_left rfl, pow_zero, mul_one] at h2

/-- **Transfer of Part IV (Puniru), for a cell of any order `d`.** -/
theorem hasAmicableOrder_of_cell {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (C : CellD d κ) {w a : ℕ}
    (h : Sub.KLen w a) : HasAmicableOrder (16 * d ^ w * (2 * a + 1)) := by
  obtain ⟨μ, _, _, Q, R, T, hμ, hF, hS, hG, hQ, hR⟩ := C.exists_lift (v := 2 * a + 1) h (by omega)
  have hn : 16 * d ^ w = d ^ w * 16 := mul_comm _ _
  -- `T† T = T T†`, because `T` is square
  have hG' : dag T * T = ((d ^ w * a : ℕ) : A (2 * a + 1)) • (1 : Matrix μ μ (A (2 * a + 1))) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have h0 : T = 0 := by
        ext p q g
        simpa [arc] using (hS p q g).2 (by simp [arc])
      rw [h0]; simp
    · rcases Nat.eq_zero_or_pos (d ^ w) with h0 | h0
      · have : IsEmpty μ := Fintype.card_eq_zero_iff.mp (hμ.trans h0)
        exact Subsingleton.elim _ _
      · exact Sub.gram_comm (Sub.isRegular_natCast (Nat.mul_pos h0 ha).ne') hG
  have hFF : cst (2 * a + 1) base.F * cst _ base.F = 0 := by rw [← cst_mul, base.F_sq, cst_zero]
  have hUF : cst (2 * a + 1) base.U * cst _ base.F = -(cst _ base.F * cst _ base.U) := by
    rw [← cst_mul, base.UF, cst_neg, cst_mul]
  have hCF : cst (2 * a + 1) base.C * cst _ base.F = -(cst _ base.F * cst _ base.C) := by
    rw [← cst_mul, base.CF, cst_neg, cst_mul]
  have hFt : cst (2 * a + 1) base.F * cst _ base.Fᵀ + cst _ base.Fᵀ * cst _ base.F = (32 : A (2 * a + 1)) • 1 := by
    rw [← cst_mul, ← cst_mul, ← cst_add, base.F_anti, cst_smul_one]; norm_num
  have hzz := Asym.mono_mul_inv_mono (1 : ZMod (2 * a + 1))
  rw [hn]
  refine close (N := Q ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℤ) + R ⊗ₖ base.U) (E := R ⊗ₖ base.C)
    (Y := mono (1 : ZMod (2 * a + 1)) • (T ⊗ₖ cst _ base.F)) ?_ (hF.kron hF rfl frame_UC) ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_prod, hμ, Fintype.card_fin]
  · rintro ⟨p, i⟩ ⟨q, j⟩
    have h1 := (Skew.sig_pm_mul (hS p q) (base.F_pm i j)).mono_mul (1 : ZMod (2 * a + 1))
    have h2 : pos (2 * a + 1) a = (arc a).image ((1 : ZMod (2 * a + 1)) + ·) := by
      have h3 := Skew.pos_add (2 * a + 1) 0 a
      rw [zero_add, Skew.pos_zero, Finset.empty_union, zero_add, Nat.cast_one] at h3
      exact h3
    rw [h2]
    have h4 : (mono (1 : ZMod (2 * a + 1)) • (T ⊗ₖ cst _ base.F)) (p, i) (q, j) =
        mono 1 * ((base.F i j : A (2 * a + 1)) * T p q) := by
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, cst_apply, smul_eq_mul]
      ring
    rw [h4]
    exact h1
  · rw [cst_add, cst_kron, cst_kron, cst_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, add_mul, mul_add, ← Matrix.mul_kronecker_mul, hQ, hR, hUF,
      Matrix.one_mul, Matrix.mul_one, Skew.neg_kron, Skew.kron_neg]
    module
  · rw [cst_kron]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hR, hCF, Skew.kron_neg, smul_neg]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hFF, Matrix.kronecker_zero, smul_zero]
  · rw [Asym.dag_smul, dag_kron, dag_cst]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hG, hG', smul_smul, hzz]
    rw [mul_comm (inv _), hzz, one_smul, one_smul, ← Matrix.kronecker_add, hFt, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    congr 1
    push_cast
    ring

end HC.SkewLinear

/-- info: 'HC.SkewLinear.hasAmicableOrder_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.hasAmicableOrder_of_cell
