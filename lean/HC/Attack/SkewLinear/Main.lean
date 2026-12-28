/-
The closing on the odd cycle (section 4 of Part IV) and the headline: a witness of width `2 ^ w` and length `a`
gives an amicable pair, hence a skew Hadamard matrix, of order `2 ^ (4 + 11 w) (2 a + 1)`.
Formalises Puniru, "Real Hadamard orders with a prescribed odd part", v1.0, Part IV, pp. 19-22; credit
for the theorem: Puniru, and H. Verma, arXiv:2612.27940, for the nilpotent matrix idea. The last corollary combines
it with the packets of J. Kline ("A subpower bound on the doublings needed for Hadamard orders") formalised in
HC.Sub.
-/
import HC.Attack.SkewLinear.Lift
import HC.Attack.Skew.Main
import HC.Sub.Main

open Matrix
open scoped Kronecker

namespace HC.SkewLinear

open Asym (A Sig inv dag arc dev mono)
open Skew (cst pos base cst_mul cst_add cst_neg cst_zero cst_one cst_kron cst_smul_one cst_apply dag_cst dag_kron
  dag_add dag_sub dag_mul dag_neg)

/-! ### Development of products -/

section dev

variable {v : ℕ} [NeZero v] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dev_dag (X : Matrix ι ι (A v)) : dev (dag X) = (dev X)ᵀ := by
  ext ⟨p, g⟩ ⟨q, k⟩
  change (inv (X q p)).coeff (k - g) = (X q p).coeff (g - k)
  rw [Asym.coeff_inv, neg_sub]

/-- Same computation as `Asym.dev_mul_transpose_apply`, for two matrices. -/
theorem dev_mul_transpose_apply (X Y : Matrix ι ι (A v)) (p : ι) (g : ZMod v) (q : ι) (k : ZMod v) :
    (dev X * (dev Y)ᵀ) (p, g) (q, k) = ((X * dag Y) p q).coeff (k - g) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, dev, Skew.dag_apply]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Asym.coeff_mul_inv]
  exact Fintype.sum_equiv (Equiv.subRight g) _ _ (fun j => by
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right])

theorem dev_mul (X Y : Matrix ι ι (A v)) : dev X * dev Y = dev (X * Y) := by
  have h := dev_dag (dag Y)
  rw [Asym.dag_dag] at h
  ext ⟨p, g⟩ ⟨q, k⟩
  rw [h, dev_mul_transpose_apply, Asym.dag_dag]
  rfl

theorem dev_neg (X : Matrix ι ι (A v)) : dev (-X) = -dev X := by
  ext ⟨p, g⟩ ⟨q, k⟩
  simp [dev]

theorem dev_smul_one (z : ℤ) : dev ((z : A v) • (1 : Matrix ι ι (A v))) =
    z • (1 : Matrix (ι × ZMod v) (ι × ZMod v) ℤ) := by
  ext ⟨p, g⟩ ⟨q, k⟩
  rw [← cst_smul_one]
  simp only [dev, cst_apply, Asym.coeff_intCast_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
    sub_eq_zero, smul_eq_mul]
  by_cases hgk : g = k
  · subst hgk
    by_cases hpq : p = q <;> simp [hpq]
  · simp [hgk, Ne.symm hgk]

end dev

/-! ### Closing -/

/-- Coefficients of `J + Y + ε Y†`: the constant part, the positive and the negative positions are disjoint. -/
theorem coeff_close {ι : Type*} {a : ℕ} {Y : Matrix ι ι (A (2 * a + 1))} (J : Matrix ι ι ℤ)
    (hY : ∀ p q, Sig (pos (2 * a + 1) a) (Y p q)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p q : ι) (g : ZMod (2 * a + 1)) :
    (g = 0 → ((cst (2 * a + 1) J + Y + (ε : A (2 * a + 1)) • dag Y) p q).coeff g = J p q) ∧
    (g ≠ 0 → ((cst (2 * a + 1) J + Y + (ε : A (2 * a + 1)) • dag Y) p q).coeff g = 1 ∨
      ((cst (2 * a + 1) J + Y + (ε : A (2 * a + 1)) • dag Y) p q).coeff g = -1) := by
  have e : ((cst (2 * a + 1) J + Y + (ε : A (2 * a + 1)) • dag Y) p q).coeff g =
      (if g = 0 then J p q else 0) + (Y p q).coeff g + ε * (Y q p).coeff (-g) := by
    have e1 : (cst (2 * a + 1) J + Y + (ε : A (2 * a + 1)) • dag Y) p q =
        ((J p q : ℤ) : A (2 * a + 1)) + Y p q + ε • inv (Y q p) := by
      rw [zsmul_eq_mul]; rfl
    rw [e1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Asym.coeff_intCast_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Asym.coeff_inv, smul_eq_mul]
  rw [e]
  have hv : (-g).val = if g = 0 then 0 else (2 * a + 1) - g.val := ZMod.neg_val g
  have hlt := ZMod.val_lt g
  constructor
  · rintro rfl
    have h0 : (0 : ZMod (2 * a + 1)) ∉ pos (2 * a + 1) a := by
      rw [Skew.mem_pos_iff, ZMod.val_zero]; omega
    rw [neg_zero, (hY p q 0).2 h0, (hY q p 0).2 h0]
    simp
  · intro hg
    rw [ite_eq_right hg] at hv ⊢
    have hg0 : g.val ≠ 0 := fun h => hg ((ZMod.val_eq_zero g).mp h)
    rw [zero_add]
    by_cases hm : g ∈ pos (2 * a + 1) a
    · have hm' : -g ∉ pos (2 * a + 1) a := by
        rw [Skew.mem_pos_iff] at hm ⊢; omega
      rw [(hY q p (-g)).2 hm', mul_zero, add_zero]
      exact (hY p q g).1 hm
    · have hm' : -g ∈ pos (2 * a + 1) a := by
        rw [Skew.mem_pos_iff] at hm ⊢; omega
      rw [(hY p q g).2 hm, zero_add]
      exact Skew.pm_mul hε ((hY q p (-g)).1 hm')

/-- **Section 4 of Part IV.** `S = N + Y - Y†` and `W = E + Y + Y†`, developed on the cycle of length `2 a + 1`. -/
theorem close {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ} {N E : Matrix ι ι ℤ}
    {Y : Matrix ι ι (A (2 * a + 1))} (hc : Fintype.card ι = n) (hF : Frame n N E)
    (hY : ∀ p q, Sig (pos (2 * a + 1) a) (Y p q))
    (hN : cst _ N * Y = -(Y * cst _ N)) (hE : cst _ E * Y = -(Y * cst _ E)) (hYY : Y * Y = 0)
    (hYZ : Y * dag Y + dag Y * Y = ((2 * n * a : ℕ) : A (2 * a + 1)) • (1 : Matrix ι ι (A (2 * a + 1)))) :
    HasAmicableOrder (n * (2 * a + 1)) := by
  have cNN : cst (2 * a + 1) N * cst _ N = (-(n - 1) : A (2 * a + 1)) • 1 := by
    rw [← cst_mul, hF.sq, cst_smul_one]; norm_num
  have cEE : cst (2 * a + 1) E * cst _ E = (n : A (2 * a + 1)) • 1 := by
    rw [← cst_mul, hF.wsq, cst_smul_one]; norm_num
  have cNE : cst (2 * a + 1) N * cst _ E = -(cst _ E * cst _ N) := by rw [← cst_mul, hF.anti, cst_neg, cst_mul]
  have hNZ : cst (2 * a + 1) N * dag Y = -(dag Y * cst _ N) := by
    have h := congrArg dag hN
    rw [dag_neg, dag_mul, dag_mul, dag_cst, hF.skew, cst_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h
    exact h.symm
  have hEZ : cst (2 * a + 1) E * dag Y = -(dag Y * cst _ E) := by
    have h := congrArg dag hE
    rw [dag_neg, dag_mul, dag_mul, dag_cst, hF.symm] at h
    rw [h, neg_neg]
  have hZZ : dag Y * dag Y = 0 := by
    rw [← dag_mul, hYY]
    ext1 i j; simp [Skew.dag_apply]
  have h1 := eq_sub_of_add_eq hYZ
  obtain ⟨S, hS⟩ : ∃ S, S = cst (2 * a + 1) N + Y + ((-1 : ℤ) : A (2 * a + 1)) • dag Y := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = cst (2 * a + 1) E + Y + ((1 : ℤ) : A (2 * a + 1)) • dag Y := ⟨_, rfl⟩
  have hS' : S = cst (2 * a + 1) N + Y - dag Y := by
    rw [hS, Int.cast_neg, Int.cast_one, neg_one_smul, sub_eq_add_neg]
  have hW' : W = cst (2 * a + 1) E + Y + dag Y := by rw [hW, Int.cast_one, one_smul]
  have hSd : dag S = -S := by
    rw [hS', dag_sub, dag_add, Asym.dag_dag, dag_cst, hF.skew, cst_neg]
    abel
  have hWd : dag W = W := by
    rw [hW', dag_add, dag_add, Asym.dag_dag, dag_cst, hF.symm]
    abel
  have hSS : S * S = ((-((n * (2 * a + 1) : ℕ) - 1) : ℤ) : A (2 * a + 1)) • 1 := by
    rw [hS']
    simp only [add_mul, sub_mul, mul_add, mul_sub, cNN, hN, hNZ, hYY, hZZ, h1]
    push_cast
    module
  have hWW : W * W = (((n * (2 * a + 1) : ℕ) : ℤ) : A (2 * a + 1)) • 1 := by
    rw [hW']
    simp only [add_mul, mul_add, cEE, hE, hEZ, hYY, hZZ, h1]
    push_cast
    module
  have hSW : S * W = -(W * S) := by
    rw [hS', hW']
    simp only [add_mul, sub_mul, mul_add, mul_sub, cNE, hN, hNZ, hE, hEZ, hYY, hZZ]
    abel
  refine ⟨ι × ZMod (2 * a + 1), inferInstance, inferInstance, dev S, dev W, ?_, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, hc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← dev_dag, hSd, dev_neg]
    · rintro ⟨p, g⟩
      change (S p p).coeff (g - g) = 0
      rw [hS, (coeff_close N hY (Or.inr rfl) p p (g - g)).1 (sub_self g), hF.diag]
    · rintro ⟨p, g⟩ ⟨q, k⟩ hne
      change (S p q).coeff (k - g) = 1 ∨ (S p q).coeff (k - g) = -1
      rw [hS]
      by_cases hgk : k - g = 0
      · rw [(coeff_close N hY (Or.inr rfl) p q (k - g)).1 hgk]
        exact hF.pm p q fun h => hne (by rw [h, sub_eq_zero.mp hgk])
      · exact (coeff_close N hY (Or.inr rfl) p q (k - g)).2 hgk
    · rw [dev_mul, hSS, dev_smul_one]
    · rw [← dev_dag, hWd]
    · rintro ⟨p, g⟩ ⟨q, k⟩
      change (W p q).coeff (k - g) = 1 ∨ (W p q).coeff (k - g) = -1
      rw [hW]
      by_cases hgk : k - g = 0
      · rw [(coeff_close E hY (Or.inl rfl) p q (k - g)).1 hgk]
        exact hF.wpm p q
      · exact (coeff_close E hY (Or.inl rfl) p q (k - g)).2 hgk
    · rw [dev_mul, hWW, dev_smul_one]
    · rw [dev_mul, dev_mul, hSW, dev_neg]

/-- An amicable pair contains a skew Hadamard matrix `1 + S`. -/
theorem HasAmicableOrder.hasSkewOrder {n : ℕ} (hn : 0 < n) (h : HasAmicableOrder n) : HasSkewOrder n := by
  obtain ⟨ι, _, _, S, W, hc, hF⟩ := h
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; exact hn)
  have ht : (1 + S)ᵀ = 1 - S := by rw [Matrix.transpose_add, Matrix.transpose_one, hF.skew, sub_eq_add_neg]
  refine hasSkewOrder_of_isHadamard (H := 1 + S) (isHadamard_of_pm _ (fun p q => ?_) ?_) ?_ hc
  · by_cases hpq : p = q
    · subst hpq; left; rw [Matrix.add_apply, Matrix.one_apply_eq, hF.diag, add_zero]
    · rw [Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add]; exact hF.pm p q hpq
  · rw [ht, hc, add_mul, mul_sub, mul_sub, hF.sq, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    module
  · rw [ht]
    module

/-- An amicable pair contains a symmetric Hadamard matrix `W`. -/
theorem HasAmicableOrder.exists_symm {n : ℕ} (hn : 0 < n) (h : HasAmicableOrder n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard ∧ Hᵀ = H := by
  obtain ⟨ι, _, _, S, W, hc, hF⟩ := h
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; exact hn)
  have hH := isHadamard_of_pm W hF.wpm (by rw [hF.symm, hF.wsq, hc])
  refine ⟨W.reindex (Fintype.equivFinOfCardEq hc) (Fintype.equivFinOfCardEq hc), hH.reindex _ _, ?_⟩
  rw [Matrix.transpose_reindex, hF.symm]

/-! ### The theorem of Part IV -/

/-- **Theorem of Part IV (Puniru).** A witness of width `2 ^ w` and length `a` gives an amicable pair (one skew, one
symmetric Hadamard matrix) of order `16 k ^ 11 (2 a + 1)`, `k = 2 ^ w`. -/
theorem hasAmicableOrder_of_klen {w a : ℕ} (h : Sub.KLen w a) :
    HasAmicableOrder (2 ^ (4 + 11 * w) * (2 * a + 1)) := by
  obtain ⟨μ, _, _, Q, R, T, hμ, hF, hS, hG, hQ, hR⟩ := exists_lift (v := 2 * a + 1) h (by omega)
  have hn : 2 ^ (4 + 11 * w) = 2048 ^ w * 16 := by
    rw [pow_add, pow_mul, mul_comm]; norm_num
  -- `T† T = T T†`, because `T` is square
  have hG' : dag T * T = ((2048 ^ w * a : ℕ) : A (2 * a + 1)) • (1 : Matrix μ μ (A (2 * a + 1))) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have h0 : T = 0 := by
        ext p q g
        simpa [arc] using (hS p q g).2 (by simp [arc])
      rw [h0]; simp
    · exact Sub.gram_comm (Sub.isRegular_natCast (by positivity)) hG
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

namespace HC

/-- **Headline (Puniru, Part IV).** The skew exponent is linear in the width exponent: `4 + 11 w`. -/
theorem hasSkewOrder_of_klen {w a : ℕ} (h : Sub.KLen w a) :
    HasSkewOrder (2 ^ (4 + 11 * w) * (2 * a + 1)) :=
  (SkewLinear.hasAmicableOrder_of_klen h).hasSkewOrder (by positivity)

/-- With the packets of J. Kline formalised in HC.Sub: every odd `q`, every `t ≥ 4 + 11 klineBound (q / 2)`. -/
theorem hasSkewOrder_of_klineBound (q t : ℕ) (hq : Odd q) (ht : 4 + 11 * klineBound (q / 2) ≤ t) :
    HasSkewOrder (2 ^ t * q) := by
  obtain ⟨a, rfl⟩ := hq
  rw [show (2 * a + 1) / 2 = a by omega] at ht
  obtain ⟨E, hE, hKE⟩ := Sub.closed_main Sub.klen_closed a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 + 11 * E ≤ t by omega)
  have h := (hasSkewOrder_of_klen hKE).two_pow_mul d
  rwa [← mul_assoc, ← pow_add, add_comm d] at h

/-- Non-vacuity: width `1`, length `1`, order `16 * 3`. -/
example : HasSkewOrder (2 ^ 4 * 3) := hasSkewOrder_of_klen (w := 0) (a := 1) Sub.klen_zero_one

end HC

/-- info: 'HC.SkewLinear.hasAmicableOrder_of_klen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.hasAmicableOrder_of_klen

/-- info: 'HC.hasSkewOrder_of_klineBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_klineBound

/-- info: 'HC.hasSkewOrder_of_klen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_klen
