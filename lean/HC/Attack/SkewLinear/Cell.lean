/-
The cell of order 2048 = 16 * 16 * 8 (section 2 of Part IV) and the tensor product of amicable pairs.
Formalises Puniru, "Real Hadamard orders with a prescribed odd part", v1.0, Part IV, pp. 19-21;
credit for the construction: Puniru, and H. Verma, arXiv:2612.27940, for the nilpotent matrix idea.
No square root occurs: every operator of the paper is multiplied by the scalar that makes it an integer matrix.
-/
import HC.Attack.SkewLinear.Defs
import HC.Attack.SkewLinear.Data

open Matrix
open scoped Kronecker

namespace HC.SkewLinear

open Skew (neg_kron kron_neg pm_mul base)

/-- **Tensor product of amicable pairs.** `Q ⊗ 1 + P ⊗ Q'` and `C ⊗ R'`, where `(Q, P)` and `(Q, C)` are two pairs
with the same `Q` and `P C = C P` (the case `P = C` is the plain product). -/
theorem Frame.kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n n' : ℕ}
    {Q P C : Matrix ι ι ℤ} {Q' R' : Matrix κ κ ℤ} (hP : Frame n Q P) (hC : Frame n Q C) (hPC : P * C = C * P)
    (h' : Frame n' Q' R') : Frame (n * n') (Q ⊗ₖ (1 : Matrix κ κ ℤ) + P ⊗ₖ Q') (C ⊗ₖ R') where
  skew := by
    rw [Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hP.skew,
      hP.symm, h'.skew, Matrix.transpose_one, neg_kron, kron_neg, neg_add]
  diag := by
    rintro ⟨i, p⟩
    simp [Matrix.kroneckerMap_apply, hP.diag, h'.diag]
  pm := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hne
    by_cases hpq : p = q
    · subst hpq
      have hij : i ≠ j := fun h => hne (by rw [h])
      simpa [Matrix.kroneckerMap_apply, h'.diag] using hP.pm i j hij
    · simpa [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq] using pm_mul (hP.wpm i j) (h'.pm p q hpq)
  sq := by
    rw [Skew.kron_NN hP.sq hP.wsq hP.anti h'.sq]
    congr 1
    push_cast
    ring
  symm := by rw [← Matrix.kroneckerMap_transpose, hC.symm, h'.symm]
  wpm := by
    rintro ⟨i, p⟩ ⟨j, q⟩
    exact pm_mul (hC.wpm i j) (h'.wpm p q)
  wsq := by
    rw [← Matrix.mul_kronecker_mul, hC.wsq, h'.wsq, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul]
    push_cast
    rfl
  anti := Skew.kron_NE hC.anti hPC h'.anti

/-- The pair `(U, P)` of order 16. -/
theorem frame_UP : Frame 16 base.U base.P :=
  ⟨base.U_skew, base.U_diag, base.U_pm, by rw [base.U_sq]; norm_num, base.P_symm, base.P_pm,
    by rw [base.P_sq]; norm_num, base.UP⟩

/-- The pair `(U, C)` of order 16. -/
theorem frame_UC : Frame 16 base.U base.C :=
  ⟨base.U_skew, base.U_diag, base.U_pm, by rw [base.U_sq]; norm_num, base.C_symm, base.C_pm,
    by rw [base.C_sq]; norm_num, base.UC⟩

/-- The pair `(V, B)` of order 8. -/
theorem frame_VB : Frame 8 Data.V Data.B :=
  ⟨Data.V_skew, Data.V_diag, Data.V_pm, by rw [Data.V_sq]; norm_num, Data.B_symm, Data.B_pm,
    by rw [Data.B_sq]; norm_num, Data.VB⟩

/-- The three tensor factors of the four operators. -/
def L : Fin 2 → Fin 2 → Matrix (Fin 16) (Fin 16) ℤ := ![![Data.L0, base.F], ![base.Fᵀ, Data.L1]]
/-- Second factor. -/
def Z : Fin 2 → Fin 2 → Matrix (Fin 16) (Fin 16) ℤ := ![![Data.X0, Data.Y0], ![Data.Y0, Data.X0]]
/-- Third factor. -/
def K : Fin 2 → Fin 2 → Matrix (Fin 8) (Fin 8) ℤ := ![![Data.H, Data.Hp], ![Data.Hm, Data.H]]

/-- `32 M i j` of Part IV. -/
def M (i j : Fin 2) : Matrix (Fin 16 × (Fin 16 × Fin 8)) (Fin 16 × (Fin 16 × Fin 8)) ℤ :=
  L i j ⊗ₖ (Z i j ⊗ₖ K i j)

theorem M_mul (i j u v : Fin 2) : M i j * (M u v)ᵀ =
    (L i j * (L u v)ᵀ) ⊗ₖ ((Z i j * (Z u v)ᵀ) ⊗ₖ (K i j * (K u v)ᵀ)) := by
  simp only [M, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]

theorem F_pm' (i j : Fin 16) : base.Fᵀ i j = 1 ∨ base.Fᵀ i j = -1 := base.F_pm j i

theorem M_cover (k l : Fin 16 × (Fin 16 × Fin 8)) : ∃ i j, (M i j k l = 1 ∨ M i j k l = -1) ∧
    ∀ i' j', (i' ≠ i ∨ j' ≠ j) → M i' j' k l = 0 := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨l1, l2, l3⟩ := l
  have e : ∀ i j, M i j (k1, k2, k3) (l1, l2, l3) = L i j k1 l1 * (Z i j k2 l2 * K i j k3 l3) :=
    fun _ _ => rfl
  simp only [e]
  rcases Data.XY_cover k2 l2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases Data.L_cover k1 l1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 0, pm_mul h0 (pm_mul hx (Data.H_pm k3 l3)), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [L, Z, hy, h1] at h ⊢
    · refine ⟨1, 1, pm_mul h1 (pm_mul hx (Data.H_pm k3 l3)), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [L, Z, hy, h0] at h ⊢
  · rcases Data.Hpm_cover k3 l3 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 1, pm_mul (base.F_pm k1 l1) (pm_mul hy h0), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [Z, K, hx, h1] at h ⊢
    · refine ⟨1, 0, pm_mul (F_pm' k1 l1) (pm_mul hy h1), fun i' j' h => ?_⟩
      fin_cases i' <;> fin_cases j' <;> simp [Z, K, hx, h0] at h ⊢

theorem FtFt : base.Fᵀ * base.Fᵀ = 0 := by
  rw [← Matrix.transpose_mul, base.F_sq, Matrix.transpose_zero]

/-- The relations (3) of Part IV, off-diagonal part. -/
theorem L_orth (i u : Fin 2) : L i 0 * (L u 1)ᵀ = 0 ∧ L i 1 * (L u 0)ᵀ = 0 := by
  fin_cases i <;> fin_cases u
  · exact ⟨Data.L0F0, Data.FL0⟩
  · exact ⟨Data.L0L1, base.F_sq⟩
  · exact ⟨FtFt, Data.L1L0⟩
  · exact ⟨Data.FtL1, Data.L1F⟩

/-- The relation (5) of Part IV: `M i j (M u j)ᵀ` does not depend on `j`. -/
theorem M_same (i u : Fin 2) : M i 1 * (M u 1)ᵀ = M i 0 * (M u 0)ᵀ := by
  rw [M_mul, M_mul]
  fin_cases i <;> fin_cases u
  · change (base.F * base.Fᵀ) ⊗ₖ ((Data.Y0 * Data.Y0ᵀ) ⊗ₖ (Data.Hp * Data.Hpᵀ)) =
      (Data.L0 * Data.L0ᵀ) ⊗ₖ ((Data.X0 * Data.X0ᵀ) ⊗ₖ (Data.H * Data.Hᵀ))
    rw [Data.FF, Data.YY, Data.XX, Data.HpHp, Data.HH]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    norm_num
  · change (base.F * Data.L1ᵀ) ⊗ₖ ((Data.Y0 * Data.X0ᵀ) ⊗ₖ (Data.Hp * Data.Hᵀ)) =
      (Data.L0 * base.F) ⊗ₖ ((Data.X0 * Data.Y0ᵀ) ⊗ₖ (Data.H * Data.Hmᵀ))
    rw [Data.FL1, Data.YX, Data.HpH]
  · change (Data.L1 * base.Fᵀ) ⊗ₖ ((Data.X0 * Data.Y0ᵀ) ⊗ₖ (Data.H * Data.Hpᵀ)) =
      (base.Fᵀ * Data.L0ᵀ) ⊗ₖ ((Data.Y0 * Data.X0ᵀ) ⊗ₖ (Data.Hm * Data.Hᵀ))
    rw [Data.L1Ft, Data.YX, Data.HHp]
  · change (Data.L1 * Data.L1ᵀ) ⊗ₖ ((Data.X0 * Data.X0ᵀ) ⊗ₖ (Data.H * Data.Hᵀ)) =
      (base.Fᵀ * base.F) ⊗ₖ ((Data.Y0 * Data.Y0ᵀ) ⊗ₖ (Data.Hm * Data.Hmᵀ))
    rw [Data.FtF, Data.YY, Data.XX, Data.HmHm, Data.HH]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    norm_num

theorem M_gram (i j u v : Fin 2) :
    M i j * (M u v)ᵀ = if j = v then M i 0 * (M u 0)ᵀ else 0 := by
  have h0 := L_orth i u
  fin_cases j <;> fin_cases v
  · rfl
  · change M i 0 * (M u 1)ᵀ = 0
    rw [M_mul, h0.1, Matrix.zero_kronecker]
  · change M i 1 * (M u 0)ᵀ = 0
    rw [M_mul, h0.2, Matrix.zero_kronecker]
  · exact M_same i u

theorem M_tot : M 0 0 * (M 0 0)ᵀ + M 1 0 * (M 1 0)ᵀ =
    (1024 : ℤ) • (1 : Matrix (Fin 16 × (Fin 16 × Fin 8)) (Fin 16 × (Fin 16 × Fin 8)) ℤ) := by
  rw [M_mul, M_mul]
  change (Data.L0 * Data.L0ᵀ) ⊗ₖ ((Data.X0 * Data.X0ᵀ) ⊗ₖ (Data.H * Data.Hᵀ)) +
    (base.Fᵀ * base.F) ⊗ₖ ((Data.Y0 * Data.Y0ᵀ) ⊗ₖ (Data.Hm * Data.Hmᵀ)) = _
  have h : base.Fᵀ * base.F = (32 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) - (2 : ℤ) • (Data.L0 * Data.L0ᵀ) := by
    rw [← Data.FF, ← base.F_anti, add_sub_cancel_left]
  rw [h, Data.YY, Data.XX, Data.HmHm, Data.HH]
  simp only [Skew.sub_kron, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

theorem UF' : base.U * base.Fᵀ = -(base.Fᵀ * base.U) := by
  have h := congrArg Matrix.transpose base.UF
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, base.U_skew, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg] at h
  exact h.symm

theorem PF' : base.P * base.Fᵀ = base.Fᵀ * base.P := by
  have h := congrArg Matrix.transpose base.PF
  rw [Matrix.transpose_mul, Matrix.transpose_mul, base.P_symm] at h
  exact h.symm

theorem UL (i j : Fin 2) : base.U * L i j = -(L i j * base.U) := by
  fin_cases i <;> fin_cases j
  exacts [Data.UL0, base.UF, UF', Data.UL1]

theorem PL (i j : Fin 2) : base.P * L i j = L i j * base.P := by
  fin_cases i <;> fin_cases j
  exacts [Data.PL0, base.PF, PF', Data.PL1]

theorem UZ (i j : Fin 2) : base.U * Z i j = -(Z i j * base.U) := by
  fin_cases i <;> fin_cases j
  exacts [Data.UX, Data.UY, Data.UY, Data.UX]

theorem PZ (i j : Fin 2) : base.P * Z i j = Z i j * base.P := by
  fin_cases i <;> fin_cases j
  exacts [Data.PX, Data.PY, Data.PY, Data.PX]

theorem CZ (i j : Fin 2) : base.C * Z i j = -(Z i j * base.C) := by
  fin_cases i <;> fin_cases j
  exacts [Data.CX, Data.CY, Data.CY, Data.CX]

theorem VK (i j : Fin 2) : Data.V * K i j = -(K i j * Data.V) := by
  fin_cases i <;> fin_cases j
  exacts [Data.VH, Data.VHp, Data.VHm, Data.VH]

theorem BK (i j : Fin 2) : Data.B * K i j = -(K i j * Data.B) := by
  fin_cases i <;> fin_cases j
  exacts [Data.BH, Data.BHp, Data.BHm, Data.BH]

/-- **Section 2 of Part IV.** The cell, on an index type of size `16 * 16 * 8`. -/
def cell : Cell (Fin 16 × (Fin 16 × Fin 8)) where
  M := M
  G := fun i u => M i 0 * (M u 0)ᵀ
  Q := base.U ⊗ₖ 1 + base.P ⊗ₖ (base.U ⊗ₖ 1 + base.P ⊗ₖ Data.V)
  R := base.P ⊗ₖ (base.C ⊗ₖ Data.B)
  card := by simp
  frame := frame_UP.kron frame_UP rfl (frame_UP.kron frame_UC base.PC frame_VB)
  cover := M_cover
  gram := M_gram
  tot := M_tot
  QM i j := by
    simp only [M, add_mul, mul_add, Matrix.kronecker_add, ← Matrix.mul_kronecker_mul, UL, PL, UZ, PZ, VK,
      Matrix.one_mul, Matrix.mul_one, neg_kron, kron_neg]
    abel
  RM i j := by
    simp only [M, ← Matrix.mul_kronecker_mul, PL, CZ, BK, neg_kron, kron_neg, neg_neg]

end HC.SkewLinear

/-- info: 'HC.SkewLinear.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.SkewLinear.cell
