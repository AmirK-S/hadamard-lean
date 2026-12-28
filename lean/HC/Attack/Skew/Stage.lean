/-
The stage recursion and its closing: `stage_zero`, `Stage.step`, `Stage.hasSkewOrder`.

The four base matrices are a hypothesis `B : Base` (see Defs.lean); they are constructed elsewhere.
Source of the idea: H. Verma, arXiv:2612.27940.
-/
import HC.Attack.Skew.Defs
import HC.Asym.Develop

open Matrix
open scoped Kronecker

namespace HC
namespace Skew

open Asym (A Sig inv dag dev)

noncomputable
section

/-! ### Kronecker identities over a commutative ring -/

section kron

variable {R : Type*} [CommRing R] {m ι : Type*}

theorem neg_kron (X : Matrix m m R) (Y : Matrix ι ι R) : (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

theorem kron_neg (X : Matrix m m R) (Y : Matrix ι ι R) : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

theorem sub_kron (X X' : Matrix m m R) (Y : Matrix ι ι R) :
    (X - X') ⊗ₖ Y = X ⊗ₖ Y - X' ⊗ₖ Y := by
  ext i j; simp [Matrix.kroneckerMap_apply, sub_mul]

theorem kron_sub (X : Matrix m m R) (Y Y' : Matrix ι ι R) :
    X ⊗ₖ (Y - Y') = X ⊗ₖ Y - X ⊗ₖ Y' := by
  ext i j; simp [Matrix.kroneckerMap_apply, mul_sub]

variable [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
variable {U P C F G : Matrix m m R} {N E Y Z : Matrix ι ι R}

/-- `N'² = x + y z`. -/
theorem kron_NN {x y z : R} (hU : U * U = x • (1 : Matrix m m R)) (hP : P * P = y • (1 : Matrix m m R))
    (hUP : U * P = -(P * U)) (hN : N * N = z • (1 : Matrix ι ι R)) :
    (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N) * (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N) =
      (x + y * z) • (1 : Matrix (m × ι) (m × ι) R) := by
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, hU, hP, hUP, hN, Matrix.one_mul,
    Matrix.mul_one, neg_kron, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

/-- `N' E' = -E' N'`. -/
theorem kron_NE (hUC : U * C = -(C * U)) (hPC : P * C = C * P) (hNE : N * E = -(E * N)) :
    (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N) * (C ⊗ₖ E) =
      -((C ⊗ₖ E) * (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N)) := by
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, hUC, hPC, hNE, Matrix.one_mul,
    Matrix.mul_one, neg_kron, kron_neg]
  module

/-- `N' Y' = -Y' N'`. -/
theorem kron_NY (b : R) (hP : P * P = (16 : R) • (1 : Matrix m m R)) (hUP : U * P = -(P * U))
    (hUF : U * F = -(F * U)) (hPF : P * F = F * P) (hNE : N * E = -(E * N))
    (hNY : N * Y = -(Y * N)) :
    (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N) * (P ⊗ₖ Y + b • (F ⊗ₖ E)) =
      -((P ⊗ₖ Y + b • (F ⊗ₖ E)) * (U ⊗ₖ (1 : Matrix ι ι R) + P ⊗ₖ N)) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hP, hUP,
    hUF, hPF, hNE, hNY, Matrix.one_mul, Matrix.mul_one, neg_kron, kron_neg]
  module

/-- `E' Y' = -Y' E'`. -/
theorem kron_EY (b : R) (hPC : P * C = C * P) (hCF : C * F = -(F * C)) (hEY : E * Y = -(Y * E)) :
    (C ⊗ₖ E) * (P ⊗ₖ Y + b • (F ⊗ₖ E)) = -((P ⊗ₖ Y + b • (F ⊗ₖ E)) * (C ⊗ₖ E)) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hPC,
    hCF, hEY, neg_kron, kron_neg]
  module

/-- `Y'² = 0`. -/
theorem kron_YY (b : R) (hPF : P * F = F * P) (hF : F * F = 0) (hEY : E * Y = -(Y * E))
    (hY : Y * Y = 0) :
    (P ⊗ₖ Y + b • (F ⊗ₖ E)) * (P ⊗ₖ Y + b • (F ⊗ₖ E)) = 0 := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hPF,
    hF, hEY, hY, kron_neg, Matrix.kronecker_zero, Matrix.zero_kronecker]
  module

/-- `Y' Y'† + Y'† Y' = 16 c + 32 e b b*`, with `Z` for `Y†` and `G` for `Fᵀ`. -/
theorem kron_YZ (b b' : R) {c e : R} (hP : P * P = (16 : R) • (1 : Matrix m m R))
    (hPF : P * F = F * P) (hPG : P * G = G * P) (hFG : F * G + G * F = (32 : R) • (1 : Matrix m m R))
    (hE : E * E = e • (1 : Matrix ι ι R)) (hEY : E * Y = -(Y * E)) (hEZ : E * Z = -(Z * E))
    (hYZ : Y * Z + Z * Y = c • (1 : Matrix ι ι R)) :
    (P ⊗ₖ Y + b • (F ⊗ₖ E)) * (P ⊗ₖ Z + b' • (G ⊗ₖ E)) +
      (P ⊗ₖ Z + b' • (G ⊗ₖ E)) * (P ⊗ₖ Y + b • (F ⊗ₖ E)) =
      (16 * c + 32 * e * (b * b')) • (1 : Matrix (m × ι) (m × ι) R) := by
  have h1 : Y * Z = c • (1 : Matrix ι ι R) - Z * Y := eq_sub_of_add_eq hYZ
  have h2 : F * G = (32 : R) • (1 : Matrix m m R) - G * F := eq_sub_of_add_eq hFG
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hP, hPF,
    hPG, h1, h2, hE, hEY, hEZ, kron_neg, sub_kron, kron_sub, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

end kron

/-! ### Integer matrices as constants, and the involution -/

section cst

variable {v : ℕ} {κ ι : Type*}

/-- An integer matrix seen over the group ring. -/
def cst (v : ℕ) (M : Matrix κ κ ℤ) : Matrix κ κ (A v) := M.map (fun z => (z : A v))

theorem cst_apply (M : Matrix κ κ ℤ) (i j : κ) : cst v M i j = (M i j : A v) := rfl

theorem cst_neg (M : Matrix κ κ ℤ) : cst v (-M) = -cst v M := by
  ext1 i j; simp [cst_apply]

theorem cst_add (M M' : Matrix κ κ ℤ) : cst v (M + M') = cst v M + cst v M' := by
  ext1 i j; simp [cst_apply]

theorem cst_zero : cst v (0 : Matrix κ κ ℤ) = 0 := by
  ext1 i j; simp [cst_apply]

theorem cst_mul [Fintype κ] (M M' : Matrix κ κ ℤ) : cst v (M * M') = cst v M * cst v M' := by
  ext1 i j; simp [cst_apply, Matrix.mul_apply]

theorem cst_one [DecidableEq κ] : cst v (1 : Matrix κ κ ℤ) = 1 := by
  ext1 i j; by_cases h : i = j <;> simp [cst_apply, Matrix.one_apply, h]

theorem cst_smul_one [DecidableEq κ] (z : ℤ) :
    cst v (z • (1 : Matrix κ κ ℤ)) = (z : A v) • 1 := by
  ext1 i j
  rw [cst_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem cst_kron (M : Matrix κ κ ℤ) (M' : Matrix ι ι ℤ) : cst v (M ⊗ₖ M') = cst v M ⊗ₖ cst v M' := by
  ext1 i j; simp [cst_apply, Matrix.kroneckerMap_apply]

theorem dag_apply (X : Matrix κ κ (A v)) (i j : κ) : dag X i j = inv (X j i) := rfl

theorem dag_cst (M : Matrix κ κ ℤ) : dag (cst v M) = cst v Mᵀ := by
  ext1 i j; simp [dag_apply, cst_apply]

theorem dag_neg (X : Matrix κ κ (A v)) : dag (-X) = -dag X := by
  ext1 i j; simp [dag_apply]

theorem dag_add (X Y : Matrix κ κ (A v)) : dag (X + Y) = dag X + dag Y := by
  ext1 i j; simp [dag_apply]

theorem dag_sub (X Y : Matrix κ κ (A v)) : dag (X - Y) = dag X - dag Y := by
  ext1 i j; simp [dag_apply]

theorem dag_mul [Fintype κ] (X Y : Matrix κ κ (A v)) : dag (X * Y) = dag Y * dag X := by
  ext1 i j; simp [dag_apply, Matrix.mul_apply, mul_comm]

theorem dag_kron (X : Matrix κ κ (A v)) (Y : Matrix ι ι (A v)) : dag (X ⊗ₖ Y) = dag X ⊗ₖ dag Y := by
  ext1 i j; simp [dag_apply, Matrix.kroneckerMap_apply]

/-- A sign times a sign element is a sign element. -/
theorem sig_pm_mul {S : Finset (ZMod v)} {x : A v} (hx : Sig S x) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    Sig S ((z : A v) * x) := by
  rcases hz with rfl | rfl
  · simpa using hx
  · intro g
    have h := hx g
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply]
    refine ⟨fun hg => ?_, fun hg => by rw [h.2 hg, neg_zero]⟩
    rcases h.1 hg with h' | h' <;> rw [h'] <;> simp

end cst

theorem pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

end

/-! ### Stages -/

/-- A stage with parameters `(d, S, s)`: on some index type of cardinality `16 ^ d`, integer matrices
`N`, `E` and a matrix `Y` over `ℤ[ZMod v]` with the conditions (I1) to (I5) below.
The base `B` does not occur in the conditions; it is a parameter so that `Stage.step` can use it. -/
def Stage (_B : Base) (v d : ℕ) (S : Finset (ZMod v)) (s : Asym.A v) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (N E : Matrix ι ι ℤ) (Y : Matrix ι ι (Asym.A v)),
    Fintype.card ι = 16 ^ d ∧
    -- (I1)
    (Nᵀ = -N ∧ (∀ p, N p p = 0) ∧ (∀ p q, p ≠ q → N p q = 1 ∨ N p q = -1) ∧
      N * N = (-(16 ^ d - 1) : ℤ) • (1 : Matrix ι ι ℤ)) ∧
    -- (I2)
    (Eᵀ = E ∧ (∀ p q, E p q = 1 ∨ E p q = -1) ∧ E * E = (16 ^ d : ℤ) • (1 : Matrix ι ι ℤ) ∧
      N * E = -(E * N)) ∧
    -- (I3)
    (∀ p q, Asym.Sig S (Y p q)) ∧
    -- (I4)
    (cst v N * Y = -(Y * cst v N) ∧ cst v E * Y = -(Y * cst v E)) ∧
    -- (I5)
    (Y * Y = 0 ∧ Y * Asym.dag Y + Asym.dag Y * Y = (2 * 16 ^ d * s) • (1 : Matrix ι ι (Asym.A v)))

/-- **Lemma.** The empty stage. -/
theorem stage_zero (B : Base) (v : ℕ) [NeZero v] : Stage B v 0 ∅ 0 := by
  refine ⟨Fin 1, inferInstance, inferInstance, 0, 1, 0, by simp, ⟨by simp, by simp, ?_, by simp⟩,
    ⟨by simp, ?_, by simp, by simp⟩, ?_, ⟨by simp, by simp⟩, by simp, by simp⟩
  · intro p q h; exact absurd (Subsingleton.elim p q) h
  · intro p q; left; rw [Subsingleton.elim p q, Matrix.one_apply_eq]
  · intro p q g; simp

/-- **Lemma.** One more piece `b`, one more factor `16`. -/
theorem Stage.step {B : Base} {v d : ℕ} {S T : Finset (ZMod v)} {s b : Asym.A v}
    (h : Stage B v d S s) (hb : Asym.Sig T b) (hST : Disjoint S T) :
    Stage B v (d + 1) (S ∪ T) (s + b * Asym.inv b) := by
  obtain ⟨ι, _, _, N, E, Y, hc, ⟨hNt, hN0, hNpm, hNN⟩, ⟨hEt, hEpm, hEE, hNE⟩, hY, ⟨hNY, hEY⟩,
    hYY, hYZ⟩ := h
  -- the relations of the base, over the group ring
  have cP : cst v B.P * cst v B.P = (16 : Asym.A v) • 1 := by
    rw [← cst_mul, B.P_sq, cst_smul_one]; norm_num
  have cPF : cst v B.P * cst v B.F = cst v B.F * cst v B.P := by rw [← cst_mul, B.PF, cst_mul]
  have cPC : cst v B.P * cst v B.C = cst v B.C * cst v B.P := by rw [← cst_mul, B.PC, cst_mul]
  have cPG : cst v B.P * cst v B.Fᵀ = cst v B.Fᵀ * cst v B.P := by
    have h := congrArg Matrix.transpose B.PF
    rw [Matrix.transpose_mul, Matrix.transpose_mul, B.P_symm] at h
    rw [← cst_mul, ← h, cst_mul]
  have cUP : cst v B.U * cst v B.P = -(cst v B.P * cst v B.U) := by
    rw [← cst_mul, B.UP, cst_neg, cst_mul]
  have cUF : cst v B.U * cst v B.F = -(cst v B.F * cst v B.U) := by
    rw [← cst_mul, B.UF, cst_neg, cst_mul]
  have cCF : cst v B.C * cst v B.F = -(cst v B.F * cst v B.C) := by
    rw [← cst_mul, B.CF, cst_neg, cst_mul]
  have cFF : cst v B.F * cst v B.F = 0 := by rw [← cst_mul, B.F_sq, cst_zero]
  have cFG : cst v B.F * cst v B.Fᵀ + cst v B.Fᵀ * cst v B.F = (32 : Asym.A v) • 1 := by
    rw [← cst_mul, ← cst_mul, ← cst_add, B.F_anti, cst_smul_one]; norm_num
  have cNE : cst v N * cst v E = -(cst v E * cst v N) := by rw [← cst_mul, hNE, cst_neg, cst_mul]
  have cEE : cst v E * cst v E = (16 ^ d : Asym.A v) • 1 := by
    rw [← cst_mul, hEE, cst_smul_one]; norm_num
  have hEZ : cst v E * Asym.dag Y = -(Asym.dag Y * cst v E) := by
    have h := congrArg Asym.dag hEY
    rw [dag_neg, dag_mul, dag_mul, dag_cst, hEt] at h
    rw [h, neg_neg]
  -- the new matrices
  have eN : cst v (B.U ⊗ₖ (1 : Matrix ι ι ℤ) + B.P ⊗ₖ N) =
      cst v B.U ⊗ₖ (1 : Matrix ι ι (Asym.A v)) + cst v B.P ⊗ₖ cst v N := by
    rw [cst_add, cst_kron, cst_kron, cst_one]
  have eZ : Asym.dag (cst v B.P ⊗ₖ Y + b • (cst v B.F ⊗ₖ cst v E)) =
      cst v B.P ⊗ₖ Asym.dag Y + Asym.inv b • (cst v B.Fᵀ ⊗ₖ cst v E) := by
    rw [dag_add, dag_kron, dag_cst, B.P_symm, Asym.dag_smul, dag_kron, dag_cst, dag_cst, hEt]
  refine ⟨Fin 16 × ι, inferInstance, inferInstance, B.U ⊗ₖ (1 : Matrix ι ι ℤ) + B.P ⊗ₖ N,
    B.C ⊗ₖ E, cst v B.P ⊗ₖ Y + b • (cst v B.F ⊗ₖ cst v E), ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_prod, hc, Fintype.card_fin, pow_succ, mul_comm]
  · rw [Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
      B.U_skew, B.P_symm, hNt, Matrix.transpose_one, neg_kron, kron_neg, neg_add]
  · rintro ⟨i, p⟩
    simp [Matrix.kroneckerMap_apply, B.U_diag, hN0]
  · rintro ⟨i, p⟩ ⟨j, q⟩ hne
    by_cases hpq : p = q
    · subst hpq
      have hij : i ≠ j := fun h => hne (by rw [h])
      simpa [Matrix.kroneckerMap_apply, hN0] using B.U_pm i j hij
    · simpa [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq] using
        pm_mul (B.P_pm i j) (hNpm p q hpq)
  · rw [kron_NN B.U_sq B.P_sq B.UP hNN]
    congr 1
    ring
  · rw [← Matrix.kroneckerMap_transpose, B.C_symm, hEt]
  · rintro ⟨i, p⟩ ⟨j, q⟩
    exact pm_mul (B.C_pm i j) (hEpm p q)
  · rw [← Matrix.mul_kronecker_mul, B.C_sq, hEE, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul]
    congr 1
    ring
  · exact kron_NE B.UC B.PC hNE
  · rintro ⟨i, p⟩ ⟨j, q⟩
    have h1 := sig_pm_mul (hY p q) (B.P_pm i j)
    have h2 := sig_pm_mul hb (pm_mul (B.F_pm i j) (hEpm p q))
    have h3 := h1.add h2 hST
    have e : (cst v B.P ⊗ₖ Y + b • (cst v B.F ⊗ₖ cst v E)) (i, p) (j, q) =
        (B.P i j : Asym.A v) * Y p q + ((B.F i j * E p q : ℤ) : Asym.A v) * b := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, cst_apply,
        smul_eq_mul, Int.cast_mul]
      ring
    rw [e]
    exact h3
  · rw [eN]
    exact kron_NY b cP cUP cUF cPF cNE hNY
  · rw [cst_kron]
    exact kron_EY b cPC cCF hEY
  · exact kron_YY b cPF cFF hEY hYY
  · rw [eZ, kron_YZ b (Asym.inv b) cP cPF cPG cFG cEE hEY hEZ hYZ]
    congr 1
    ring

/-! ### Closing -/

/-- The image of `{1, ..., m}` in `ZMod v`. -/
def pos (v m : ℕ) : Finset (ZMod v) := (Finset.Icc 1 m).image (fun i : ℕ => (i : ZMod v))

theorem pos_zero (v : ℕ) : pos v 0 = ∅ := by simp [pos]

theorem mem_pos_iff {a : ℕ} (g : ZMod (2 * a + 1)) :
    g ∈ pos (2 * a + 1) a ↔ 1 ≤ g.val ∧ g.val ≤ a := by
  simp only [pos, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro h
    exact ⟨g.val, h, ZMod.natCast_zmod_val g⟩

/-- **Lemma.** A full stage gives a skew Hadamard matrix of order `16 ^ r * (2 a + 1)`. -/
theorem Stage.hasSkewOrder {B : Base} {a r : ℕ}
    (h : Stage B (2 * a + 1) r (pos (2 * a + 1) a) (a : Asym.A (2 * a + 1))) :
    HasSkewOrder (16 ^ r * (2 * a + 1)) := by
  obtain ⟨ι, _, _, N, E, Y, hc, ⟨hNt, hN0, hNpm, hNN⟩, -, hY, ⟨hNY, -⟩, hYY, hYZ⟩ := h
  have cNN : cst (2 * a + 1) N * cst (2 * a + 1) N = (-(16 ^ r - 1) : Asym.A (2 * a + 1)) • 1 := by
    rw [← cst_mul, hNN, cst_smul_one]; norm_num
  have hNZ : cst (2 * a + 1) N * Asym.dag Y = -(Asym.dag Y * cst (2 * a + 1) N) := by
    have h := congrArg Asym.dag hNY
    rw [dag_neg, dag_mul, dag_mul, dag_cst, hNt, cst_neg, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg] at h
    exact h.symm
  have hZZ : Asym.dag Y * Asym.dag Y = 0 := by
    rw [← dag_mul, hYY]
    ext1 i j; simp [dag_apply]
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + cst (2 * a + 1) N + Y - Asym.dag Y := ⟨_, rfl⟩
  have hXd : Asym.dag X = 1 - cst (2 * a + 1) N + Asym.dag Y - Y := by
    rw [hX, dag_sub, dag_add, dag_add, Asym.dag_dag, dag_cst, hNt, cst_neg, ← cst_one, dag_cst,
      Matrix.transpose_one, sub_eq_add_neg (cst _ 1)]
  have hXX : X * Asym.dag X = ((16 ^ r * (2 * a + 1) : ℕ) : Asym.A (2 * a + 1)) • 1 := by
    have h1 := eq_sub_of_add_eq hYZ
    rw [hXd, hX]
    simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one, cNN, hNY, hNZ,
      hYY, hZZ, h1]
    push_cast
    module
  have hsum : X + Asym.dag X = (2 : Asym.A (2 * a + 1)) • 1 := by
    rw [hXd, hX]
    module
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; positivity)
  have hcard : Fintype.card (ι × ZMod (2 * a + 1)) = 16 ^ r * (2 * a + 1) := by
    rw [Fintype.card_prod, ZMod.card, hc]
  -- the coefficients of `X` are signs
  have hcoef : ∀ p q g, (X p q).coeff g = 1 ∨ (X p q).coeff g = -1 := by
    intro p q g
    have e : (X p q).coeff g = (if g = 0 then ((1 : Matrix ι ι ℤ) p q + N p q) else 0) +
        (Y p q).coeff g - (Y q p).coeff (-g) := by
      have e1 : X p q = (((1 : Matrix ι ι ℤ) p q + N p q : ℤ) : Asym.A (2 * a + 1)) + Y p q -
          Asym.inv (Y q p) := by
        rw [hX, ← cst_one, ← cst_add]; rfl
      rw [e1, AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Asym.coeff_intCast_apply, Asym.coeff_inv]
    rw [e]
    have hv : (-g).val = if g = 0 then 0 else (2 * a + 1) - g.val := ZMod.neg_val g
    have hlt := ZMod.val_lt g
    by_cases hg : g = 0
    · subst hg
      have h0 : (0 : ZMod (2 * a + 1)) ∉ pos (2 * a + 1) a := by
        rw [mem_pos_iff, ZMod.val_zero]; omega
      rw [neg_zero, (hY p q 0).2 h0, (hY q p 0).2 h0, ite_eq_left rfl, add_zero, sub_zero]
      by_cases hpq : p = q
      · subst hpq; left; rw [Matrix.one_apply_eq, hN0, add_zero]
      · rw [Matrix.one_apply_ne hpq, zero_add]; exact hNpm p q hpq
    · rw [ite_eq_right hg] at hv ⊢
      have hg0 : g.val ≠ 0 := fun h => hg ((ZMod.val_eq_zero g).mp h)
      rw [zero_add]
      by_cases hm : g ∈ pos (2 * a + 1) a
      · have hm' : -g ∉ pos (2 * a + 1) a := by
          rw [mem_pos_iff] at hm ⊢; omega
        rw [(hY q p (-g)).2 hm', sub_zero]
        exact (hY p q g).1 hm
      · have hm' : -g ∈ pos (2 * a + 1) a := by
          rw [mem_pos_iff] at hm ⊢; omega
        rw [(hY p q g).2 hm, zero_sub]
        rcases (hY q p (-g)).1 hm' with h' | h' <;> rw [h'] <;> simp
  have hH := Asym.dev_mul_transpose hXX
  have hHad := isHadamard_of_pm (Asym.dev X) (fun x y => hcoef _ _ _) (by rw [hH, hcard])
  refine hasSkewOrder_of_isHadamard hHad ?_ hcard
  ext ⟨p, x⟩ ⟨q, y⟩
  have h1 := congrArg (fun z : Asym.A (2 * a + 1) => z.coeff (y - x)) (congrFun (congrFun hsum p) q)
  have h2 : (2 : Asym.A (2 * a + 1)) • (1 : Matrix ι ι (Asym.A (2 * a + 1))) =
      cst (2 * a + 1) ((2 : ℤ) • 1) := by rw [cst_smul_one]; norm_num
  simp only [h2, cst_apply, Asym.coeff_intCast_apply, Matrix.add_apply, dag_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Asym.coeff_inv, neg_sub] at h1
  change (X p q).coeff (y - x) + (X q p).coeff (x - y) = _
  rw [h1]
  by_cases hxy : x = y
  · subst hxy
    by_cases hpq : p = q <;> simp [hpq]
  · have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    simp [hxy, this]

end Skew
end HC

/-- info: 'HC.Skew.Stage.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Skew.Stage.step

/-- info: 'HC.Skew.Stage.hasSkewOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Skew.Stage.hasSkewOrder
