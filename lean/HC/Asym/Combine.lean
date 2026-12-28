/-
Combining (after Du-Jiang Theorem 4, with a scalar second sequence). A "sequence over {0} ∪ SP_v of length n"
is one matrix `X : Matrix ι ι (A n)`; its value at `g` is the coefficient matrix `cm X g : Matrix ι ι ℤ`.
"Perfect" is two-sided (`Perf`), which is what the step needs.





    comb X β = [[ X,                  β·1        ],
                [ -(T^(-1) β*)·1,     T^(-1) X†  ]]       on ι ⊕ ι.

Depends on: HC.Asym.Sig.
-/
import HC.Asym.Sig

open Matrix

namespace HC
namespace Asym

noncomputable
section

variable {n : ℕ} {ι : Type*}

/-- `X† = (X.map inv)ᵀ`: entrywise involution, then transpose. -/
def dag (X : Matrix ι ι (A n)) : Matrix ι ι (A n) := (X.map inv)ᵀ

/-- The coefficient matrix of `X` at `g`: `(cm X g) p q = (X p q).coeff g`. -/
def cm (X : Matrix ι ι (A n)) (g : ZMod n) : Matrix ι ι ℤ := fun p q => (X p q).coeff g

variable [DecidableEq ι]

/-- The combining step: `fromBlocks X (β • 1) (-(T^(-1) · inv β) • 1) (T^(-1) • X†)`. -/
def comb (X : Matrix ι ι (A n)) (β : A n) : Matrix (ι ⊕ ι) (ι ⊕ ι) (A n) :=
  fromBlocks X (β • 1) ((-(mono (-1) * inv β)) • 1) ((mono (-1) : A n) • dag X)

variable [Fintype ι]

/-- Signed permutation matrix, as `M Mᵀ = 1` over `ℤ` (it forces one `±1`
per row). -/
def IsSP (M : Matrix ι ι ℤ) : Prop := M * Mᵀ = 1

/-- `Good S X`: the coefficient matrices of `X` are signed permutation matrices on `S`
and zero off `S`. -/
def Good (S : Finset (ZMod n)) (X : Matrix ι ι (A n)) : Prop :=
  (∀ g ∈ S, IsSP (cm X g)) ∧ (∀ g ∉ S, cm X g = 0)

/-- `Perf s X`: `X X† = s·1` and `X† X = s·1`. -/
def Perf (s : A n) (X : Matrix ι ι (A n)) : Prop :=
  X * dag X = s • (1 : Matrix ι ι (A n)) ∧ dag X * X = s • (1 : Matrix ι ι (A n))

/-! ### The involution on matrices -/

/-- `X†† = X`. -/
theorem dag_dag (X : Matrix ι ι (A n)) : dag (dag X) = X := by
  ext p q
  simp [dag, inv_inv_apply]

/-- `(s·1)† = s*·1`. -/
theorem dag_smul_one (s : A n) : dag (s • (1 : Matrix ι ι (A n))) = inv s • 1 := by
  ext p q
  by_cases h : p = q
  · subst h; simp [dag]
  · simp [dag, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- `(s·X)† = s*·X†`. -/
theorem dag_smul (s : A n) (X : Matrix ι ι (A n)) : dag (s • X) = inv s • dag X := by
  ext p q
  simp [dag]

/-- `(comb X β)† = fromBlocks X† (-(T β)·1) (β*·1) (T·X)`.

-/
theorem dag_comb (X : Matrix ι ι (A n)) (β : A n) :
    dag (comb X β) = fromBlocks (dag X) ((-(mono 1 * β)) • 1) (inv β • 1) ((mono 1 : A n) • X) := by
  ext (i | i) (j | j)
  all_goals by_cases h : i = j
  all_goals first
    | (subst h; simp [dag, comb, inv_mono, inv_inv_apply])
    | simp [dag, comb, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), inv_mono, inv_inv_apply]

/-! ### The combined matrix is perfect -/

/-- If `X` is perfect with constant `s`, then `X' X'† = (s + β β*)·1` for `X' = comb X β`.


-/
theorem comb_mul_dag {s : A n} {X : Matrix ι ι (A n)} (hX : Perf s X) (β : A n) :
    comb X β * dag (comb X β) = (s + β * inv β) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (A n)) := by
  have hu : (mono (-1) : A n) * mono 1 = 1 := by rw [← mono_add, neg_add_cancel, mono_zero]
  rw [dag_comb, comb, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    smul_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hX.1, hX.2, smul_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · module
  · module
  · module
  · match_scalars
    linear_combination (inv β * β + s) * hu

/-- Same on the other side: `X'† X' = (s + β β*)·1`. Same four blocks. -/
theorem dag_comb_mul {s : A n} {X : Matrix ι ι (A n)} (hX : Perf s X) (β : A n) :
    dag (comb X β) * comb X β = (s + β * inv β) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (A n)) := by
  have hu : (mono (-1) : A n) * mono 1 = 1 := by rw [← mono_add, neg_add_cancel, mono_zero]
  rw [dag_comb, comb, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    smul_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hX.1, hX.2, smul_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · match_scalars
    linear_combination (β * inv β) * hu
  · match_scalars
    linear_combination (-β) * hu
  · match_scalars
    linear_combination (-inv β) * hu
  · match_scalars
    linear_combination s * hu

/-! ### Coefficient matrices of the combined matrix -/

/-- At `g`, the coefficient matrix of `comb X β` is
`[[X_g, β_g·1], [-β_(rho g)·1, (X_(rho g))ᵀ]]`.

-/
theorem cm_comb (X : Matrix ι ι (A n)) (β : A n) (g : ZMod n) :
    cm (comb X β) g =
      fromBlocks (cm X g) (β.coeff g • (1 : Matrix ι ι ℤ))
        ((-(β.coeff (rho g))) • (1 : Matrix ι ι ℤ)) (cm X (rho g))ᵀ := by
  ext (i | i) (j | j)
  · rfl
  · change ((β • (1 : Matrix ι ι (A n))) i j).coeff g = (β.coeff g • (1 : Matrix ι ι ℤ)) i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  · change (((-(mono (-1) * inv β)) • (1 : Matrix ι ι (A n))) i j).coeff g =
      ((-(β.coeff (rho g))) • (1 : Matrix ι ι ℤ)) i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_mono_mul, coeff_inv]
      congr 2
      unfold rho
      ring
    · simp [Matrix.one_apply_ne h]
  · change (((mono (-1) : A n) • dag X) i j).coeff g = (X j i).coeff (rho g)
    rw [Matrix.smul_apply, smul_eq_mul, coeff_mono_mul]
    simp only [dag, Matrix.transpose_apply, Matrix.map_apply]
    rw [coeff_inv]
    congr 1
    unfold rho
    ring

/-- `diag(M, M'ᵀ)` is a signed permutation matrix if `M`, `M'` are.

-/
theorem isSP_fromBlocks_diag {M M' : Matrix ι ι ℤ} (hM : IsSP M) (hM' : IsSP M') :
    IsSP (fromBlocks M 0 0 M'ᵀ) := by
  unfold IsSP at *
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [hM, mul_eq_one_comm.mp hM', Matrix.fromBlocks_one]

/-- `[[0, b·1], [-b'·1, 0]]` is a signed permutation matrix if `b² = b'² = 1`.
 -/
theorem isSP_fromBlocks_anti {b b' : ℤ} (hb : b * b = 1) (hb' : b' * b' = 1) :
    IsSP (fromBlocks (0 : Matrix ι ι ℤ) (b • (1 : Matrix ι ι ℤ)) ((-b') • (1 : Matrix ι ι ℤ)) 0) := by
  unfold IsSP
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    zero_add, add_zero, neg_mul_neg, hb, hb', one_smul, smul_zero]

/-- If `X` is good on `S`, `β` is signed on `T`, `S` and `T` are disjoint and both
rho-symmetric, then `comb X β` is good on `S ∪ T`.

-/
theorem Good.comb_good {S T : Finset (ZMod n)} {X : Matrix ι ι (A n)} {β : A n}
    (hX : Good S X) (hβ : Sig T β) (hd : Disjoint S T) (hS : RhoSymm S) (hT : RhoSymm T) :
    Good (S ∪ T) (comb X β) := by
  have hβS : ∀ g ∈ S, β.coeff g = 0 := fun g hg => (hβ g).2 (Finset.disjoint_left.mp hd hg)
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [cm_comb]
    rcases Finset.mem_union.mp hg with hgS | hgT
    · have hr : rho g ∈ S := (hS g).mp hgS
      rw [hβS g hgS, hβS _ hr, zero_smul, neg_zero, zero_smul]
      exact isSP_fromBlocks_diag (hX.1 g hgS) (hX.1 _ hr)
    · have hr : rho g ∈ T := (hT g).mp hgT
      have hgS : g ∉ S := fun h => Finset.disjoint_left.mp hd h hgT
      have hrS : rho g ∉ S := fun h => Finset.disjoint_left.mp hd h hr
      rw [hX.2 g hgS, hX.2 _ hrS, Matrix.transpose_zero]
      exact isSP_fromBlocks_anti (hβ.coeff_mul_self hgT) (hβ.coeff_mul_self hr)
  · rw [cm_comb]
    have hgS : g ∉ S := fun h => hg (Finset.mem_union_left _ h)
    have hgT : g ∉ T := fun h => hg (Finset.mem_union_right _ h)
    have hrS : rho g ∉ S := fun h => hgS ((hS g).mpr h)
    have hrT : rho g ∉ T := fun h => hgT ((hT g).mpr h)
    rw [hX.2 g hgS, hX.2 _ hrS, (hβ g).2 hgT, (hβ _).2 hrT]
    simp [Matrix.fromBlocks_zero]

/-! ### Stages of the recursion -/

/-- Base: for `β` signed on `T`, the `1 × 1` matrix `(β)` is good on `T` and perfect with
constant `β β*`.
-/
theorem good_perf_base {T : Finset (ZMod n)} {β : A n} (hβ : Sig T β) :
    Good T (β • (1 : Matrix (Fin 1) (Fin 1) (A n))) ∧
      Perf (β * inv β) (β • (1 : Matrix (Fin 1) (Fin 1) (A n))) := by
  refine ⟨⟨fun g hg => ?_, fun g hg => ?_⟩, ?_, ?_⟩
  · unfold IsSP
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, cm, hβ.coeff_mul_self hg]
  · ext i j
    fin_cases i; fin_cases j
    simp [cm, (hβ g).2 hg]
  · rw [dag_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  · rw [dag_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm (inv β) β]

end

/-- `Stage S s d`: there is a `2^d × 2^d` matrix over `ℤ[ZMod n]` (on some index type
`ι : Type`), good on `S`, perfect with constant `s`, and `S` is rho-symmetric.


-/

def Stage {n : ℕ} (S : Finset (ZMod n)) (s : A n) (d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (X : Matrix ι ι (A n)),
    Fintype.card ι = 2 ^ d ∧ Good S X ∧ Perf s X ∧ RhoSymm S

/-- Step: add one signed `β` on a disjoint rho-symmetric `T`; the size doubles and the
constant grows by `β β*`.
-/
theorem Stage.step {n : ℕ} {S T : Finset (ZMod n)} {s β : A n} {d : ℕ}
    (h : Stage S s d) (hβ : Sig T β) (hd : Disjoint S T) (hT : RhoSymm T) :
    Stage (S ∪ T) (s + β * inv β) (d + 1) := by
  obtain ⟨ι, _, _, X, hc, hG, hP, hS⟩ := h
  refine ⟨ι ⊕ ι, inferInstance, inferInstance, comb X β, ?_, hG.comb_good hβ hd hS hT,
    ⟨comb_mul_dag hP β, dag_comb_mul hP β⟩, ?_⟩
  · rw [Fintype.card_sum, hc, pow_succ]
    ring
  · intro g
    simp only [Finset.mem_union, hS g, hT g]

/-- Base: one signed `β` on a rho-symmetric `T` gives a stage of size `2^0 = 1`.
 -/
theorem Stage.base {n : ℕ} {T : Finset (ZMod n)} {β : A n} (hβ : Sig T β) (hT : RhoSymm T) :
    Stage T (β * inv β) 0 := by
  exact ⟨Fin 1, inferInstance, inferInstance, β • 1, by simp, (good_perf_base hβ).1,
    (good_perf_base hβ).2, hT⟩

/-- Negative control (the minus sign in the lower-left block of `comb` is load-bearing):
with `X = (1)`, `β = 1` in `ℤ[ZMod 4]` and the minus dropped, `Y Y†` has top-right block `2T ≠ 0`,
so it is not `2·1`. -/
theorem comb_sign_needed :
    let Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (A 4) :=
      fromBlocks 1 1 ((mono (-1) : A 4) • 1) ((mono (-1) : A 4) • dag 1)
    Y * dag Y ≠ (2 : A 4) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (A 4)) := by
  intro Y h
  have h1 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [Y, Matrix.mul_apply, dag, Fintype.sum_sum_type, inv_mono] at h1
  have h2 := congrArg (fun x : A 4 => x.coeff 1) h1
  simp (config := {decide := true}) [coeff_mono] at h2

end Asym
end HC
