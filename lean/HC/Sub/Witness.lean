/-
Witnesses and the family `KLen`.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.SigMore, HC.Sub.Dag.
-/
import HC.Sub.SigMore
import HC.Sub.Dag

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- `Wit l X`: every entry of `X` is `±1` on the arc `[0, l)` and `0` elsewhere, and
`X X† = (size * l) • 1`. -/
def Wit {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ℕ) (X : Matrix ι ι (A N)) : Prop :=
  (∀ p q : ι, Sig (arc l) (X p q)) ∧
    X * dag X = ((Fintype.card ι * l : ℕ) : A N) • (1 : Matrix ι ι (A N))



/-- `KLen e l`: in every `ℤ[ZMod N]` with `l ≤ N` (and `N ≥ 1`) there is a witness of length `l` on an
index set of size `2 ^ e`. -/
def KLen (e l : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N], l ≤ N →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (X : Matrix ι ι (A N)),
      Fintype.card ι = 2 ^ e ∧ Wit l X

/-- (L10) A witness can be moved along a bijection of index sets.


-/
theorem Wit.reindex {N l : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι ι (A N)} (f : ι ≃ κ) (h : Wit l X) : Wit l (X.submatrix f.symm f.symm) := by
  refine ⟨fun p q => h.1 _ _, ?_⟩
  rw [dag_submatrix, Matrix.submatrix_mul_equiv, h.2, ← Fintype.card_congr f]
  ext p q : 1
  simp [Matrix.one_apply]

/-- A member of the family has a witness on any index type of the right size.

-/
theorem KLen.exists_on {e l : ℕ} (h : KLen e l) (κ : Type) [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = 2 ^ e) (N : ℕ) [NeZero N] (hN : l ≤ N) :
    ∃ X : Matrix κ κ (A N), Wit l X := by
  obtain ⟨ι, _, _, X, hc, hX⟩ := h N hN
  exact ⟨_, Wit.reindex (Fintype.equivOfCardEq (hc.trans hκ.symm)) hX⟩

/-- Length `0` at every width: the zero matrix.

-/
theorem klen_zero (e : ℕ) : KLen e 0 := by
  intro N _ _
  refine ⟨Fin (2 ^ e), inferInstance, inferInstance, 0, Fintype.card_fin _, fun p q => ?_, ?_⟩
  · rw [arc_zero]
    exact sig_zero
  · rw [Nat.mul_zero, Nat.cast_zero, zero_smul, Matrix.zero_mul]

/-- Length `1` at width `1`: the matrix `(1)`.

-/
theorem klen_zero_one : KLen 0 1 := by
  intro N _ _
  refine ⟨Fin 1, inferInstance, inferInstance, 1, by simp, fun p q => ?_, ?_⟩
  · rw [Subsingleton.elim p q, Matrix.one_apply_eq, arc_one]
    exact sig_one
  · rw [dag_one, Matrix.mul_one, Fintype.card_fin, Nat.mul_one, Nat.cast_one, one_smul]

/-- (KW) Widening: `[[X, X], [X, -X]]` has the same length on the doubled index set.



-/
theorem Wit.widen {N l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι (A N)}
    (h : Wit l X) : Wit l (Matrix.fromBlocks X X X (-X)) := by
  refine ⟨?_, ?_⟩
  · rintro (p | p) (q | q)
    · exact h.1 p q
    · exact h.1 p q
    · exact h.1 p q
    · exact sig_neg (h.1 p q)
  · have hs : ((Fintype.card (ι ⊕ ι) * l : ℕ) : A N)
        = ((Fintype.card ι * l : ℕ) : A N) + ((Fintype.card ι * l : ℕ) : A N) := by
      rw [Fintype.card_sum, Nat.add_mul, Nat.cast_add]
    rw [dag_fromBlocks, dag_neg, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj, hs, add_smul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, h.2, add_neg_cancel, and_self]

/-- (KW) One more doubling of the width.
 -/
theorem KLen.succ {e l : ℕ} (h : KLen e l) : KLen (e + 1) l := by
  intro N _ hN
  obtain ⟨ι, _, _, X, hc, hX⟩ := h N hN
  refine ⟨ι ⊕ ι, inferInstance, inferInstance, _, ?_, hX.widen⟩
  rw [Fintype.card_sum, hc, pow_succ, mul_two]

/-- (CW) The family grows with the width exponent.
 -/
theorem KLen.of_le {e e' l : ℕ} (hee : e ≤ e') (h : KLen e l) : KLen e' l := by
  induction e', hee using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact ih.succ

/-- (C1) Length `1` at every width.
 -/
theorem klen_one (e : ℕ) : KLen e 1 := by
  exact KLen.of_le (Nat.zero_le e) klen_zero_one

/-- Negative control: width `1` cannot carry length `2`. So `KLen` is not always true.



-/
theorem not_klen_zero_two : ¬ KLen 0 2 := by
  intro h
  obtain ⟨X, hS, hG⟩ := h.exists_on (Fin 1) (by simp) 2 le_rfl
  have h0 := sig_coeff_pm (hS 0 0) (s := 0) (by norm_num)
  have h1 := sig_coeff_pm (hS 0 0) (s := 1) (by norm_num)
  have he := congrFun (congrFun hG 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, dag_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at he
  have hc := congrArg (fun x : A 2 => x.coeff 1) he
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [coeff_mul_inv, coeff_natCast_apply, hu, h10, reduceIte] at hc
  rw [Finset.sum_pair h10.symm, h01, sub_self] at hc
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hc <;> norm_num at hc

/-- Non-vacuity: a witness of length `1` and width `4` exists in every `ℤ[ZMod N]`, `N ≥ 1`.
 -/
example : KLen 2 1 := by
  exact klen_one 2

/-- The `2 × 2` matrix over `ℤ[ZMod 4]` with all entries `1 + T`. -/
def constMat : Matrix (Fin 2) (Fin 2) (A 4) := fun _ _ => 1 + mono (1 : ZMod 4)

/-- Its entries have the supports of a witness of length `2`.

-/
theorem constMat_sig : ∀ p q : Fin 2, Sig (arc 2) (constMat p q) := by
  intro p q
  have h1 : Sig (arc 1) (1 : A 4) := by
    rw [arc_one]
    exact sig_one
  have h := sig_join_add h1 h1 (by norm_num)
  rw [mul_one, Nat.cast_one] at h
  exact h

/-- Negative control: right supports and wrong Gram matrix is not a witness.


-/
theorem not_wit_constMat : ¬ Wit 2 constMat := by
  rintro ⟨-, hG⟩
  have he := congrFun (congrFun hG 0) 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.mul_apply, Fin.sum_univ_two, dag_apply, dag_apply, Matrix.smul_apply,
    Matrix.one_apply_ne h01, smul_zero] at he
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hc := congrArg (fun x : A 4 => x.coeff 0) he
  simp only [constMat, ← mono_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_inv,
    coeff_mono, sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  revert hc
  decide

end

end Sub
end HC
