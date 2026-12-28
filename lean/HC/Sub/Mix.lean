/-
The fibre matrix `F` (entries `±1` on the fibres `i + j = c`) and its outer block form.





The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Lift, HC.Reductions.
-/
import HC.Sub.Lift
import HC.Reductions

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section


/-- The fibre matrix: row `(c, x)`, column `(i, j)`, entry `W x i` if `i + j = c` and `0` otherwise. -/
def mixF (N : ℕ) {κ : Type*} [DecidableEq κ] [AddCommGroup κ] (W : Matrix κ κ ℤ) :
    Matrix (κ × κ) (κ × κ) (A N) :=
  fun r c => if c.1 + c.2 = r.1 then ((W r.2 c.1 : ℤ) : A N) else 0



/-- `F F† = |κ|` when `W Wᵀ = |κ|`.




-/
theorem mixF_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ] {W : Matrix κ κ ℤ}
    (hW : W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) :
    mixF N W * dag (mixF N W)
      = ((Fintype.card κ : ℕ) : A N) • (1 : Matrix (κ × κ) (κ × κ) (A N)) := by
  ext ⟨c, x⟩ ⟨c', x'⟩
  have key : ∀ i : κ, ∑ j : κ, mixF N W (c, x) (i, j) * dag (mixF N W) (i, j) (c', x')
      = if c = c' then ((W x i * W x' i : ℤ) : A N) else 0 := by
    intro i
    simp only [dag_apply, mixF, apply_ite inv, map_zero, inv_intCast]
    rw [Finset.sum_eq_single (c - i)]
    · rw [add_sub_cancel, ite_eq_left rfl]
      by_cases h : c = c'
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_mul]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (eq_sub_of_add_eq' h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e : ∑ i, W x i * W x' i = ((Fintype.card κ : ℕ) : ℤ) * (1 : Matrix κ κ ℤ) x x' := by
    have h := congrFun (congrFun hW x) x'
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => key i,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hc : c = c'
  · subst hc
    simp only [ite_true]
    rw [← Int.cast_sum, e, Int.cast_mul, Int.cast_natCast]
    by_cases hx : x = x'
    · subst hx
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Int.cast_one]
    · rw [Matrix.one_apply_ne hx, Matrix.one_apply_ne (fun h => hx (Prod.mk.inj h).2),
        Int.cast_zero]
  · simp only [ite_eq_right hc, Finset.sum_const_zero]
    rw [Matrix.one_apply_ne (fun h => hc (Prod.mk.inj h).1), mul_zero]

/-- Closed form of `F · tA U`.

-/
theorem mixF_mul_tA {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (U : Matrix κ κ (A N)) (c x p q : κ) :
    (mixF N W * tA U) (c, x) (p, q) = ((W x (c - q) : ℤ) : A N) * U (c - q) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mixF, tA_apply]
  rw [Finset.sum_eq_single (c - q)]
  · rw [Finset.sum_eq_single q]
    · rw [ite_eq_left (sub_add_cancel c q), ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = q
    · subst hj
      rw [ite_eq_right (fun h => hi (eq_sub_of_add_eq h)), zero_mul]
    · rw [ite_eq_right hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Closed form of `F · tB V`.

-/
theorem mixF_mul_tB {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (V : Matrix κ κ (A N)) (c x p q : κ) :
    (mixF N W * tB V) (c, x) (p, q) = ((W x p : ℤ) : A N) * V (c - p) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mixF, tB_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single (c - p)]
    · rw [ite_eq_left (add_sub_cancel p c), ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (eq_sub_of_add_eq' h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The outer factor `diag(F, F)`. -/
def diagF (N : ℕ) {κ : Type*} [DecidableEq κ] [AddCommGroup κ] (W : Matrix κ κ ℤ) :
    Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N) :=
  Matrix.fromBlocks (mixF N W) 0 0 (mixF N W)

/-- Gram identity of `diag(F, F)`.

-/
theorem diagF_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ] {W : Matrix κ κ ℤ}
    (hW : W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) :
    diagF N W * dag (diagF N W)
      = ((Fintype.card κ : ℕ) : A N) • (1 : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N)) := by
  rw [diagF, dag_fromBlocks, dag_zero, Matrix.fromBlocks_multiply, mixF_gram hW,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]

/-- On an index type of size `2 ^ e` there is a `±1` matrix `W` with `W Wᵀ = 2 ^ e` (a Sylvester
matrix, moved to `κ`).





-/
theorem exists_pm_orth (κ : Type) [Fintype κ] [DecidableEq κ] {e : ℕ} (hκ : Fintype.card κ = 2 ^ e) :
    ∃ W : Matrix κ κ ℤ, (∀ x i : κ, W x i = 1 ∨ W x i = -1) ∧
      W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ) := by
  obtain ⟨H, hH⟩ : HasOrder (2 ^ e) := by simpa using hasOrder_one.two_pow_mul e
  have hK := hH.reindex (Fintype.equivFinOfCardEq hκ).symm (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨_, fun x i => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem x i), ?_⟩
  have h := hK.mul_conjTranspose
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Negative control: the size hypothesis is needed. There is no such `W` of size
`3`.
 -/
example : ¬ ∃ W : Matrix (Fin 3) (Fin 3) ℤ, (∀ x i : Fin 3, W x i = 1 ∨ W x i = -1) ∧
    W * Wᵀ = (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  rintro ⟨W, hpm, hW⟩
  have h := congrFun (congrFun hW 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.smul_apply] at h
  rw [Matrix.one_apply_ne (by decide), smul_zero] at h
  rcases hpm 0 0 with a | a <;> rcases hpm 0 1 with b | b <;> rcases hpm 0 2 with c | c <;>
    rcases hpm 1 0 with d | d <;> rcases hpm 1 1 with e | e <;> rcases hpm 1 2 with f | f <;>
    rw [a, b, c, d, e, f] at h <;> norm_num at h

end

end Sub
end HC
