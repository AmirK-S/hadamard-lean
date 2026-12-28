/-
The Williamson array.



Williamson: four symmetric ±1 sequences a, b, c, d on ZMod n (f(-x) = f(x)) with PAF sums 0 off zero.
Array (X = circulant x ↦ f(z - x); all four commute and are symmetric):
    [  A   B   C   D ]
    [ -B   A  -D   C ]
    [ -C   D   A  -B ]
    [ -D  -C   B   A ]
Note: at the level of `HasOrder (4 * n)` this already follows from the Goethals–Seidel theorem, which needs
no symmetry (`williamson_via_gs`, one line). The array theorem
`wMatrix_isHadamard` gives the matrix itself, and the template
for Williamson-type arrays over other groups. Block entry (I,J) at (x,z) is ±f(z - x) for every block,
so only form f1 of HC/GoethalsSeidel.lean is needed, plus `S_neg_of_symm` (symmetry makes S f g even).
-/
import HC.SkewGoethalsSeidel

open Matrix

namespace HC

/-- Williamson's theorem, as a statement. -/
def WilliamsonStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ),
    (∀ x, a x = 1 ∨ a x = -1) → (∀ x, b x = 1 ∨ b x = -1) →
    (∀ x, c x = 1 ∨ c x = -1) → (∀ x, d x = 1 ∨ d x = -1) →
    (∀ x, a (-x) = a x) → (∀ x, b (-x) = b x) → (∀ x, c (-x) = c x) → (∀ x, d (-x) = d x) →
    (∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) →
    HasOrder (4 * n)

/-- The statement follows from Goethals–Seidel without using symmetry. -/
theorem williamson_via_gs : WilliamsonStatement := by
  intro n _ a b c d ha hb hc hd _ _ _ _ h
  exact goethalsSeidel n a b c d ha hb hc hd h

namespace Williamson
open GS

variable {n : ℕ} [NeZero n]

/-- Entry of the Williamson array at block `(I, J)`, row `x`, column `z`. -/
def wEntry (a b c d : ZMod n → ℤ) : Fin 4 → Fin 4 → ZMod n → ZMod n → ℤ
  | 0, 0, x, z => a (z - x)
  | 0, 1, x, z => b (z - x)
  | 0, 2, x, z => c (z - x)
  | 0, 3, x, z => d (z - x)
  | 1, 0, x, z => -b (z - x)
  | 1, 1, x, z => a (z - x)
  | 1, 2, x, z => -d (z - x)
  | 1, 3, x, z => c (z - x)
  | 2, 0, x, z => -c (z - x)
  | 2, 1, x, z => d (z - x)
  | 2, 2, x, z => a (z - x)
  | 2, 3, x, z => -b (z - x)
  | 3, 0, x, z => -d (z - x)
  | 3, 1, x, z => -c (z - x)
  | 3, 2, x, z => b (z - x)
  | 3, 3, x, z => a (z - x)

/-- The Williamson matrix, indexed by `Fin 4 × ZMod n`. -/
def wMatrix (a b c d : ZMod n → ℤ) : Matrix (Fin 4 × ZMod n) (Fin 4 × ZMod n) ℤ :=
  fun p q => wEntry a b c d p.1 q.1 p.2 q.2

/-- For symmetric `f, g`, the cross-correlation `S f g` is even. -/
theorem S_neg_of_symm (f g : ZMod n → ℤ) (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (e : ZMod n) : S f g (-e) = S f g e :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun w => by
    simp only [Equiv.neg_apply]
    rw [hf w, show -w + e = -(w + -e) by ring, hg]

theorem wMatrix_mul_transpose (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (sa : ∀ x, a (-x) = a x) (sb : ∀ x, b (-x) = b x)
    (sc : ∀ x, c (-x) = c x) (sd : ∀ x, d (-x) = d x)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    wMatrix a b c d * (wMatrix a b c d)ᵀ = ((4 * n : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  have key : ∀ x y : ZMod n, paf a (x - y) + paf b (x - y) + paf c (x - y) + paf d (x - y) =
      if x = y then ((4 * n : ℕ) : ℤ) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, paf_zero a ha, paf_zero b hb, paf_zero c hc, paf_zero d hd, ↓reduceIte]
      push_cast; ring
    · simp only [hxy, ↓reduceIte]; exact h _ (sub_ne_zero.mpr hxy)
  ext ⟨I, x⟩ ⟨J, y⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, wMatrix, smul_eq_mul]
  fin_cases I <;> fin_cases J <;>
    simp only [wEntry, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, f1, Fin.reduceFinMk,
      Fin.isValue, true_and, mul_ite, mul_one, mul_zero, reduceCtorEq, false_and, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one] <;>
    (try simp only [S_self]) <;>
    (try simp only [S_swap b a, S_swap c a, S_swap d a, S_swap c b, S_swap d b, S_swap d c]) <;>
    (try simp only [S_neg_of_symm a b sa sb, S_neg_of_symm a c sa sc, S_neg_of_symm a d sa sd,
        S_neg_of_symm b c sb sc, S_neg_of_symm b d sb sd, S_neg_of_symm c d sc sd]) <;>
    (try simp only [Fin.isValue, Fin.reduceEq, eq_self_iff_true, false_and, true_and, ↓reduceIte]) <;>
    first
    | exact key x y
    | (rw [← key x y]; ring)
    | ring
    | ring_nf

theorem wMatrix_isHadamard (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (sa : ∀ x, a (-x) = a x) (sb : ∀ x, b (-x) = b x)
    (sc : ∀ x, c (-x) = c x) (sd : ∀ x, d (-x) = d x)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    (wMatrix a b c d).IsHadamard := by
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by simp [ZMod.card]
  refine isHadamard_of_pm _ (fun i j => ?_) ?_
  · obtain ⟨I, x⟩ := i; obtain ⟨J, z⟩ := j
    fin_cases I <;> fin_cases J <;> simp only [wMatrix, wEntry] <;>
      first
      | exact ha _ | exact hb _ | exact hc _ | exact hd _
      | exact pm_neg (hb _) | exact pm_neg (hc _) | exact pm_neg (hd _)
  · rw [wMatrix_mul_transpose a b c d ha hb hc hd sa sb sc sd h, hcard]

end Williamson

open Williamson in
/-- **Williamson**, through the array itself. -/
theorem williamson : WilliamsonStatement := by
  intro n _ a b c d ha hb hc hd sa sb sc sd h
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by simp [ZMod.card]
  exact hasOrder_of_isHadamard (wMatrix_isHadamard a b c d ha hb hc hd sa sb sc sd h) hcard

end HC
