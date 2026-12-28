/-
The four base matrices of order 16 (found by our own search), with a kernel-checked proof of every field of
`HC.Skew.Base`. Method: a matrix product entry is rewritten as an explicit sum of 16 products (`mul_eq`), then
each identity is evaluated entry by entry by the kernel (`decide +kernel`).
No `native_decide`.

-/
import HC.Attack.Skew.Defs

open Matrix

namespace HC.Skew.BaseData

/-- Matrix read from a table of rows. -/
def ofRows (T : List (List ℤ)) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => (T.getD i.val []).getD j.val 0

/-- Entry `(i, j)` of a product of order 16, as an explicit sum. -/
def dot (A B : Matrix (Fin 16) (Fin 16) ℤ) (i j : Fin 16) : ℤ :=
  (A i 0 * B 0 j + (A i 1 * B 1 j + (A i 2 * B 2 j + (A i 3 * B 3 j +
  (A i 4 * B 4 j + (A i 5 * B 5 j + (A i 6 * B 6 j + (A i 7 * B 7 j +
  (A i 8 * B 8 j + (A i 9 * B 9 j + (A i 10 * B 10 j + (A i 11 * B 11 j +
  (A i 12 * B 12 j + (A i 13 * B 13 j + (A i 14 * B 14 j + (A i 15 * B 15 j + 0))))))))))))))))

theorem mul_eq (A B : Matrix (Fin 16) (Fin 16) ℤ) (i j : Fin 16) : (A * B) i j = dot A B i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  rfl

theorem mul_eq_smul_one {A B : Matrix (Fin 16) (Fin 16) ℤ} {c : ℤ}
    (h : ∀ i j, dot A B i j = if i = j then c else 0) :
    A * B = c • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  ext i j
  rw [mul_eq, h, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

theorem mul_eq_mul {A B C D : Matrix (Fin 16) (Fin 16) ℤ}
    (h : ∀ i j, dot A B i j = dot C D i j) : A * B = C * D := by
  ext i j
  rw [mul_eq, mul_eq, h]

theorem mul_eq_neg_mul {A B C D : Matrix (Fin 16) (Fin 16) ℤ}
    (h : ∀ i j, dot A B i j = -dot C D i j) : A * B = -(C * D) := by
  ext i j
  rw [Matrix.neg_apply, mul_eq, mul_eq, h]

/-- Entry as a plain integer. -/
def ent (M : Matrix (Fin 16) (Fin 16) ℤ) (i j : Fin 16) : ℤ := M i j

/-- Boolean check over all pairs of indices. -/
def all16 (p : Fin 16 → Fin 16 → Bool) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j => p i j

theorem all16_spec {p : Fin 16 → Fin 16 → Bool} (h : all16 p = true) (i j : Fin 16) :
    p i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)

theorem pm_of {M : Matrix (Fin 16) (Fin 16) ℤ}
    (h : all16 (fun i j => ent M i j == 1 || ent M i j == -1) = true) (i j : Fin 16) :
    M i j = 1 ∨ M i j = -1 := by
  have h' := all16_spec h i j
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h'
  exact h'

theorem pm_off_diag_of {M : Matrix (Fin 16) (Fin 16) ℤ}
    (h : all16 (fun i j => i == j || (ent M i j == 1 || ent M i j == -1)) = true)
    (i j : Fin 16) (hij : i ≠ j) : M i j = 1 ∨ M i j = -1 := by
  have h' := all16_spec h i j
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h'
  exact h'.resolve_left hij

theorem symm_of {M : Matrix (Fin 16) (Fin 16) ℤ}
    (h : all16 (fun i j => ent M j i == ent M i j) = true) : Mᵀ = M := by
  ext i j
  exact eq_of_beq (all16_spec h i j)

/-- The table `U_ROWS`. -/
def U : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [-1, 0, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1],
  [-1, -1, 0, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1],
  [-1, 1, -1, 0, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1],
  [-1, -1, -1, -1, 0, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
  [-1, 1, -1, 1, -1, 0, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1],
  [-1, -1, 1, 1, -1, -1, 0, 1, 1, -1, -1, -1, -1, 1, 1, 1],
  [-1, 1, 1, -1, -1, 1, -1, 0, 1, -1, 1, -1, 1, -1, 1, -1],
  [-1, -1, -1, -1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1],
  [-1, -1, -1, 1, 1, -1, 1, 1, -1, 0, 1, -1, 1, -1, 1, -1],
  [-1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 1, 1, 1, -1, -1],
  [-1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 0, 1, -1, -1, 1],
  [-1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 0, 1, 1, 1],
  [-1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1],
  [-1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 0, 1],
  [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 0]]

/-- The table `P_ROWS`. -/
def P : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1],
  [1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1],
  [1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1],
  [-1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1],
  [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1],
  [1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1],
  [1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1],
  [-1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1],
  [1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1],
  [1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1],
  [-1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1],
  [1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1],
  [1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1],
  [-1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1],
  [1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1],
  [1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1]]

/-- The table `C_ROWS`. -/
def C : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1],
  [1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1],
  [1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1],
  [1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1],
  [-1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1],
  [-1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1],
  [1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1],
  [1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1],
  [-1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1],
  [1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1],
  [-1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
  [-1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1],
  [-1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1],
  [-1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1],
  [1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1],
  [-1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1]]

/-- The table `F_ROWS`. -/
def F : Matrix (Fin 16) (Fin 16) ℤ := ofRows [
  [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1],
  [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1],
  [-1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1],
  [1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1],
  [1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1],
  [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1],
  [-1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1],
  [-1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1],
  [-1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1],
  [-1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1],
  [1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1],
  [1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1],
  [1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1],
  [-1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1],
  [1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1],
  [-1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1]]

end HC.Skew.BaseData

namespace HC.Skew

open BaseData in
/-- The base matrices of order 16, with all their relations. -/
def base : Base where
  U := U
  P := P
  C := C
  F := F
  U_skew := Matrix.ext (show ∀ i j, U j i = -U i j by decide +kernel)
  U_diag := by decide +kernel
  U_pm := pm_off_diag_of (by decide +kernel)
  P_symm := symm_of (by decide +kernel)
  C_symm := symm_of (by decide +kernel)
  P_pm := pm_of (by decide +kernel)
  C_pm := pm_of (by decide +kernel)
  F_pm := pm_of (by decide +kernel)
  U_sq := mul_eq_smul_one (by decide +kernel)
  P_sq := mul_eq_smul_one (by decide +kernel)
  C_sq := mul_eq_smul_one (by decide +kernel)
  F_sq := by
    have h : ∀ i j, dot F F i j = 0 := by decide +kernel
    ext i j
    rw [mul_eq, h, Matrix.zero_apply]
  F_anti := by
    have h : ∀ i j, dot F Fᵀ i j + dot Fᵀ F i j = if i = j then 32 else 0 := by decide +kernel
    ext i j
    rw [Matrix.add_apply, mul_eq, mul_eq, h, Matrix.smul_apply, Matrix.one_apply]
    split <;> simp
  PC := mul_eq_mul (by decide +kernel)
  PF := mul_eq_mul (by decide +kernel)
  UP := mul_eq_neg_mul (by decide +kernel)
  UC := mul_eq_neg_mul (by decide +kernel)
  UF := mul_eq_neg_mul (by decide +kernel)
  CF := mul_eq_neg_mul (by decide +kernel)

end HC.Skew

/-- info: 'HC.Skew.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Skew.base
