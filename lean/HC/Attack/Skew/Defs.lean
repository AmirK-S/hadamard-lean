/-
Definitions only. The four base matrices of order 16 and their relations.
The matrices themselves are in `Base.lean` (found by our own search); the algebra that uses them is in
`Stage.lean`. Source of the idea: H. Verma, arXiv:2612.27940 (Lemma 3.1).
-/
import HC.Statements

open Matrix

namespace HC.Skew

/-- Four integer matrices of order 16: `1 + U` skew of sign type, `P`, `C` symmetric sign matrices,
`F` a sign matrix with `F * F = 0`, and the relations used by the stage step. -/
structure Base where
  U : Matrix (Fin 16) (Fin 16) ℤ
  P : Matrix (Fin 16) (Fin 16) ℤ
  C : Matrix (Fin 16) (Fin 16) ℤ
  F : Matrix (Fin 16) (Fin 16) ℤ
  U_skew : Uᵀ = -U
  U_diag : ∀ i, U i i = 0
  U_pm : ∀ i j, i ≠ j → U i j = 1 ∨ U i j = -1
  P_symm : Pᵀ = P
  C_symm : Cᵀ = C
  P_pm : ∀ i j, P i j = 1 ∨ P i j = -1
  C_pm : ∀ i j, C i j = 1 ∨ C i j = -1
  F_pm : ∀ i j, F i j = 1 ∨ F i j = -1
  U_sq : U * U = (-15 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)
  P_sq : P * P = (16 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)
  C_sq : C * C = (16 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)
  F_sq : F * F = 0
  F_anti : F * Fᵀ + Fᵀ * F = (32 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)
  PC : P * C = C * P
  PF : P * F = F * P
  UP : U * P = -(P * U)
  UC : U * C = -(C * U)
  UF : U * F = -(F * U)
  CF : C * F = -(F * C)

end HC.Skew
