/-
Skew exponent linear in the width, definitions only. This directory formalises a PUBLISHED construction:
Puniru, "Real Hadamard orders with a prescribed odd part", working paper v1.0, Part IV
(github.com/Puniru01/aim-026-hadamard, papers/prescribed-odd-part/paper.pdf, pp. 19-22). The mathematics is
Puniru's; the nilpotent matrices `U, P, C, F` of order 16 go back to H. Verma, arXiv:2612.27940.

Here: `Frame` (the paper's amicable pair, also satisfied by the auxiliary pairs `(Q, R)`), `Cell` (the array of
four disjoint operators of section 2, scaled to integers), `State` (section 3 after `d` of the bits are lifted).
-/
import HC.Attack.Skew.Stage
import HC.Sub.Witness

open Matrix

namespace HC.SkewLinear

open Asym (A Sig dag arc)
open Skew (cst)

/-- `S`, `W` is an amicable pair of order `n` in the sense of Part IV, p. 19: `1 + S` is a skew Hadamard matrix,
`W` a symmetric one, and `S W + W S = 0`. The order `n` is a parameter; the uses have `n = Fintype.card ι`. -/
structure Frame {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (S W : Matrix ι ι ℤ) : Prop where
  skew : Sᵀ = -S
  diag : ∀ p, S p p = 0
  pm : ∀ p q, p ≠ q → S p q = 1 ∨ S p q = -1
  sq : S * S = (-(n - 1) : ℤ) • (1 : Matrix ι ι ℤ)
  symm : Wᵀ = W
  wpm : ∀ p q, W p q = 1 ∨ W p q = -1
  wsq : W * W = (n : ℤ) • (1 : Matrix ι ι ℤ)
  anti : S * W = -(W * S)

/-- There is an amicable pair of order `n`. -/
def HasAmicableOrder (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S W : Matrix ι ι ℤ), Fintype.card ι = n ∧ Frame n S W

/-- Section 2 of Part IV, times 32: four integer matrices `M i j` with disjoint supports covering the square,
`M i j (M u v)ᵀ = δ_jv G i u`, `G 0 0 + G 1 1 = 1024`, and a pair `Q, R` with `Q M = -M Q`, `R M = M R`. -/
structure Cell (κ : Type) [Fintype κ] [DecidableEq κ] where
  M : Fin 2 → Fin 2 → Matrix κ κ ℤ
  G : Fin 2 → Fin 2 → Matrix κ κ ℤ
  Q : Matrix κ κ ℤ
  R : Matrix κ κ ℤ
  card : Fintype.card κ = 2048
  frame : Frame 2048 Q R
  cover : ∀ k l, ∃ i j, (M i j k l = 1 ∨ M i j k l = -1) ∧
    ∀ i' j', (i' ≠ i ∨ j' ≠ j) → M i' j' k l = 0
  gram : ∀ i j u v, M i j * (M u v)ᵀ = if j = v then G i u else 0
  tot : G 0 0 + G 1 1 = (1024 : ℤ) • (1 : Matrix κ κ ℤ)
  QM : ∀ i j, Q * M i j = -(M i j * Q)
  RM : ∀ i j, R * M i j = M i j * R

/-- Section 3 of Part IV after `d` steps, `r` bits remaining: blocks `X b b'` on an index type of size `2048 ^ d`,
with sign coefficients on `[0, l)`, block Gram matrix a scalar, and the two symmetries (7). -/
def State (v l d r : ℕ) [NeZero v] : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (Q R : Matrix μ μ ℤ) (X : β → β → Matrix μ μ (A v)),
    Fintype.card β = 2 ^ r ∧ Fintype.card μ = 2048 ^ d ∧ Frame (2048 ^ d) Q R ∧
    (∀ b c p q, Sig (arc l) (X b c p q)) ∧
    (∀ b b', ∑ c, X b c * dag (X b' c) =
      if b = b' then ((2048 ^ d * 2 ^ r * l : ℕ) : A v) • (1 : Matrix μ μ (A v)) else 0) ∧
    ∀ b c, cst v Q * X b c = -(X b c * cst v Q) ∧ cst v R * X b c = X b c * cst v R

end HC.SkewLinear
