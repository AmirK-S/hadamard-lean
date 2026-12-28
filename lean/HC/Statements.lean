/-



This file holds DEFINITIONS AND STATEMENTS ONLY: no `sorry`, no `axiom`.
Open problems are `def ... : Prop`, never `theorem`. A `theorem` appears in this project
only once its proof compiles.

Built on Mathlib's `Matrix.IsHadamard` (Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean),
which already proves the Kronecker (Sylvester) construction and `4 ∣ n`.
-/
import Mathlib

open Matrix

namespace HC

/-- Every entry of `A` is `1` or `-1`. -/
def PM {m n : Type*} (A : Matrix m n ℤ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- There is an integer Hadamard matrix of order `n`. -/
def HasOrder (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard

/-- The Hadamard conjecture (1893). -/
def Conjecture : Prop := ∀ k : ℕ, 0 < k → HasOrder (4 * k)

/-- There is a skew Hadamard matrix of order `n`: Hadamard with `H + Hᵀ = 2I`. -/
def HasSkewOrder (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ,
    H.IsHadamard ∧ H + Hᵀ = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- The skew Hadamard conjecture (Seberry). -/
def SkewConjecture : Prop := ∀ k : ℕ, 0 < k → HasSkewOrder (4 * k)

/-- There is an `m`-modular Hadamard matrix of order `n`: `±1` entries, `H Hᵀ ≡ n I (mod m)`. -/
def HasModularOrder (m n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, PM H ∧
    ∀ i j, (m : ℤ) ∣ (H * Hᵀ) i j - (if i = j then (n : ℤ) else 0)

/-- The `m`-modular Hadamard conjecture. -/
def ModularConjecture (m : ℕ) : Prop := ∀ k : ℕ, 0 < k → HasModularOrder m (4 * k)

/-- Bounded exponent: a Hadamard matrix of order `2^t q` for every odd `q`, every `t ≥ c`.
`BoundedExponent 2` is the Hadamard conjecture. -/
def BoundedExponent (c : ℕ) : Prop :=
  ∀ q t : ℕ, Odd q → c ≤ t → HasOrder (2 ^ t * q)

/-- There is an `r × n` partial Hadamard matrix: `±1` entries, pairwise orthogonal rows (Route D). -/
def HasPartial (r n : ℕ) : Prop :=
  ∃ M : Matrix (Fin r) (Fin n) ℤ,
    PM M ∧ M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)

/-- Periodic autocorrelation of `f : ZMod n → ℤ` at shift `s`. -/
def paf {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (s : ZMod n) : ℤ := ∑ x, f x * f (x + s)

/-- The Goethals–Seidel theorem, as a statement to prove:
four `±1` sequences on `ZMod n` whose autocorrelations sum to zero at every non-zero shift
give a Hadamard matrix of order `4n`. -/
def GoethalsSeidelStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ),
    (∀ x, a x = 1 ∨ a x = -1) → (∀ x, b x = 1 ∨ b x = -1) →
    (∀ x, c x = 1 ∨ c x = -1) → (∀ x, d x = 1 ∨ d x = -1) →
    (∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) →
    HasOrder (4 * n)

end HC
