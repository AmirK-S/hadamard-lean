/-
List polynomials and a lemma on them.


An integer list `e = [e₀, e₁, ...]` is read as the polynomial `e₀ + e₁ x + e₂ x² + ...`, evaluated in any commutative ring.
All functions here are structurally recursive, because the kernel runs `addL` and `acorr` in the data checks of
`HC.Asym5.Lengths`.

Depends on: Mathlib only.
-/
import Mathlib

namespace HC
namespace Asym5

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]

/-! ### Definitions -/

/-- Value at `u` of the polynomial with coefficient list `e`: `e₀ + e₁ u + e₂ u² + ...`.
The empty list gives `0`. -/
def evalL (u : R) : List ℤ → R
  | [] => 0
  | a :: as => (a : R) + u * evalL u as

/-- Entrywise sum of two integer lists; the tail of the longer one is kept. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

/-- Aperiodic autocorrelations of a list `e` of length `l`: the list `(c₀, ..., c_{l-1})` with
`c_s = ∑_{i < l - s} e_i e_{i+s}`. -/
def acorr : List ℤ → List ℤ
  | [] => []
  | a :: as => addL ((a * a) :: as.map (a * ·)) (acorr as)

/-- For a list `(c₀, c₁, ...)`: the element `c₀ + ∑_{s ≥ 1} c_s (u^s + v^s)`. -/
def symL (u v : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + u * evalL u cs + v * evalL v cs

/-! ### Additivity and scaling -/

/-- Evaluation is additive: the value of the entrywise sum is the sum of the values.
 -/
theorem evalL_addL (u : R) (as bs : List ℤ) : evalL u (addL as bs) = evalL u as + evalL u bs := by
  induction as generalizing bs with
  | nil => simp [addL, evalL]
  | cons a as ih =>
    cases bs with
    | nil => simp [addL, evalL]
    | cons b bs =>
      simp only [addL, evalL, ih]
      push_cast
      ring

/-- Multiplying every entry by the integer `a` multiplies the value by `a`.
 -/
theorem evalL_map_mul (u : R) (a : ℤ) (as : List ℤ) :
    evalL u (as.map (a * ·)) = (a : R) * evalL u as := by
  induction as with
  | nil => simp [evalL]
  | cons b as ih =>
    simp only [List.map_cons, evalL, ih]
    push_cast
    ring

/-- `symL` is additive in the list.
 -/
theorem symL_addL (u v : R) (as bs : List ℤ) : symL u v (addL as bs) = symL u v as + symL u v bs := by
  cases as with
  | nil => simp [addL, symL]
  | cons a as =>
    cases bs with
    | nil => simp [addL, symL]
    | cons b bs =>
      simp only [addL, symL, evalL_addL]
      push_cast
      ring

/-! ### Lemma 1 -/

/-- Lemma 1: `P_e(u) P_e(v) = c₀ + ∑_{s ≥ 1} c_s (u^s + v^s)` when `u v = 1`, where
`(c₀, c₁, ...)` is the list `acorr e` of the aperiodic autocorrelations of `e`.


-/
theorem evalL_mul_evalL {u v : R} (h : u * v = 1) (e : List ℤ) :
    evalL u e * evalL v e = symL u v (acorr e) := by
  induction e with
  | nil => simp [evalL, acorr, symL]
  | cons a as ih =>
    rw [acorr, symL_addL, ← ih]
    simp only [symL, evalL, evalL_map_mul]
    push_cast
    linear_combination (evalL u as * evalL v as) * h

/-! ### Lists that vanish after the first entry -/

/-- The zero list has value `0`.
 -/
theorem evalL_replicate_zero (u : R) (k : ℕ) : evalL u (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [evalL]
  | succ k ih => simp [List.replicate_succ, evalL, ih]

/-- If `c_s = 0` for every `s ≥ 1`, then `symL` is the constant `c₀`.
 -/
theorem symL_cons_replicate_zero (u v : R) (c : ℤ) (k : ℕ) :
    symL u v (c :: List.replicate k 0) = (c : R) := by
  simp only [symL, evalL_replicate_zero, mul_zero, add_zero]

/-! ### Ring homomorphisms, and the correlation identity for a pair of lists -/

/-- A ring homomorphism moves the evaluation point (the coefficients are integers).
 -/
theorem map_evalL (f : R →+* S) (u : R) (e : List ℤ) : f (evalL u e) = evalL (f u) e := by
  induction e with
  | nil => simp only [evalL, map_zero]
  | cons a as ih => simp only [evalL, map_add, map_mul, map_intCast, ih]

/-- If the autocorrelation lists of `E` and `F` add up to `(c, 0, ..., 0)` and `u v = 1`, then
`P_E(u) P_E(v) + P_F(u) P_F(v) = c`.
 -/
theorem corr_of_delta {u v : R} (h : u * v = 1) {E F : List ℤ} {c : ℤ} {k : ℕ}
    (hc : addL (acorr E) (acorr F) = c :: List.replicate k 0) :
    evalL u E * evalL v E + evalL u F * evalL v F = (c : R) := by
  rw [evalL_mul_evalL h, evalL_mul_evalL h, ← symL_addL, hc, symL_cons_replicate_zero]

/-! ### Non-vacuity and negative control (cheap checks of the definitions; the last one uses a lemma of this file) -/

/-- The value of `1 - x + x²` at `2` is `3`. -/
example : evalL (2 : ℤ) [1, -1, 1] = 3 := by
  first
  | decide +kernel
  | norm_num [evalL]

/-- Lists of different lengths: the tail of the longer one is kept, on either side. -/
example : addL [1, 2, 3] [10] = [11, 2, 3] ∧ addL [10] [1, 2, 3] = [11, 2, 3] := by decide +kernel

/-- Autocorrelations of `(1, 1, -1)`: `c₀ = 3`, `c₁ = 1 - 1 = 0`, `c₂ = -1`. -/
example : acorr [1, 1, -1] = [3, 0, -1] := by decide +kernel

/-- Negative control: without `u v = 1` the identity fails (`u = 2`, `v = 1`, `e = (0, 1)`: `2 ≠ 1`). -/
example : evalL (2 : ℤ) [0, 1] * evalL (1 : ℤ) [0, 1] ≠ symL (2 : ℤ) (1 : ℤ) (acorr [0, 1]) := by
  first
  | decide +kernel
  | norm_num [evalL, symL, acorr, addL]

/-- Non-vacuity, in `ℚ` with `u = 2`, `v = 1/2`: `3 · 3/2 + (-1) · 1/2 = 4`. -/
example : evalL (2 : ℚ) [1, 1] * evalL (1 / 2 : ℚ) [1, 1] + evalL (2 : ℚ) [1, -1] * evalL (1 / 2 : ℚ) [1, -1]
    = ((4 : ℤ) : ℚ) :=
  corr_of_delta (k := 1) (by norm_num) (by decide +kernel)

end Asym5
end HC
