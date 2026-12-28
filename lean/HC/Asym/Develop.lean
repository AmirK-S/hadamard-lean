/-
From a perfect block matrix to a Hadamard matrix (Craigen 1995 Theorem 5 as restated in Du-Jiang Lemma 2).
Index order `ι × ZMod n`, block index second, as in Mathlib's `Matrix.blockDiagonal`.





    dev X (p, g) (q, k) = (X p q)_(k - g),     Hm X K = dev X · blockDiagonal (fun _ => K).

This file uses the transfer lemmas `HC.isHadamard_of_pm` and `HC.hasOrder_of_isHadamard`.







Depends on: HC.Asym.Combine.

-/
import HC.Asym.Combine
import HC.SkewGoethalsSeidel

open Matrix

namespace HC
namespace Asym

noncomputable
section

variable {n : ℕ} {ι : Type*}

/-- The development of `X : Matrix ι ι ℤ[ZMod n]` into an integer matrix on `ι × ZMod n`:
`dev X (p, g) (q, k) = (X p q)_(k - g)`. -/
def dev (X : Matrix ι ι (A n)) : Matrix (ι × ZMod n) (ι × ZMod n) ℤ :=
  fun a b => (X a.1 b.1).coeff (b.2 - a.2)

variable [NeZero n] [Fintype ι] [DecidableEq ι]

/-- `Hm X K = dev X · diag(K, ..., K)` (one copy of `K` per group element).
The product needs `Fintype (ι × ZMod n)`, hence `[NeZero n] [Fintype ι]`. -/
def Hm (X : Matrix ι ι (A n)) (K : Matrix ι ι ℤ) : Matrix (ι × ZMod n) (ι × ZMod n) ℤ :=
  dev X * Matrix.blockDiagonal (fun _ : ZMod n => K)

/-! ### The development of a perfect matrix is orthogonal -/



/-- `(dev X · (dev X)ᵀ)((p,g),(q,k)) = ((X X†) p q)_(k - g)`.


-/
theorem dev_mul_transpose_apply (X : Matrix ι ι (A n)) (p : ι) (g : ZMod n) (q : ι) (k : ZMod n) :
    (dev X * (dev X)ᵀ) (p, g) (q, k) = ((X * dag X) p q).coeff (k - g) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, dev, dag, Matrix.map_apply]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_mul_inv]
  exact Fintype.sum_equiv (Equiv.subRight g) _ _ (fun j => by
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right])

/-- If `X X† = c·1` (with `c` a natural number), then `dev X · (dev X)ᵀ = c·1` over `ℤ`.
 -/
theorem dev_mul_transpose {X : Matrix ι ι (A n)} {c : ℕ}
    (hX : X * dag X = ((c : ℕ) : A n) • (1 : Matrix ι ι (A n))) :
    dev X * (dev X)ᵀ = (c : ℤ) • (1 : Matrix (ι × ZMod n) (ι × ZMod n) ℤ) := by
  ext ⟨p, g⟩ ⟨q, k⟩
  rw [dev_mul_transpose_apply, hX]
  by_cases hpq : p = q
  · subst hpq
    by_cases hgk : g = k
    · subst hgk
      simp [coeff_natCast_apply, Matrix.one_apply]
    · have hkg : k - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgk)
      simp [coeff_natCast_apply, Matrix.one_apply, hkg, hgk]
  · simp [Matrix.one_apply, hpq]

/-! ### Signed permutation matrices over ℤ -/

/-- A sum of non-negative integers equal to `1` has one term `1` and all others `0`.
 -/
theorem exists_eq_one_of_sum_eq_one {f : ι → ℤ} (hf : ∀ q, 0 ≤ f q) (hs : ∑ q, f q = 1) :
    ∃ q₀, f q₀ = 1 ∧ ∀ q, q ≠ q₀ → f q = 0 := by
  classical
  have hex : ∃ q₀, f q₀ ≠ 0 := by
    by_contra hne
    push_neg at hne
    simp [hne] at hs
  obtain ⟨q₀, hq₀⟩ := hex
  have hs' := hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hs'
  have hpos : 1 ≤ f q₀ := by have := hf q₀; omega
  have hnn : 0 ≤ ∑ q ∈ Finset.univ.erase q₀, f q := Finset.sum_nonneg fun q _ => hf q
  have h1 : f q₀ = 1 := by linarith
  refine ⟨q₀, h1, fun q hq => ?_⟩
  have h0 : ∑ q ∈ Finset.univ.erase q₀, f q = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hf q)).mp h0 q
    (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)


/-- Each row of an integer `M` with `M Mᵀ = 1` has exactly one non-zero entry, and it
is `±1`.
-/
theorem IsSP.row {M : Matrix ι ι ℤ} (hM : IsSP M) (p : ι) :
    ∃ q₀, (M p q₀ = 1 ∨ M p q₀ = -1) ∧ ∀ q, q ≠ q₀ → M p q = 0 := by
  have hd : ∑ q, M p q * M p q = 1 := by
    have := congrFun (congrFun hM p) p
    simpa [Matrix.mul_apply] using this
  obtain ⟨q₀, h1, h0⟩ := exists_eq_one_of_sum_eq_one (fun q => mul_self_nonneg (M p q)) hd
  exact ⟨q₀, mul_self_eq_one_iff.mp h1, fun q hq => mul_self_eq_zero.mp (h0 q hq)⟩

/-- A signed permutation matrix times a `±1` matrix is a `±1` matrix.
 -/
theorem IsSP.mul_pm {M K : Matrix ι ι ℤ} (hM : IsSP M) (hK : ∀ p q, K p q = 1 ∨ K p q = -1)
    (p q : ι) : (M * K) p q = 1 ∨ (M * K) p q = -1 := by
  obtain ⟨q₀, h1, h0⟩ := hM.row p
  have hMK : (M * K) p q = M p q₀ * K q₀ q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
    · intro r _ hr
      rw [h0 r hr, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ q₀) h
  rw [hMK]
  rcases h1 with h | h <;> rcases hK q₀ q with h' | h' <;> rw [h, h'] <;> norm_num

/-! ### The final matrix -/

/-- `Hm X K ((p,g),(q,k)) = (cm X (k - g) · K) p q`.

-/
theorem Hm_apply (X : Matrix ι ι (A n)) (K : Matrix ι ι ℤ) (p : ι) (g : ZMod n) (q : ι) (k : ZMod n) :
    Hm X K (p, g) (q, k) = (cm X (k - g) * K) p q := by
  simp only [Hm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply', dev, cm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

/-- If `dev X (dev X)ᵀ = c·1` and `K Kᵀ = v·1`, then `Hm X K (Hm X K)ᵀ = (c v)·1`.


-/
theorem Hm_mul_transpose {X : Matrix ι ι (A n)} {K : Matrix ι ι ℤ} {c v : ℤ}
    (hD : dev X * (dev X)ᵀ = c • (1 : Matrix (ι × ZMod n) (ι × ZMod n) ℤ))
    (hK : K * Kᵀ = v • (1 : Matrix ι ι ℤ)) :
    Hm X K * (Hm X K)ᵀ = (c * v) • (1 : Matrix (ι × ZMod n) (ι × ZMod n) ℤ) := by
  have hB : Matrix.blockDiagonal (fun _ : ZMod n => K) * (Matrix.blockDiagonal (fun _ : ZMod n => K))ᵀ =
      v • (1 : Matrix (ι × ZMod n) (ι × ZMod n) ℤ) := by
    rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, hK]
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp only [Matrix.blockDiagonal_apply', Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Prod.mk.injEq, hab, hij] <;> simp
  unfold Hm
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.blockDiagonal _), hB,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hD, smul_smul, mul_comm]

/-- `perfect_to_hasOrder`: a `v × v` matrix `X` over `ℤ[ZMod n]` (`v > 0` a Hadamard order)
whose coefficient matrices are all signed permutation matrices and with `X X† = n·1` gives a Hadamard
matrix of order `n v`.





-/
theorem perfect_to_hasOrder {X : Matrix ι ι (A n)} {v : ℕ} (hcard : Fintype.card ι = v)
    (hv0 : 0 < v) (hv : HasOrder v) (hSP : ∀ g, IsSP (cm X g))
    (hX : X * dag X = ((n : ℕ) : A n) • (1 : Matrix ι ι (A n))) :
    HasOrder (n * v) := by
  obtain ⟨K0, hK0⟩ := hv
  obtain ⟨K, hK⟩ : ∃ K : Matrix ι ι ℤ, K.IsHadamard :=
    ⟨_, hK0.reindex (Fintype.equivFinOfCardEq hcard).symm (Fintype.equivFinOfCardEq hcard).symm⟩
  have hKpm : ∀ p q, K p q = 1 ∨ K p q = -1 := fun p q =>
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem p q)
  have hKK : K * Kᵀ = (v : ℤ) • (1 : Matrix ι ι ℤ) := by
    have := hK.mul_conjTranspose
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hcard] at this
  have hH := Hm_mul_transpose (dev_mul_transpose hX) hKK
  have hpm : ∀ a b, Hm X K a b = 1 ∨ Hm X K a b = -1 := by
    rintro ⟨p, g⟩ ⟨q, k⟩
    rw [Hm_apply]
    exact (hSP (k - g)).mul_pm hKpm p q
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ hv0)
  have hcardP : Fintype.card (ι × ZMod n) = n * v := by
    rw [Fintype.card_prod, ZMod.card, hcard, mul_comm]
  have hHad := isHadamard_of_pm (Hm X K) hpm (by rw [hH, hcardP]; push_cast; rfl)
  exact hasOrder_of_isHadamard hHad hcardP

end

end Asym
end HC
