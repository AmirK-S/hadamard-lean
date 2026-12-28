/-
Paley I and Paley II. Written from the textbook construction, not from any other Lean repository.



No `sorry` in this file.

Notation: F finite field, q = |F| odd, χ = `quadraticChar F : MulChar F ℤ`, χ 0 = 0.
* Jacobsthal: for a ≠ 0, ∑_z χ(z) χ(z + a) = -1 (`jacobsthal`), hence
  ∑_y χ(y - x) χ(y - x') = q - 1 if x = x', -1 otherwise (`sum_chi_sub_mul`).
* Paley I (q ≡ 3 mod 4): on `Option F` (none = border),
    H none _ = 1,  H (some x) none = -1,  H (some x) (some y) = χ(y - x) + [x = y].
  χ(-1) = -1 makes the core skew, so H + Hᵀ = 2I and H Hᵀ = (q + 1) I.
* Paley II (q ≡ 1 mod 4): conference matrix C on `Option F`,
    C none none = 0,  C none (some y) = C (some y) none = 1,  C (some x) (some y) = χ(y - x),
  symmetric since χ(-1) = 1, C Cᵀ = q I, then H = C ⊗ K + I ⊗ L with K = [[1,1],[1,-1]],
  L = [[1,-1],[-1,-1]]: K Kᵀ = L Lᵀ = 2I, K Lᵀ + L Kᵀ = 0, so H Hᵀ = 2(q + 1) I.
-/
import HC.SkewGoethalsSeidel

open Matrix Finset
open scoped Kronecker

namespace HC

/-- Paley I: a finite field of order `q ≡ 3 (mod 4)` gives a skew Hadamard matrix of order `q + 1`. -/
def PaleyIStatement : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 4 = 3 → HasSkewOrder (Fintype.card F + 1)

/-- Paley II: a finite field of order `q ≡ 1 (mod 4)` gives a Hadamard matrix of order `2(q + 1)`. -/
def PaleyIIStatement : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 4 = 1 → HasOrder (2 * (Fintype.card F + 1))

namespace Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

/-! ### Facts about χ -/

theorem ringChar_ne_two (h : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have := FiniteField.even_card_iff_char_two.mp h2
  omega

theorem chi_neg (a : F) : χ (-a) = χ (-1) * χ a := by
  rw [← map_mul, neg_one_mul]

theorem chi_neg_one_of_three (h : Fintype.card F % 4 = 3) : χ (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two (Or.inr h))]
  exact ZMod.χ₄_nat_three_mod_four h

theorem chi_neg_one_of_one (h : Fintype.card F % 4 = 1) : χ (-1) = 1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two (Or.inl h))]
  exact ZMod.χ₄_nat_one_mod_four h

theorem chi_inv (z : F) : χ z⁻¹ = χ z := by
  by_cases hz : z = 0
  · simp [hz]
  · have h1 : χ z⁻¹ * χ z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    have h2 : χ z ^ 2 = 1 := quadraticChar_sq_one hz
    calc χ z⁻¹ = χ z⁻¹ * χ z ^ 2 := by rw [h2, mul_one]
      _ = (χ z⁻¹ * χ z) * χ z := by ring
      _ = χ z := by rw [h1, one_mul]

/-- `∑_y χ(y - x) = 0`. -/
theorem sum_chi_sub (hF : ringChar F ≠ 2) (x : F) : ∑ y : F, χ (y - x) = 0 :=
  (Fintype.sum_equiv (Equiv.subRight x) (fun y => χ (y - x)) (fun y => χ y) (fun _ => rfl)).trans
    (quadraticChar_sum_zero hF)

/-- **Jacobsthal.** For `a ≠ 0`, `∑_z χ(z) χ(z + a) = -1`. -/
theorem jacobsthal (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) :
    ∑ z : F, χ z * χ (z + a) = -1 := by
  -- for z ≠ 0: χ(z) χ(z + a) = χ(z⁻¹ (z + a)) = χ(1 + a z⁻¹); at z = 0 the left side is 0,
  -- the right side χ(1) = 1 (since 0⁻¹ = 0 in Lean), hence the correction term.
  have key : ∀ z : F, χ z * χ (z + a) = χ (1 + a * z⁻¹) - (if z = 0 then 1 else 0) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [quadraticChar_zero]
    · rw [if_neg hz, sub_zero, ← chi_inv z, ← map_mul]
      congr 1
      rw [mul_add, inv_mul_cancel₀ hz, mul_comm]
  have hbij : Function.Bijective (fun z : F => 1 + a * z⁻¹) := by
    refine Finite.injective_iff_bijective.mp ?_
    intro x y hxy
    -- hxy : (fun z => 1 + a * z⁻¹) x = (fun z => 1 + a * z⁻¹) y, equal up to beta to 1 + a x⁻¹ = 1 + a y⁻¹
    exact inv_injective (mul_left_cancel₀ ha (add_left_cancel hxy))
  rw [Finset.sum_congr rfl (fun z _ => key z), Finset.sum_sub_distrib,
    Fintype.sum_bijective _ hbij (fun z => χ (1 + a * z⁻¹)) (fun w => χ w) (fun _ => rfl),
    quadraticChar_sum_zero hF]
  simp

/-- Row inner products of the Jacobsthal matrix `Q x y = χ(y - x)`. -/
theorem sum_chi_sub_mul (hF : ringChar F ≠ 2) (x x' : F) :
    ∑ y : F, χ (y - x) * χ (y - x') = if x = x' then (Fintype.card F : ℤ) - 1 else -1 := by
  have shift : ∑ y : F, χ (y - x) * χ (y - x') = ∑ z : F, χ z * χ (z + (x - x')) :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => by
      simp only [Equiv.subRight_apply]
      rw [show y - x + (x - x') = y - x' by ring])
  rw [shift]
  split_ifs with h
  · subst h
    simp only [sub_self, add_zero]
    have sq1 : ∀ z : F, χ z * χ z = 1 - (if z = 0 then 1 else 0) := by
      intro z
      by_cases hz : z = 0
      · simp [hz, quadraticChar_zero]
      · rw [if_neg hz, sub_zero, ← sq, quadraticChar_sq_one hz]
    rw [Finset.sum_congr rfl (fun z _ => sq1 z), Finset.sum_sub_distrib]
    simp
  · exact jacobsthal hF _ (sub_ne_zero.mpr h)

/-- Sums against a Kronecker delta (used for both Paley matrices). -/
theorem sum_chi_mul_delta (x x' : F) : ∑ y : F, χ (y - x) * (if x' = y then 1 else 0) = χ (x' - x) := by
  simp [mul_ite, Finset.sum_ite_eq]

theorem sum_delta_mul_chi (x x' : F) : ∑ y : F, (if x = y then 1 else 0) * χ (y - x') = χ (x - x') := by
  simp [ite_mul, Finset.sum_ite_eq]

theorem sum_delta_mul_delta (x x' : F) :
    ∑ y : F, (if x = y then (1 : ℤ) else 0) * (if x' = y then 1 else 0) = if x = x' then 1 else 0 := by
  rcases eq_or_ne x x' with h | h
  · subst h; simp
  · simp [h, h.symm]

/-! ### Paley I -/

/-- Entries of the Paley I matrix; `none` is the border. -/
def pEntry : Option F → Option F → ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => χ (y - x) + if x = y then 1 else 0

/-- The Paley I matrix, indexed by `Option F`. -/
def paleyIMatrix : Matrix (Option F) (Option F) ℤ := fun i j => pEntry i j

theorem paleyI_pm (i j : Option F) : paleyIMatrix i j = 1 ∨ paleyIMatrix i j = -1 := by
  rcases i with _ | x <;> rcases j with _ | y
  · simp [paleyIMatrix, pEntry]
  · simp [paleyIMatrix, pEntry]
  · simp [paleyIMatrix, pEntry]
  · simp only [paleyIMatrix, pEntry]
    rcases eq_or_ne x y with h | h
    · subst h; left; simp [quadraticChar_zero]
    · rw [if_neg h, add_zero]; exact quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm h))

theorem paleyI_add_transpose (hq : Fintype.card F % 4 = 3) :
    paleyIMatrix + (paleyIMatrix : Matrix (Option F) (Option F) ℤ)ᵀ = (2 : ℤ) • 1 := by
  have hanti : ∀ u : F, χ (-u) = -χ u := fun u => by rw [chi_neg, chi_neg_one_of_three hq, neg_one_mul]
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [paleyIMatrix, pEntry, Matrix.one_apply]
  · simp [paleyIMatrix, pEntry, Matrix.one_apply]
  · simp [paleyIMatrix, pEntry, Matrix.one_apply]
  · simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, paleyIMatrix, pEntry]
    rw [← neg_sub y x, hanti]
    rcases eq_or_ne x y with h | h
    · subst h; simp [quadraticChar_zero] <;> ring
    · simp [h, h.symm] <;> ring

theorem paleyI_mul_transpose (hq : Fintype.card F % 4 = 3) :
    paleyIMatrix * (paleyIMatrix : Matrix (Option F) (Option F) ℤ)ᵀ
      = ((Fintype.card F + 1 : ℕ) : ℤ) • 1 := by
  have hF := ringChar_ne_two (F := F) (Or.inr hq)
  have hanti : ∀ u : F, χ (-u) = -χ u := fun u => by rw [chi_neg, chi_neg_one_of_three hq, neg_one_mul]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_option]
  rcases i with _ | x <;> rcases j with _ | x'
  · -- border · border: 1 + q
    simp only [paleyIMatrix, pEntry]
    simp <;> (try push_cast) <;> ring
  · -- border · row x': -1 + ∑ (χ(y - x') + δ) = -1 + 0 + 1
    simp only [paleyIMatrix, pEntry]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
    exact sum_chi_sub hF _
  · -- row x · border: same
    simp only [paleyIMatrix, pEntry]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
    exact sum_chi_sub hF _
  · -- row x · row x': 1 + (∑ χχ) + χ(x' - x) + χ(x - x') + δ
    simp only [paleyIMatrix, pEntry]
    have expand : ∀ y : F, (χ (y - x) + if x = y then 1 else 0) * (χ (y - x') + if x' = y then 1 else 0)
        = χ (y - x) * χ (y - x') + χ (y - x) * (if x' = y then 1 else 0)
          + (if x = y then 1 else 0) * χ (y - x') + (if x = y then (1 : ℤ) else 0) * (if x' = y then 1 else 0) :=
      fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => expand y)]
    simp only [Finset.sum_add_distrib, sum_chi_sub_mul hF, sum_chi_mul_delta, sum_delta_mul_chi,
      sum_delta_mul_delta]
    rcases eq_or_ne x x' with h | h
    · subst h; simp [quadraticChar_zero] <;> (try push_cast) <;> ring
    · rw [← neg_sub x' x, hanti]
      simp [h, (Option.some_injective F).ne h] <;> ring

end Paley

open Paley in
/-- **Paley I.** -/
theorem paleyI : PaleyIStatement := by
  intro F _ _ _ hq
  have hcard : Fintype.card (Option F) = Fintype.card F + 1 := Fintype.card_option
  refine hasSkewOrder_of_isHadamard (isHadamard_of_pm _ paleyI_pm ?_) (paleyI_add_transpose hq) hcard
  rw [hcard]; exact paleyI_mul_transpose hq

namespace Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

/-! ### Paley II -/

/-- Entries of the symmetric conference matrix. -/
def cEntry : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some x, some y => χ (y - x)

def conf : Matrix (Option F) (Option F) ℤ := fun i j => cEntry i j

theorem conf_diag (i : Option F) : conf i i = 0 := by
  rcases i with _ | x <;> simp [conf, cEntry, quadraticChar_zero]

theorem conf_pm {i j : Option F} (hij : i ≠ j) : conf i j = 1 ∨ conf i j = -1 := by
  rcases i with _ | x <;> rcases j with _ | y
  · exact absurd rfl hij
  · simp [conf, cEntry]
  · simp [conf, cEntry]
  · simp only [conf, cEntry]
    have hxy : x ≠ y := fun h => hij (by rw [h])
    exact quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hxy))

theorem conf_transpose (hq : Fintype.card F % 4 = 1) : (conf : Matrix (Option F) (Option F) ℤ)ᵀ = conf := by
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · rfl
  · rfl
  · rfl
  · simp only [Matrix.transpose_apply, conf, cEntry]
    rw [← neg_sub y x, chi_neg, chi_neg_one_of_one hq, one_mul]

theorem conf_mul_transpose (hF : ringChar F ≠ 2) :
    conf * (conf : Matrix (Option F) (Option F) ℤ)ᵀ = (Fintype.card F : ℤ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_option]
  rcases i with _ | x <;> rcases j with _ | x'
  · simp [conf, cEntry]
  · simp [conf, cEntry]
    exact sum_chi_sub hF _
  · simp [conf, cEntry]
    exact sum_chi_sub hF _
  · simp only [conf, cEntry]
    rw [sum_chi_sub_mul hF]
    rcases eq_or_ne x x' with h | h
    · subst h; simp
    · simp [h, (Option.some_injective F).ne h]

/-- `K = [[1, 1], [1, -1]]`, `L = [[1, -1], [-1, -1]]`. -/
def K2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
def L2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]

theorem K2_mul : K2 * K2ᵀ = (2 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K2, Matrix.mul_apply, Fin.sum_univ_two]

theorem L2_mul : L2 * L2ᵀ = (2 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L2, Matrix.mul_apply, Fin.sum_univ_two]

theorem KL_cancel : K2 * L2ᵀ + L2 * K2ᵀ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K2, L2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.vecHead,
      Matrix.vecTail]

/-- The Paley II matrix, indexed by `Option F × Fin 2`. -/
def paleyIIMatrix : Matrix (Option F × Fin 2) (Option F × Fin 2) ℤ := conf ⊗ₖ K2 + 1 ⊗ₖ L2

theorem kron_transpose {l m p r : Type*} (A : Matrix l m ℤ) (B : Matrix p r ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (kroneckerMap_transpose _ A B).symm

theorem paleyII_pm (p r : Option F × Fin 2) : paleyIIMatrix p r = 1 ∨ paleyIIMatrix p r = -1 := by
  obtain ⟨i, α⟩ := p; obtain ⟨j, β⟩ := r
  simp only [paleyIIMatrix, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [conf_diag, if_pos rfl, zero_mul, zero_add, one_mul]
    fin_cases α <;> fin_cases β <;> simp [L2]
  · rw [if_neg hij, zero_mul, add_zero]
    rcases conf_pm hij with h | h <;> rw [h] <;> fin_cases α <;> fin_cases β <;> simp [K2]

theorem paleyII_mul_transpose (hq : Fintype.card F % 4 = 1) :
    paleyIIMatrix * (paleyIIMatrix : Matrix (Option F × Fin 2) _ ℤ)ᵀ
      = ((2 * (Fintype.card F + 1) : ℕ) : ℤ) • 1 := by
  have hF := ringChar_ne_two (F := F) (Or.inl hq)
  have hCs := conf_transpose hq
  have hC : conf * conf = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    have := conf_mul_transpose hF; rwa [hCs] at this
  have expand : paleyIIMatrix * (paleyIIMatrix : Matrix (Option F × Fin 2) _ ℤ)ᵀ
      = (conf * conf) ⊗ₖ (K2 * K2ᵀ) + conf ⊗ₖ (K2 * L2ᵀ + L2 * K2ᵀ)
        + (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ (L2 * L2ᵀ) := by
    simp only [paleyIIMatrix, Matrix.transpose_add, kron_transpose, Matrix.transpose_one, hCs,
      add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.kronecker_add]
    abel
  rw [expand, hC, K2_mul, L2_mul, KL_cancel, Matrix.kronecker_zero, add_zero]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
    ← add_smul]
  congr 1
  all_goals (push_cast; ring)

end Paley

open Paley in
/-- **Paley II.** -/
theorem paleyII : PaleyIIStatement := by
  intro F _ _ _ hq
  have hcard : Fintype.card (Option F × Fin 2) = 2 * (Fintype.card F + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_comm]
  refine hasOrder_of_isHadamard (isHadamard_of_pm _ paleyII_pm ?_) hcard
  rw [hcard]; exact paleyII_mul_transpose hq

/-! ### Prime-power forms (what the literature states) -/

/-- Paley I for `q = p^k ≡ 3 (mod 4)`. -/
theorem paleyI_primePow (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) (hq : p ^ k % 4 = 3) :
    HasSkewOrder (p ^ k + 1) := by
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  have h := paleyI (GaloisField p k) (by rw [hc]; exact hq)
  rwa [hc] at h

/-- Paley II for `q = p^k ≡ 1 (mod 4)`. -/
theorem paleyII_primePow (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) (hq : p ^ k % 4 = 1) :
    HasOrder (2 * (p ^ k + 1)) := by
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  have h := paleyII (GaloisField p k) (by rw [hc]; exact hq)
  rwa [hc] at h

end HC
