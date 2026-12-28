/-
Layer B: the bound of Theorem 1 (with the general version for (G, U)), its Z_7 and Z_3 examples, Corollary 1.
Replaces the odd-only statement `HC.Obstruction.no_invariant_quadruple` by the bound for every h.

Type trap handled here: a trivial group `G` (n = 1) makes every `U` semiregular and every quadruple
of constants a GS quadruple, so Theorem 1 needs `1 < |G|`.





-/
import HC.Obst2.RowSum

open Finset

namespace HC
namespace Obst2

/-! ### The integer core -/

/-- With `e = ±1`, the term `h s² + 2 e s` only depends on `r = e s`. -/
theorem term_eq {h e s : ℤ} (he : e = 1 ∨ e = -1) :
    h * s ^ 2 + 2 * e * s = h * (e * s) ^ 2 + 2 * (e * s) := by
  rcases he with rfl | rfl <;> ring

/-- With `e = ±1`, `(e + h s)² = (1 + h e s)²`. -/
theorem rowSq_eq {h e s : ℤ} (he : e = 1 ∨ e = -1) :
    (e + h * s) ^ 2 = (1 + h * (e * s)) ^ 2 := by
  rcases he with rfl | rfl <;> ring

theorem emod_sign_mul {e s : ℤ} (he : e = 1 ∨ e = -1) : (e * s) % 2 = s % 2 := by
  rcases he with rfl | rfl <;> omega

/-- `m` even: a term with `r = 2k` is `4 k (h k + 1)`, and `k (h k + 1)` is `0` or at least `h - 1`. -/
theorem even_term {h : ℤ} (hh : 1 ≤ h) (k : ℤ) : k = 0 ∨ h - 1 ≤ k * (h * k + 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right
    have h1 : 0 ≤ (-1 - k) := by omega
    have h2 : 0 ≤ h * (1 - k) - 1 := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  · exact Or.inl hk
  · right
    have h1 : 0 ≤ k - 1 := by omega
    have h2 : 0 ≤ h * (k + 1) + 1 := by nlinarith
    nlinarith [mul_nonneg h1 h2]

/-- `m` odd: `h r² + 2 r - (h - 2)` is `0` at `r = -1`, `4` at `r = 1`, larger at other odd `r`. -/
theorem odd_term {h : ℤ} (hh : 2 ≤ h) {r : ℤ} (hr : r % 2 = 1) :
    r = -1 ∨ r = 1 ∨ h + 3 ≤ h * r ^ 2 + 2 * r := by
  have hc : r = -1 ∨ r = 1 ∨ 3 ≤ r ∨ r ≤ -3 := by omega
  rcases hc with hr | hr | hr | hr
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · right; right
    have : 9 ≤ r ^ 2 := by nlinarith
    nlinarith
  · right; right
    have h1 : 0 ≤ (-3 - r) := by omega
    have h2 : 0 ≤ h * (3 - r) - 2 := by nlinarith
    nlinarith [mul_nonneg h1 h2]

/-- Four terms, each `0` or at least `T > 0`, with sum `T`: one is `T`, the others are `0`. -/
theorem single_term {t : Fin 4 → ℤ} {T : ℤ} (hT : 0 < T) (ht : ∀ i, t i = 0 ∨ T ≤ t i)
    (hsum : ∑ i, t i = T) : ∃ i, t i = T ∧ ∀ j, j ≠ i → t j = 0 := by
  have h0 : ∀ i, 0 ≤ t i := fun i => by rcases ht i with h | h <;> omega
  have hex : ∃ i, t i ≠ 0 := by
    by_contra hne
    push Not at hne
    rw [Finset.sum_eq_zero fun i _ => hne i] at hsum
    omega
  obtain ⟨i, hi⟩ := hex
  have hiT : T ≤ t i := (ht i).resolve_left hi
  have hs := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
  have hr0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, t j := Finset.sum_nonneg fun j _ => h0 j
  have hr : ∑ j ∈ Finset.univ.erase i, t j = 0 := by omega
  refine ⟨i, by omega, fun j hj => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).mp hr j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- "Up to order": move the special index to `0`. -/
theorem exists_perm_of_single {P Q : Fin 4 → Prop} (i : Fin 4) (hP : P i)
    (hQ : ∀ j, j ≠ i → Q j) : ∃ σ : Equiv.Perm (Fin 4), P (σ 0) ∧ ∀ j, j ≠ 0 → Q (σ j) := by
  refine ⟨Equiv.swap 0 i, by rwa [Equiv.swap_apply_left], fun j hj => hQ _ fun h => hj ?_⟩
  rw [← Equiv.swap_apply_left (0 : Fin 4) i] at h
  exact (Equiv.swap 0 i).injective h

/-- (proof of Theorem 1, arithmetic part) `h ≥ 1`, `m ≥ 1`, `h m` even, signs `e i = ±1`,
`s i ≡ m (mod 2)`, `∑ (h sᵢ² + 2 eᵢ sᵢ) = 4m` imply `m ≥ h - 1`.
 -/
theorem four_terms_bound {h m : ℤ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hpar : Even (h * m))
    (e s : Fin 4 → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (hs : ∀ i, s i ≡ m [ZMOD 2])
    (hsum : ∑ i, (h * s i ^ 2 + 2 * e i * s i) = 4 * m) : h - 1 ≤ m := by
  have hs' : ∀ i, (e i * s i) % 2 = m % 2 := fun i => (emod_sign_mul (he i)).trans (hs i)
  rw [Finset.sum_congr rfl fun i _ => term_eq (he i)] at hsum
  generalize hr : (fun i => e i * s i) = r at *
  have hr' : ∀ i, e i * s i = r i := fun i => congrFun hr i
  simp only [hr'] at hs' hsum
  rcases Int.emod_two_eq_zero_or_one m with hm2 | hm2
  · have hk : ∀ i, ∃ k, r i = 2 * k := fun i => ⟨r i / 2, by have := hs' i; omega⟩
    choose k hk using hk
    have hsk : ∑ i, k i * (h * k i + 1) = m := by
      have : 4 * ∑ i, k i * (h * k i + 1) = 4 * m := by
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hk i]; ring
      omega
    by_contra hlt
    have hall : ∀ i, 0 ≤ k i * (h * k i + 1) := fun i => by
      rcases even_term hh (k i) with h0 | h0
      · simp [h0]
      · omega
    have hz : ∀ i, k i * (h * k i + 1) = 0 := fun i => by
      rcases even_term hh (k i) with h0 | h0
      · simp [h0]
      · have := Finset.single_le_sum (fun j _ => hall j) (Finset.mem_univ i)
        omega
    rw [Finset.sum_eq_zero fun i _ => hz i] at hsk
    omega
  · have hh2 : h % 2 = 0 := by
      rcases Int.even_mul.mp hpar with h1 | h1
      · exact Int.even_iff.mp h1
      · have := Int.even_iff.mp h1; omega
    have hlow : ∀ i, h - 2 ≤ h * r i ^ 2 + 2 * r i := fun i => by
      rcases odd_term (h := h) (by omega) ((hs' i).trans hm2) with h1 | h1 | h1
      · rw [h1]; linarith
      · rw [h1]; linarith
      · linarith
    rw [Fin.sum_univ_four] at hsum
    have := hlow 0; have := hlow 1; have := hlow 2; have := hlow 3
    omega

/-- Equality, `h` odd, `h > 1`, `m = h - 1`: one row sum `eᵢ + h sᵢ` is `±(2h - 1)`,
the other three are `±1`. Stated on squares ("up to sign"), up to a permutation ("up to order"). -/
theorem four_terms_eq_odd {h : ℤ} (hh : 1 < h) (hodd : Odd h)
    (e s : Fin 4 → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (hs : ∀ i, s i ≡ h - 1 [ZMOD 2])
    (hsum : ∑ i, (h * s i ^ 2 + 2 * e i * s i) = 4 * (h - 1)) :
    ∃ σ : Equiv.Perm (Fin 4), (e (σ 0) + h * s (σ 0)) ^ 2 = (2 * h - 1) ^ 2 ∧
      ∀ j, j ≠ 0 → (e (σ j) + h * s (σ j)) ^ 2 = 1 := by
  have hs' : ∀ i, (e i * s i) % 2 = 0 := fun i => by
    have h1 := (emod_sign_mul (s := s i) (he i)).trans (hs i)
    have h2 := Int.odd_iff.mp hodd
    omega
  have hk : ∀ i, ∃ k, e i * s i = 2 * k := fun i => ⟨e i * s i / 2, by have := hs' i; omega⟩
  choose k hk using hk
  have hsk : ∑ i, k i * (h * k i + 1) = h - 1 := by
    have : 4 * ∑ i, k i * (h * k i + 1) = 4 * (h - 1) := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [term_eq (he i), hk i]; ring
    omega
  obtain ⟨i, hi, hj⟩ := single_term (by omega) (fun i => by
    rcases even_term hh.le (k i) with h0 | h0
    · left; simp [h0]
    · exact Or.inr h0) hsk
  have hki : k i = -1 := by
    have hf : (k i + 1) * (h * (k i - 1) + 1) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp hf with h1 | h1
    · omega
    · exfalso
      rcases le_or_gt (k i) 0 with h2 | h2 <;> nlinarith
  have hkj : ∀ j, j ≠ i → k j = 0 := fun j hji => by
    rcases even_term hh.le (k j) with h0 | h0
    · exact h0
    · have := hj j hji; omega
  refine exists_perm_of_single (P := fun i => (e i + h * s i) ^ 2 = (2 * h - 1) ^ 2)
    (Q := fun j => (e j + h * s j) ^ 2 = 1) i ?_ fun j hji => ?_
  · simp only [rowSq_eq (he i), hk i, hki]; ring
  · simp only [rowSq_eq (he j), hk j, hkj j hji]; ring

/-- Equality, `h` even, `h ≥ 2`, `m = h - 1`: one row sum is `±(h + 1)`, three are
`±(h - 1)`. -/
theorem four_terms_eq_even {h : ℤ} (hh : 2 ≤ h) (hev : Even h)
    (e s : Fin 4 → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (hs : ∀ i, s i ≡ h - 1 [ZMOD 2])
    (hsum : ∑ i, (h * s i ^ 2 + 2 * e i * s i) = 4 * (h - 1)) :
    ∃ σ : Equiv.Perm (Fin 4), (e (σ 0) + h * s (σ 0)) ^ 2 = (h + 1) ^ 2 ∧
      ∀ j, j ≠ 0 → (e (σ j) + h * s (σ j)) ^ 2 = (h - 1) ^ 2 := by
  have hs' : ∀ i, (e i * s i) % 2 = 1 := fun i => by
    have h1 := (emod_sign_mul (s := s i) (he i)).trans (hs i)
    have h2 := Int.even_iff.mp hev
    omega
  have hsk : ∑ i, (h * (e i * s i) ^ 2 + 2 * (e i * s i) - (h - 2)) = 4 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_congr rfl fun i _ => term_eq (he i), hsum]
    simp; ring
  obtain ⟨i, hi, hj⟩ := single_term (by norm_num) (fun i => by
    rcases odd_term hh (hs' i) with h0 | h0 | h0
    · left; rw [h0]; ring
    · right; rw [h0]; linarith
    · right; linarith) hsk
  have hri : e i * s i = 1 := by
    rcases odd_term hh (hs' i) with h0 | h0 | h0
    · rw [h0] at hi; exfalso; linarith
    · exact h0
    · exfalso; linarith
  have hrj : ∀ j, j ≠ i → e j * s j = -1 := fun j hji => by
    have := hj j hji
    rcases odd_term hh (hs' j) with h0 | h0 | h0
    · exact h0
    · rw [h0] at this; exfalso; linarith
    · exfalso; linarith
  refine exists_perm_of_single (P := fun i => (e i + h * s i) ^ 2 = (h + 1) ^ 2)
    (Q := fun j => (e j + h * s j) ^ 2 = (h - 1) ^ 2) i ?_ fun j hji => ?_
  · simp only [rowSq_eq (he i), hri]; ring
  · simp only [rowSq_eq (he j), hrj j hji]; ring

/-! ### Theorem 1 over a finite abelian group of odd order (Theorem C) -/

section general

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {U : Type*} [Group U] [Finite U] [DistribMulAction U G]

/-- `G` of odd order `n = h m + 1`, `U` semiregular of order `h`, a GS quadruple with
all four blocks `U`-invariant. There are integers `sᵢ ≡ m (mod 2)` with `aᵢ = eᵢ + h sᵢ`
(`eᵢ = fᵢ(0)`) and `∑ (h sᵢ² + 2 eᵢ sᵢ) = 4m`.
 -/
theorem hc_eq_one (hodd : Odd (Fintype.card G)) (hsr : Semiregular U G) {m : ℕ}
    (hm : Fintype.card G = Nat.card U * m + 1)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i, IsInv U (f i)) :
    ∃ s : Fin 4 → ℤ, (∀ i, s i ≡ m [ZMOD 2]) ∧ (∀ i, rs (f i) = f i 0 + Nat.card U * s i) ∧
      ∑ i, ((Nat.card U : ℤ) * s i ^ 2 + 2 * f i 0 * s i) = 4 * (m : ℤ) := by
  choose s hs1 _ hs3 using fun i => rowSum_inv hsr hm (hf.1 i) (hinv i)
  refine ⟨s, hs3, hs1, ?_⟩
  have hU : (Nat.card U : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h4 := sum_sq_rs hf
  have he : ∀ i, f i 0 ^ 2 = 1 := fun i => by rcases hf.1 i 0 with h | h <;> rw [h] <;> norm_num
  apply mul_left_cancel₀ hU
  have hterm : ∀ i, rs (f i) ^ 2 =
      1 + (Nat.card U : ℤ) * ((Nat.card U : ℤ) * s i ^ 2 + 2 * f i 0 * s i) := fun i => by
    rw [hs1 i]; linear_combination he i
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum, hm] at h4
  push_cast at h4
  simp at h4
  linarith

omit [AddCommGroup G] [Group U] [Finite U] [DistribMulAction U G] in
/-- `n = h m + 1` odd: `h m` is even. -/
theorem even_card_mul (hodd : Odd (Fintype.card G)) {m : ℕ}
    (hm : Fintype.card G = Nat.card U * m + 1) : Even ((Nat.card U : ℤ) * m) := by
  rw [hm] at hodd
  have h : Even (Nat.card U * m) := by
    rcases Nat.even_or_odd (Nat.card U * m) with h | h
    · exact h
    · exact absurd hodd (Nat.not_odd_iff_even.mpr h.add_one)
  exact_mod_cast h

/-- Same setting, `|G| > 1`: `n ≥ h² - h + 1`.
 -/
theorem hc_bound (hodd : Odd (Fintype.card G)) (hn : 1 < Fintype.card G) (hsr : Semiregular U G)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i, IsInv U (f i)) :
    (Nat.card U : ℤ) ^ 2 - Nat.card U + 1 ≤ Fintype.card G := by
  obtain ⟨m, hm⟩ := card_eq_mul_add_one hsr
  obtain ⟨s, hs, -, hsum⟩ := hc_eq_one hodd hsr hm hf hinv
  have hU : (1 : ℤ) ≤ Nat.card U := by exact_mod_cast (Nat.card_pos : 0 < Nat.card U)
  have hm1 : (1 : ℤ) ≤ m := by
    have : m ≠ 0 := by rintro rfl; omega
    omega
  have hb := four_terms_bound hU hm1 (even_card_mul hodd hm) (fun i => f i 0) s
    (fun i => hf.1 i 0) hs hsum
  rw [hm]
  push_cast
  nlinarith

omit [AddCommGroup G] [DistribMulAction U G] in
/-- Equality `n = h² - h + 1` means `m = h - 1`. -/
theorem quot_eq_of_card_eq {m : ℕ} (hm : Fintype.card G = Nat.card U * m + 1)
    (heq : (Fintype.card G : ℤ) = (Nat.card U : ℤ) ^ 2 - Nat.card U + 1) :
    (m : ℤ) = Nat.card U - 1 := by
  have hU : (Nat.card U : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply mul_left_cancel₀ hU
  rw [hm] at heq
  push_cast at heq
  linarith

/-- If moreover `n = h² - h + 1` and `h` is odd, the row sums are, up to sign
and order, `(2h - 1, 1, 1, 1)`. (`h = 1` is excluded by `1 < n`.) -/
theorem hc_eq_case_odd (hodd : Odd (Fintype.card G)) (hn : 1 < Fintype.card G)
    (hsr : Semiregular U G) (hh : Odd (Nat.card U))
    (heq : (Fintype.card G : ℤ) = (Nat.card U : ℤ) ^ 2 - Nat.card U + 1)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i, IsInv U (f i)) :
    ∃ σ : Equiv.Perm (Fin 4), rs (f (σ 0)) ^ 2 = (2 * (Nat.card U : ℤ) - 1) ^ 2 ∧
      ∀ j, j ≠ 0 → rs (f (σ j)) ^ 2 = 1 := by
  obtain ⟨m, hm⟩ := card_eq_mul_add_one hsr
  obtain ⟨s, hs, hrs, hsum⟩ := hc_eq_one hodd hsr hm hf hinv
  have hmh := quot_eq_of_card_eq hm heq
  have hU : (1 : ℤ) < Nat.card U := by
    have h0 : 0 < Nat.card U := Nat.card_pos
    have h1 : Nat.card U ≠ 1 := by
      intro h1
      rw [h1] at heq
      norm_num at heq
      omega
    omega
  simp only [hmh] at hs hsum
  simp only [hrs]
  exact four_terms_eq_odd hU (by exact_mod_cast hh) (fun i => f i 0) s (fun i => hf.1 i 0) hs hsum

/-- If `n = h² - h + 1` and `h` is even, the row sums are, up to sign and
order, `(h + 1, h - 1, h - 1, h - 1)`. -/
theorem hc_eq_case_even (hodd : Odd (Fintype.card G)) (hsr : Semiregular U G)
    (hh : Even (Nat.card U))
    (heq : (Fintype.card G : ℤ) = (Nat.card U : ℤ) ^ 2 - Nat.card U + 1)
    {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) (hinv : ∀ i, IsInv U (f i)) :
    ∃ σ : Equiv.Perm (Fin 4), rs (f (σ 0)) ^ 2 = ((Nat.card U : ℤ) + 1) ^ 2 ∧
      ∀ j, j ≠ 0 → rs (f (σ j)) ^ 2 = ((Nat.card U : ℤ) - 1) ^ 2 := by
  obtain ⟨m, hm⟩ := card_eq_mul_add_one hsr
  obtain ⟨s, hs, hrs, hsum⟩ := hc_eq_one hodd hsr hm hf hinv
  have hmh := quot_eq_of_card_eq hm heq
  have hU : (2 : ℤ) ≤ Nat.card U := by
    have h0 : 0 < Nat.card U := Nat.card_pos
    obtain ⟨k, hk⟩ := hh
    omega
  simp only [hmh] at hs hsum
  simp only [hrs]
  exact four_terms_eq_even hU (by exact_mod_cast hh) (fun i => f i 0) s (fun i => hf.1 i 0) hs hsum

end general

/-! ### Theorem 1 over Z_p -/

section zmod

variable {p : ℕ} [Fact p.Prime]

/-- `p` an odd prime, `U ≤ (ZMod p)ˣ` of any order `h`, a GS quadruple over `Z_p` with
all four blocks `U`-invariant: `p ≥ h² - h + 1`.
 -/
theorem hc_bound_zmod (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ) {f : Fin 4 → ZMod p → ℤ}
    (hf : IsGSQuad f) (hinv : ∀ i, ∀ u ∈ U, ∀ x, f i ((u : ZMod p) * x) = f i x) :
    (Nat.card U : ℤ) ^ 2 - Nat.card U + 1 ≤ p := by
  have hp : p.Prime := Fact.out
  have h := hc_bound (G := ZMod p) (U := U) (by rw [ZMod.card]; exact hp.odd_of_ne_two hp2)
    (by rw [ZMod.card]; exact hp.one_lt) (semiregular_units U) hf
    fun i => (isInv_units_iff U (f i)).mpr (hinv i)
  rwa [ZMod.card] at h

/-- Contrapositive form, extending `no_invariant_quadruple` (odd h only) to every h:
if `p < h² - h + 1` no GS quadruple over `Z_p` has four `U`-invariant blocks. -/
theorem no_invariant_quadruple_general (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ)
    (hbig : (p : ℤ) < (Nat.card U : ℤ) ^ 2 - Nat.card U + 1)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f)
    (hinv : ∀ i, ∀ u ∈ U, ∀ x, f i ((u : ZMod p) * x) = f i x) : False := by
  exact absurd (hc_bound_zmod hp2 U hf hinv) (not_le.mpr hbig)

/-- `V ∪ -V`, the subgroup generated by `V` and `-1`. -/
def pmSubgroup (V : Subgroup (ZMod p)ˣ) : Subgroup (ZMod p)ˣ where
  carrier := {x | x ∈ V ∨ -x ∈ V}
  one_mem' := Or.inl V.one_mem
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (V.mul_mem ha hb)
    · right; have := V.mul_mem ha hb; rwa [mul_neg] at this
    · right; have := V.mul_mem ha hb; rwa [neg_mul] at this
    · left; have := V.mul_mem ha hb; rwa [neg_mul_neg] at this
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (V.inv_mem ha)
    · right; have := V.inv_mem ha; rwa [inv_neg] at this

theorem mem_pmSubgroup {V : Subgroup (ZMod p)ˣ} {x : (ZMod p)ˣ} :
    x ∈ pmSubgroup V ↔ x ∈ V ∨ -x ∈ V := Iff.rfl

/-- A subgroup of odd order does not contain `-1`. -/
theorem neg_one_notMem (hp2 : p ≠ 2) {V : Subgroup (ZMod p)ˣ} (hV : Odd (Nat.card V)) :
    (-1 : (ZMod p)ˣ) ∉ V := by
  intro hmem
  have hp : p.Prime := Fact.out
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h' : (-1 : ZMod p) = 1 := by simpa using congrArg Units.val h
    exact ZMod.neg_one_ne_one h'
  have h2 : orderOf (-1 : (ZMod p)ˣ) = 2 := orderOf_eq_prime (by simp) hne
  have hdvd := Subgroup.orderOf_dvd_natCard V hmem
  rw [h2] at hdvd
  exact (Nat.not_even_iff_odd.mpr hV) (even_iff_two_dvd.mpr hdvd)

/-- `|V ∪ -V| = 2|V|` for `|V|` odd. -/
theorem card_pmSubgroup (hp2 : p ≠ 2) {V : Subgroup (ZMod p)ˣ} (hV : Odd (Nat.card V)) :
    Nat.card (pmSubgroup V) = 2 * Nat.card V := by
  have hset : (pmSubgroup V : Set (ZMod p)ˣ) = (V : Set (ZMod p)ˣ) ∪ Neg.neg '' (V : Set (ZMod p)ˣ) := by
    ext x
    simp only [SetLike.mem_coe, mem_pmSubgroup, Set.mem_union, Set.mem_image]
    refine or_congr Iff.rfl ⟨fun h => ⟨-x, h, neg_neg x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  have hdisj : Disjoint (V : Set (ZMod p)ˣ) (Neg.neg '' (V : Set (ZMod p)ˣ)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    apply neg_one_notMem hp2 hV
    have := V.mul_mem hx (V.inv_mem hy)
    rwa [neg_mul, mul_inv_cancel] at this
  have h1 : ∀ W : Subgroup (ZMod p)ˣ, Nat.card W = (W : Set (ZMod p)ˣ).ncard :=
    fun W => Nat.card_coe_set_eq (W : Set (ZMod p)ˣ)
  rw [h1, h1, hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ neg_injective]
  ring

theorem inv_pmSubgroup {V : Subgroup (ZMod p)ˣ} {f : ZMod p → ℤ} (hsym : ∀ x, f (-x) = f x)
    (hinv : ∀ u ∈ V, ∀ x, f ((u : ZMod p) * x) = f x) :
    ∀ u ∈ pmSubgroup V, ∀ x, f ((u : ZMod p) * x) = f x := by
  rintro u (hu | hu) x
  · exact hinv u hu x
  · rw [← hsym, ← hinv _ hu x, Units.val_neg, neg_mul]

/-- (Williamson type) `V ≤ (ZMod p)ˣ` of odd order `h'`, four symmetric
`V`-invariant blocks: `p ≥ 4h'² - 2h' + 1`.
 -/
theorem williamson_bound (hp2 : p ≠ 2) (V : Subgroup (ZMod p)ˣ) (hV : Odd (Nat.card V))
    {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f) (hsym : ∀ i x, f i (-x) = f i x)
    (hinv : ∀ i, ∀ u ∈ V, ∀ x, f i ((u : ZMod p) * x) = f i x) :
    4 * (Nat.card V : ℤ) ^ 2 - 2 * Nat.card V + 1 ≤ p := by
  have h := hc_bound_zmod hp2 (pmSubgroup V) hf fun i => inv_pmSubgroup (hsym i) (hinv i)
  rw [card_pmSubgroup hp2 hV] at h
  push_cast at h
  linarith

/-- Same hypotheses and `p ≡ 3 (mod 4)`: every row sum is
`2h' ± 1 (mod 4h')`. -/
theorem williamson_rowSum (hp2 : p ≠ 2) (hp4 : p % 4 = 3) (V : Subgroup (ZMod p)ˣ)
    (hV : Odd (Nat.card V)) {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f)
    (hsym : ∀ i x, f i (-x) = f i x) (hinv : ∀ i, ∀ u ∈ V, ∀ x, f i ((u : ZMod p) * x) = f i x) :
    ∀ i, rs (f i) ≡ 2 * Nat.card V + 1 [ZMOD 4 * Nat.card V] ∨
      rs (f i) ≡ 2 * (Nat.card V : ℤ) - 1 [ZMOD 4 * Nat.card V] := by
  intro i
  have hcard := card_pmSubgroup hp2 hV
  obtain ⟨m, hm⟩ := card_eq_mul_add_one (semiregular_units (pmSubgroup V))
  rw [ZMod.card] at hm
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exfalso
      have h4 : p = 4 * (Nat.card V * k) + 1 := by
        refine hm.trans ?_
        rw [hcard, hk]; ring
      omega
    · exact h
  have h := (rowSum_zmod_even (pmSubgroup V) (by rw [hcard]; exact even_two_mul _) hm (f i)
    (hf.1 i) (inv_pmSubgroup (hsym i) (hinv i))).2.2 hmodd
  rw [hcard] at h
  push_cast at h
  rwa [← mul_assoc, show (2 : ℤ) * 2 = 4 by norm_num] at h

end zmod

/-! ### Non-vacuity and negative controls (Theorem 1 remarks) -/

/-- The equality case `p = 7 = h² - h + 1`, `h = 3`, `U = {1, 2, 4}`:
block 0 is `-1` at `0` only, blocks 1, 2, 3 are `-1` on the quadratic residues `{1, 2, 4}`. -/
def f7 : Fin 4 → ZMod 7 → ℤ := fun i x =>
  if i = 0 then (if x = 0 then -1 else 1) else (if x = 1 ∨ x = 2 ∨ x = 4 then -1 else 1)

/-- Non-vacuity: `f7` is a GS quadruple.
-/
example : IsGSQuad f7 := by decide +kernel

/-- Row sums `(5, 1, 1, 1)`, as the equality case of Theorem 1 predicts for `h = 3`. -/
example : rs (f7 0) = 5 ∧ rs (f7 1) = 1 ∧ rs (f7 2) = 1 ∧ rs (f7 3) = 1 := by decide +kernel

theorem f7_inv_of_cube : ∀ u : (ZMod 7)ˣ, u ^ 3 = 1 → ∀ i x, f7 i ((u : ZMod 7) * x) = f7 i x := by
  decide +kernel

theorem card_cube_seven : Fintype.card {u : (ZMod 7)ˣ // u ^ 3 = 1} = 3 := by decide +kernel

/-- The hypotheses of `hc_bound_zmod` hold at `p = 7` with `|U| = 3` and `f7`,
with equality `7 = 3² - 3 + 1`.

-/
theorem nonvac_bound_seven : ∃ U : Subgroup (ZMod 7)ˣ, Nat.card U = 3 ∧
    ∀ i, ∀ u ∈ U, ∀ x, f7 i ((u : ZMod 7) * x) = f7 i x := by
  refine ⟨(powMonoidHom 3 : (ZMod 7)ˣ →* (ZMod 7)ˣ).ker, ?_, fun i u hu x =>
    f7_inv_of_cube u (by simpa [MonoidHom.mem_ker] using hu) i x⟩
  refine Eq.trans ?_ (Nat.card_eq_fintype_card.trans card_cube_seven)
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [MonoidHom.mem_ker])

/-- Negative control: flipping one sign of block 1 (at `x = 3`) breaks the GS property. -/
def f7bad : Fin 4 → ZMod 7 → ℤ := fun i x => if i = 1 ∧ x = 3 then -f7 i x else f7 i x

example : ¬ IsGSQuad f7bad := by decide +kernel

/-- Negative control: `f7` is not invariant under the non-residue `3`, so it does not contradict
Theorem 1 at `h = 6` (where `7 < 6² - 6 + 1`). -/
example : ¬ ∀ i x, f7 i (3 * x) = f7 i x := by decide +kernel

/-- Even case `h = 2`, `p = 3 = 2² - 2 + 1`: blocks `(1,1,1)` and three times
`(1,-1,-1)`, all symmetric, row sums `(3, -1, -1, -1)`. -/
def f3 : Fin 4 → ZMod 3 → ℤ := fun i x => if i = 0 then 1 else (if x = 0 then 1 else -1)

example : IsGSQuad f3 := by decide +kernel

example : rs (f3 0) = 3 ∧ rs (f3 1) = -1 ∧ (∀ i x, f3 i (-x) = f3 i x) := by decide +kernel

end Obst2
end HC
