/-
Layer A: Lemma 2 and the four cases over Z_p that follow it; Theorem C for the general group.
`HC.Obstruction.rowSum_modEq` already proves the case "Z_p, |U| odd", and `HC.Obstruction.sum_skew` the skew
case. Nothing here re-proves them; the added statements are: general (G, U), even |U|,
the converse, and the anti-invariant case (b) for any u.



-/
import HC.Obst2.Basic

open Finset

namespace HC
namespace Obst2

section general

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {U : Type*} [Group U] [Finite U] [DistribMulAction U G]

omit [Fintype G] [Finite U] in
/-- The orbit of a non-zero element under a semiregular group has `|U|` elements. -/
theorem card_orbit_rs (hsr : Semiregular U G) (x : G) (hx : x ≠ 0) :
    Nat.card (MulAction.orbit U x) = Nat.card U := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun u : U => (⟨u • x, MulAction.mem_orbit x u⟩ : MulAction.orbit U x)) ⟨?_, ?_⟩)
  · intro u v huv
    have h1 : u • x = v • x := congrArg Subtype.val huv
    have h2 : (v⁻¹ * u) • x = x := by rw [mul_smul, h1, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hsr _ x hx h2)).symm
  · rintro ⟨y, u, rfl⟩
    exact ⟨u, rfl⟩

/-- The projection of `G` to the set of `U`-orbits. -/
def orbMk (U : Type*) {G : Type*} [AddCommGroup G] [Group U] [DistribMulAction U G] (x : G) :
    MulAction.orbitRel.Quotient U G :=
  Quotient.mk (MulAction.orbitRel U G) x

omit [Fintype G] [Finite U] in
theorem orbMk_eq_iff (x y : G) : orbMk U x = orbMk U y ↔ x ∈ MulAction.orbit U y := by
  unfold orbMk
  rw [Quotient.eq, MulAction.orbitRel_apply]

omit [Fintype G] [Finite U] in
theorem orbMk_eq_zero_iff (x : G) : orbMk U x = orbMk U (0 : G) ↔ x = 0 := by
  rw [orbMk_eq_iff]
  constructor
  · rintro ⟨u, hu⟩
    simpa using hu.symm
  · rintro rfl
    exact MulAction.mem_orbit_self _

omit [Finite U] in
/-- A union of `j` non-zero orbits has `|U| j` elements. -/
theorem card_orbMk_mem (hsr : Semiregular U G) [DecidableEq (MulAction.orbitRel.Quotient U G)]
    (T : Finset (MulAction.orbitRel.Quotient U G)) (hT : orbMk U (0 : G) ∉ T) :
    (univ.filter fun x : G => orbMk U x ∈ T).card = Nat.card U * T.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : G => orbMk U x) (t := T)
    (fun x hx => by simpa using hx)]
  rw [Finset.sum_const_nat (m := Nat.card U), mul_comm]
  intro q hq
  obtain ⟨x, rfl⟩ : ∃ x : G, orbMk U x = q := Quotient.exists_rep q
  have hx : x ≠ 0 := by
    rintro rfl
    exact hT hq
  rw [← card_orbit_rs hsr x hx, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [← orbMk_eq_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ hq, h⟩

/-- There are `m` non-zero orbits when `|G| = |U| m + 1`. -/
theorem card_nonzero_orbits (hsr : Semiregular U G) {m : ℕ}
    (hm : Fintype.card G = Nat.card U * m + 1)
    [Fintype (MulAction.orbitRel.Quotient U G)] [DecidableEq (MulAction.orbitRel.Quotient U G)] :
    ((univ : Finset (MulAction.orbitRel.Quotient U G)).erase (orbMk U (0 : G))).card = m := by
  classical
  have h1 := card_orbMk_mem hsr
    ((univ : Finset (MulAction.orbitRel.Quotient U G)).erase (orbMk U (0 : G))) (by simp)
  have h2 : (univ.filter fun x : G => orbMk U x ∈
      (univ : Finset (MulAction.orbitRel.Quotient U G)).erase (orbMk U (0 : G)))
      = univ.erase (0 : G) := by
    ext x
    simp [orbMk_eq_zero_iff]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm,
    Nat.add_sub_cancel] at h1
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm

/-- Row sum of the function that is `-1` on the orbits in `T` and `1` on the other non-zero ones. -/
theorem rs_eq_of_orbits (hsr : Semiregular U G) {m : ℕ}
    (hm : Fintype.card G = Nat.card U * m + 1)
    [DecidableEq (MulAction.orbitRel.Quotient U G)]
    (T : Finset (MulAction.orbitRel.Quotient U G)) (hT : orbMk U (0 : G) ∉ T) (f : G → ℤ)
    (hf : ∀ x, x ≠ 0 → f x = if orbMk U x ∈ T then -1 else 1) :
    rs f = f 0 + Nat.card U * ((m : ℤ) - 2 * T.card) := by
  classical
  have h1 : ∀ x, f x = (if x = 0 then f 0 - 1 else 0) + 1
      - 2 * (if orbMk U x ∈ T then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hT]
    · rw [hf x hx]; split_ifs <;> norm_num
  have h2 := card_orbMk_mem hsr T hT
  unfold rs
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole, h2, Finset.sum_ite_eq' univ (0 : G), Finset.sum_const,
    Finset.card_univ, hm]
  simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
  push_cast
  ring

/-- `U` semiregular of order `h`, `|G| = h m + 1`, `f` a `U`-invariant `±1` function:
`a(f) = f(0) + h s` with `s` an integer, `|s| ≤ m`, `s ≡ m (mod 2)`.


-/
theorem rowSum_inv (hsr : Semiregular U G) {m : ℕ} (hm : Fintype.card G = Nat.card U * m + 1)
    {f : G → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1) (hinv : IsInv U f) :
    ∃ s : ℤ, rs f = f 0 + Nat.card U * s ∧ |s| ≤ m ∧ s ≡ m [ZMOD 2] := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient U G) := Fintype.ofFinite _
  let F : MulAction.orbitRel.Quotient U G → ℤ := Quotient.lift f (by
    rintro x y ⟨u, rfl⟩
    exact hinv u y)
  have hF : ∀ x, F (orbMk U x) = f x := fun x => rfl
  set T := ((univ : Finset (MulAction.orbitRel.Quotient U G)).erase (orbMk U (0 : G))).filter
    (fun q => F q = -1) with hTdef
  have hT0 : orbMk U (0 : G) ∉ T := by simp [hTdef]
  have hcard : T.card ≤ m := by
    rw [← card_nonzero_orbits hsr hm]
    exact Finset.card_filter_le _ _
  have hrs := rs_eq_of_orbits hsr hm T hT0 f (by
    intro x hx
    have hx' : orbMk U x ≠ orbMk U (0 : G) := fun h => hx ((orbMk_eq_zero_iff x).mp h)
    have hmem : orbMk U x ∈ T ↔ f x = -1 := by simp [hTdef, hx', hF]
    rcases hf x with h | h
    · rw [ite_eq_right (by rw [hmem, h]; norm_num), h]
    · rw [ite_eq_left (hmem.mpr h), h])
  refine ⟨(m : ℤ) - 2 * T.card, hrs, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> omega
  · rw [Int.modEq_iff_dvd]
    exact ⟨T.card, by ring⟩

/-- Same hypotheses: `a(f) ≡ n - 1 + f(0) (mod 2h)`, `n = |G|`.
 -/
theorem rowSum_inv_modEq (hsr : Semiregular U G) {f : G → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hinv : IsInv U f) :
    rs f ≡ (Fintype.card G : ℤ) - 1 + f 0 [ZMOD 2 * Nat.card U] := by
  obtain ⟨m, hm⟩ := card_eq_mul_add_one (G := G) hsr
  obtain ⟨s, hs, -, hpar⟩ := rowSum_inv hsr hm hf hinv
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hpar
  rw [Int.modEq_iff_dvd, hs, hm]
  refine ⟨k, ?_⟩
  push_cast
  linear_combination (Nat.card U : ℤ) * hk

/-- Every value allowed by `rowSum_inv` occurs: for `e = ±1` and `|s| ≤ m`,
`s ≡ m (mod 2)`, some `U`-invariant `±1` function has `f 0 = e` and `a(f) = e + h s`.
 -/
theorem rowSum_inv_exists (hsr : Semiregular U G) {m : ℕ}
    (hm : Fintype.card G = Nat.card U * m + 1) (e : ℤ) (he : e = 1 ∨ e = -1) (s : ℤ)
    (hs : |s| ≤ m) (hpar : s ≡ m [ZMOD 2]) :
    ∃ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧ IsInv U f ∧ f 0 = e ∧ rs f = e + Nat.card U * s := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient U G) := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hpar
  rw [abs_le] at hs
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
  have hj : j ≤ ((univ : Finset (MulAction.orbitRel.Quotient U G)).erase
      (orbMk U (0 : G))).card := by
    rw [card_nonzero_orbits hsr hm]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hj
  have hT0 : orbMk U (0 : G) ∉ T := fun h => by simpa using hTsub h
  let f : G → ℤ := fun x => if x = 0 then e else if orbMk U x ∈ T then -1 else 1
  have hf0 : f 0 = e := by simp [f]
  refine ⟨f, ?_, ?_, hf0, ?_⟩
  · intro x
    simp only [f]
    split_ifs
    · exact he
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro u x
    have h1 : orbMk U (u • x) = orbMk U x := (orbMk_eq_iff _ _).mpr (MulAction.mem_orbit x u)
    have h2 : u • x = 0 ↔ x = 0 := smul_eq_zero_iff_eq u
    simp only [f, h1, h2]
  · rw [rs_eq_of_orbits hsr hm T hT0 f (fun x hx => by simp only [f, ite_eq_right hx]), hf0, hTcard]
    linear_combination (Nat.card U : ℤ) * hk

end general

section anti

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- If some `u` satisfies `f (u • x) = -f x` for all `x ≠ 0`, then `a(f) = f(0)`.
No semiregularity, no finiteness of the acting group, no `±1` hypothesis.

-/
theorem rowSum_anti {U : Type*} [Group U] [DistribMulAction U G] (f : G → ℤ) (u : U)
    (hu : ∀ x, x ≠ 0 → f (u • x) = -f x) : rs f = f 0 := by
  classical
  have h1 : ∑ x, f (u • x) = ∑ x, f x :=
    Fintype.sum_equiv (MulAction.toPerm u) _ _ (fun _ => rfl)
  have h2 : ∀ x, f (u • x) = (if x = 0 then 2 * f 0 else 0) - f x := by
    intro x
    by_cases hx : x = 0
    · subst hx; rw [smul_zero, ite_eq_left rfl]; ring
    · rw [hu x hx, ite_eq_right hx]; ring
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' univ (0 : G), ite_eq_left (Finset.mem_univ _)] at h1
  unfold rs
  linarith

/-- Moving a function by an element of the group does not change its row sum:
`g (u • x) = f x` for all `x` implies `a(g) = a(f)`. -/
theorem rs_smul {U : Type*} [Group U] [MulAction U G] (u : U) (f g : G → ℤ)
    (h : ∀ x, g (u • x) = f x) : rs g = rs f := by
  unfold rs
  exact (Fintype.sum_equiv (MulAction.toPerm u) _ _ (fun x => (h x).symm)).symm

end anti

/-! ### Over Z_p -/

section zmod

variable {p : ℕ} [Fact p.Prime]

/-- Any subgroup `U ≤ (ZMod p)ˣ`, no parity hypothesis: `a(f) = f(0) + (p - 1) - 2|U| k`
for some integer `k`. (The `rowSum_modEq` proof produces this before it uses oddness.) -/
theorem rowSum_eq_general (U : Subgroup (ZMod p)ˣ) (f : ZMod p → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod p) * x) = f x) :
    ∃ k : ℤ, rs f = f 0 + ((p : ℤ) - 1) - 2 * Nat.card U * k := by
  have hsr := semiregular_units U
  obtain ⟨m, hm⟩ := card_eq_mul_add_one (G := ZMod p) hsr
  obtain ⟨s, hs, -, hpar⟩ := rowSum_inv hsr hm hf ((isInv_units_iff U f).mpr hinv)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hpar
  rw [ZMod.card] at hm
  have hm' : (p : ℤ) = Nat.card U * m + 1 := by exact_mod_cast hm
  refine ⟨k, ?_⟩
  rw [hs]
  linear_combination (-(Nat.card U : ℤ)) * hk - hm'

/-- `g (u x) = f x` for all `x`, `u` a unit, implies `a(g) = a(f)`. -/
theorem rowSum_perm (u : (ZMod p)ˣ) (f g : ZMod p → ℤ) (h : ∀ x, g ((u : ZMod p) * x) = f x) :
    rs g = rs f := by
  exact rs_smul u f g h

/-- `|U| = h` even, `p = h m + 1`, `f` a `U`-invariant `±1` function.
Then `f` is symmetric (`-1 ∈ U`), and `a(f) ≡ ±1 (mod 2h)` if `m` is even,
`a(f) ≡ h ± 1 (mod 2h)` if `m` is odd.

-/
theorem rowSum_zmod_even (U : Subgroup (ZMod p)ˣ) (hU : Even (Nat.card U)) {m : ℕ}
    (hm : p = Nat.card U * m + 1) (f : ZMod p → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod p) * x) = f x) :
    (∀ x, f (-x) = f x) ∧
    (Even m → rs f ≡ 1 [ZMOD 2 * Nat.card U] ∨ rs f ≡ -1 [ZMOD 2 * Nat.card U]) ∧
    (Odd m → rs f ≡ Nat.card U + 1 [ZMOD 2 * Nat.card U] ∨
      rs f ≡ (Nat.card U : ℤ) - 1 [ZMOD 2 * Nat.card U]) := by
  have hneg : (-1 : (ZMod p)ˣ) ∈ U := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 hU.two_dvd
    have h1 : u ^ 2 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    have h2 : u ≠ 1 := by
      rintro rfl
      simp at hu
    have h3 : ((u : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      have := congrArg (fun v : U => ((v : (ZMod p)ˣ) : ZMod p)) h1
      simpa using this
    rcases (mul_self_eq_one_iff.mp ((sq _).symm.trans h3)) with h | h
    · exact absurd (Subtype.ext (Units.ext (by simpa using h))) h2
    · have h4 : (u : (ZMod p)ˣ) = -1 := Units.ext (by simpa using h)
      rw [← h4]; exact u.2
  obtain ⟨s, hs, -, hpar⟩ := rowSum_inv (semiregular_units U) (m := m)
    (by rw [ZMod.card]; exact hm) hf ((isInv_units_iff U f).mpr hinv)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hpar
  refine ⟨fun x => by simpa using hinv _ hneg x, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have ht' : (m : ℤ) = t + t := by exact_mod_cast ht
    rcases hf 0 with h0 | h0
    · left
      rw [Int.modEq_iff_dvd, hs, h0]
      exact ⟨k - t, by linear_combination (Nat.card U : ℤ) * hk - (Nat.card U : ℤ) * ht'⟩
    · right
      rw [Int.modEq_iff_dvd, hs, h0]
      exact ⟨k - t, by linear_combination (Nat.card U : ℤ) * hk - (Nat.card U : ℤ) * ht'⟩
  · rintro ⟨t, ht⟩
    have ht' : (m : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    rcases hf 0 with h0 | h0
    · left
      rw [Int.modEq_iff_dvd, hs, h0]
      exact ⟨k - t, by linear_combination (Nat.card U : ℤ) * hk - (Nat.card U : ℤ) * ht'⟩
    · right
      rw [Int.modEq_iff_dvd, hs, h0]
      exact ⟨k - t, by linear_combination (Nat.card U : ℤ) * hk - (Nat.card U : ℤ) * ht'⟩

end zmod

end Obst2
end HC
