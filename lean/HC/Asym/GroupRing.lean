/-
The group ring API.
* `inv` is built from `AddMonoidAlgebra.mapDomainRingEquiv` along negation.
* `rho` and `rho_rho` live here. The fact `h + h = 0`, which needs `n = 4N`, is in `Place.lean`.

In the pinned Mathlib, `AddMonoidAlgebra` is a structure with a field `coeff : M →₀ R`, so `x.coeff g` is the
coefficient of `x` at `g`.

Depends on: Mathlib only.









-/
import Mathlib

namespace HC
namespace Asym

noncomputable
section

/-- The integer group ring `ℤ[ZMod n]`, i.e. Mathlib's `AddMonoidAlgebra ℤ (ZMod n)`.
It is a commutative ring (`AddMonoidAlgebra.commRing`). -/
abbrev A (n : ℕ) : Type := AddMonoidAlgebra ℤ (ZMod n)



variable {n : ℕ}

/-- The monomial `T^p`, i.e. `single p 1`. -/
def mono (p : ZMod n) : A n := AddMonoidAlgebra.single p 1

/-- The ring involution `T^g ↦ T^(-g)` of `ℤ[ZMod n]`: map of the domain by negation.
Built from `mapDomainRingEquiv` and `AddEquiv.neg`. -/
def inv : A n →+* A n :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (ZMod n))).toRingHom




/-- The reflection `rho g = -1 - g` of `ZMod n`. -/
def rho (g : ZMod n) : ZMod n := -1 - g

/-- `rho` is an involution. Proof: `ring`. -/
theorem rho_rho (g : ZMod n) : rho (rho g) = g := by
  simp [rho]

/-- A set `S ⊆ ZMod n` is rho-symmetric: `g ∈ S ↔ rho g ∈ S` for all `g`.
 -/
def RhoSymm (S : Finset (ZMod n)) : Prop := ∀ g, g ∈ S ↔ rho g ∈ S

/-- `ZMod (4 * N)` is finite as soon as `N ≠ 0`: statements
carry `[NeZero N]` and get `Fintype (ZMod (4 * N))` from this instance. -/
instance neZero_four_mul (N : ℕ) [NeZero N] : NeZero (4 * N) :=
  ⟨by have := NeZero.ne N; omega⟩

/-! ### Monomials and the involution -/

/-- `T^0 = 1`. -/
theorem mono_zero : mono (0 : ZMod n) = 1 := by
  rw [mono, AddMonoidAlgebra.one_def]

/-- `T^(p+q) = T^p T^q`. -/
theorem mono_add (p q : ZMod n) : mono (p + q) = mono p * mono q := by
  simp [mono, AddMonoidAlgebra.single_mul_single]


/-- `inv (T^p) = T^(-p)`.
-/
theorem inv_mono (p : ZMod n) : inv (mono p) = mono (-p) := by
  simp [inv, mono]

/-- `inv` is an involution: `inv (inv x) = x`.
-/
theorem inv_inv_apply (x : A n) : inv (inv x) = x := by
  exact AddMonoidAlgebra.ext (Finsupp.ext fun g => by simp [inv, Finsupp.equivMapDomain_apply])

/-- `T^p · inv (T^p) = 1`. -/
theorem mono_mul_inv_mono (p : ZMod n) : mono p * inv (mono p) = 1 := by
  rw [inv_mono, ← mono_add, add_neg_cancel, mono_zero]

/-! ### Coefficients -/

/-- Multiplying by `T^p` shifts coefficients: `(T^p x)_g = x_(g - p)`.
`AddMonoidAlgebra.coeff_single_mul_apply` gives `1 * x.coeff (-p + g)`; then `one_mul`,
`neg_add_eq_sub`. -/
theorem coeff_mono_mul (p : ZMod n) (x : A n) (g : ZMod n) :
    (mono p * x).coeff g = x.coeff (g - p) := by
  rw [mono, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]


/-- `(inv x)_g = x_(-g)`.
`AddMonoidAlgebra.coeff_mapDomainRingEquiv`, `Finsupp.equivMapDomain_apply`, `AddEquiv.neg_symm`,
`AddEquiv.neg_apply`. -/
theorem coeff_inv (x : A n) (g : ZMod n) : (inv x).coeff g = x.coeff (-g) := by
  simp [inv, Finsupp.equivMapDomain_apply]

/-- An integer `c`, seen in `ℤ[ZMod n]`, is `c · T^0`: its coefficient at `g` is `c` if
`g = 0`, else `0`.
-/
theorem coeff_intCast_apply (c : ℤ) (g : ZMod n) :
    ((c : A n)).coeff g = if g = 0 then c else 0 := by
  rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : g = 0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Same for a natural number `c`. -/
theorem coeff_natCast_apply (c : ℕ) (g : ZMod n) :
    ((c : A n)).coeff g = if g = 0 then (c : ℤ) else 0 := by
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : g = 0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Helper: the coefficient of `T^p` at `g`. -/
theorem coeff_mono (p g : ZMod n) : (mono p).coeff g = if g = p then 1 else 0 := by
  rw [mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : g = p
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### Correlation formula -/

/-- Coefficient of `x · inv y` at `τ`: `∑_u x_u · y_(u - τ)` (periodic cross-correlation).

-/
theorem coeff_mul_inv [NeZero n] (x y : A n) (τ : ZMod n) :
    (x * inv y).coeff τ = ∑ u : ZMod n, x.coeff u * y.coeff (u - τ) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_inv, neg_add, neg_neg, sub_eq_add_neg]

end

end Asym
end HC
