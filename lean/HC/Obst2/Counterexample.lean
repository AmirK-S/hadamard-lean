/-
The off-zero relation. It is the last file of the layer: nothing imports it.






* Proposition R (off-zero form of Theorem 2(c)): parts (o), (i), (ii), (iii), (iv), and the two
  sentences between (o) and (i) (the form of the blocks, the uniform case).
* Counterexamples A and B (p = 31, u = 5, h = 3, m = 10): Theorem 2(c), (c') fail when the relation is
  asked only off zero.
Theorem 2(c), (c') themselves (relation at every x) are `three_cycle` and `spin_form` in Mixed.lean.


Conventions. The blocks f_1..f_4 are `f 0 .. f 3`. The cycle is on blocks 0, 1, 2 and block 3
is the invariant one, as in `spin_form`. `h = orderOf u`. g, G, T are `spinG`, `spinSym`,
`spinT`; e_i is `f i 0`; eps is `f 0 0 + f 1 0 + f 2 0`; "uniform" is `f 0 0 = f 1 0 ∧ f 1 0 = f 2 0`
and "mixed" is its negation.

Proofs. Helper lemmas are in the sub-namespace `Spin`. The seven statements about the explicit
quadruples (`counterexample_A`, `counterexample_B`, `counterexample_controls`, `propR_instance_A`,
`propR_instance_B`, `ceA_masks`, `ceB_masks`) are closed decidable propositions, proved by
`decide +kernel` directly on the `Finset.sum` form (kernel only).
* the sequences are `List ℤ` literals, read through
  `List.getD` at `ZMod.val x`;
* the multiplier is the numeral `5 : ZMod 31`, not a unit, and the relation is spelled out.
`propR_rowSums`, integrality of `W`: `G` is
written as the sum of two `±1` functions invariant under `⟨-u⟩` (order `2h`), and `rowSum_inv` is
applied to each (`Spin.sum_spinG_of_inv`).













-/
import HC.Obst2.Mixed
import HC.Obst2.ExactTest
import HC.T3.Checker

open Finset

namespace HC
namespace Obst2

/-! ### The off-zero spin relation and the functions g, G, T of Proposition R -/

section defs

variable {n : ℕ}

/-- The relation of Theorem 2(c') asked only off zero: for every
`x ≠ 0`, `f₂(ux) = f₁(x)`, `f₃(ux) = f₂(x)`, `f₁(ux) = f₃(x)`, `f₄(ux) = f₄(x)` (blocks 0, 1, 2, 3).
Nothing is asked at `x = 0`. Compare the hypotheses `h10 h21 h02 h33` of `spin_form` (every `x`). -/
def SpinOffZero (u : (ZMod n)ˣ) (f : Fin 4 → ZMod n → ℤ) : Prop :=
  ∀ x : ZMod n, x ≠ 0 →
    f 1 ((u : ZMod n) * x) = f 0 x ∧ f 2 ((u : ZMod n) * x) = f 1 x ∧
      f 0 ((u : ZMod n) * x) = f 2 x ∧ f 3 ((u : ZMod n) * x) = f 3 x

/-- The same with signs, as in the statement of Proposition R:
for every `x ≠ 0`, `f₂(ux) = s₁ f₁(x)`, `f₃(ux) = s₂ f₂(x)`, `f₁(ux) = s₃ f₃(x)`, `f₄(ux) = σ f₄(x)`. -/
def SpinOffZeroSigned (u : (ZMod n)ˣ) (s₁ s₂ s₃ σ : ℤ) (f : Fin 4 → ZMod n → ℤ) : Prop :=
  ∀ x : ZMod n, x ≠ 0 →
    f 1 ((u : ZMod n) * x) = s₁ * f 0 x ∧ f 2 ((u : ZMod n) * x) = s₂ * f 1 x ∧
      f 0 ((u : ZMod n) * x) = s₃ * f 2 x ∧ f 3 ((u : ZMod n) * x) = σ * f 3 x

/-- Replace `f₂` by `s₁ f₂` and `f₃` by `s₁ s₂ f₃` (blocks 1, 2);
blocks 0 and 3 are kept. -/
def spinNormalize (s₁ s₂ : ℤ) (f : Fin 4 → ZMod n → ℤ) : Fin 4 → ZMod n → ℤ :=
  fun i x => if i = 1 then s₁ * f i x else if i = 2 then s₁ * s₂ * f i x else f i x

/-- `g(x) = f₁(x)` for `x ≠ 0` and `g(0) = 0` (`f₁` is block 0). -/
def spinG (f : Fin 4 → ZMod n → ℤ) : ZMod n → ℤ := fun x => if x = 0 then 0 else f 0 x

/-- `G(x) = g(x) + g(-x)`, with values in `{2, 0, -2}` for a `±1` block. -/
def spinSym (f : Fin 4 → ZMod n → ℤ) : ZMod n → ℤ := fun x => spinG f x + spinG f (-x)

/-- `T(s) = PAF_g(s) + PAF_g(us) + PAF_g(u²s)`. The multiplier is taken in `ZMod n`
(not as a unit) so that the instance checks below can use the numeral `5`. -/
def spinT [NeZero n] (u : ZMod n) (f : Fin 4 → ZMod n → ℤ) (s : ZMod n) : ℤ :=
  pafG (spinG f) s + pafG (spinG f) (u * s) + pafG (spinG f) (u ^ 2 * s)

end defs

/-! ### Proposition R

Standing hypotheses: `p` an odd prime, `U = ⟨u⟩` of odd order `h` with `3 ∣ h`,
`m = (p - 1)/h`. They are kept in the parts (o) to (iv), also where the proof does not use
them: the proofs of (i), (ii), (iv) use neither `Odd h` nor `3 ∣ h`. -/

section propR

variable {p : ℕ} [Fact p.Prime]

/-! Local copies of four small lemmas on `±1` values and cyclic multiplier groups (own names, in the
sub-namespace `Spin`, so that nothing here depends on helpers of the other files). -/

theorem Spin.pm_mul_self {a : ℤ} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- Invariance under `v` passes to `⟨v⟩`. -/
theorem Spin.inv_zpowers {v : (ZMod p)ˣ} {f : ZMod p → ℤ} (h : ∀ x, f ((v : ZMod p) * x) = f x) :
    ∀ w ∈ Subgroup.zpowers v, ∀ x, f ((w : ZMod p) * x) = f x := by
  have hn : ∀ (k : ℕ) x, f (((v ^ k : (ZMod p)ˣ) : ZMod p) * x) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Units.val_mul, mul_assoc, h, ih]
  intro w hw x
  rw [← (isOfFinOrder_of_finite v).mem_powers_iff_mem_zpowers] at hw
  obtain ⟨k, rfl⟩ := hw
  exact hn k x

/-- Lemma 2(a) for the cyclic group `⟨v⟩`. -/
theorem Spin.rowSum_gen {v : (ZMod p)ˣ} {m : ℕ} (hm : p = orderOf v * m + 1) {f : ZMod p → ℤ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (h : ∀ x, f ((v : ZMod p) * x) = f x) :
    ∃ s : ℤ, rs f = f 0 + orderOf v * s ∧ s ≡ m [ZMOD 2] := by
  have hc : Fintype.card (ZMod p) = Nat.card (Subgroup.zpowers v) * m + 1 := by
    rw [ZMod.card, Nat.card_zpowers]; exact hm
  obtain ⟨s, h1, -, h2⟩ := rowSum_inv (semiregular_units (Subgroup.zpowers v)) hc hf
    ((isInv_units_iff _ f).2 (Spin.inv_zpowers h))
  rw [Nat.card_zpowers] at h1
  exact ⟨s, h1, h2⟩

theorem Spin.sum_sq_rs_zmod {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f) :
    ∑ i, rs (f i) ^ 2 = 4 * (p : ℤ) := by
  rw [sum_sq_rs hf, ZMod.card]

theorem Spin.unit_mul_ne (v : (ZMod p)ˣ) {x : ZMod p} (hx : x ≠ 0) : (v : ZMod p) * x ≠ 0 :=
  mul_ne_zero v.ne_zero hx

/-- A sign relation off zero, iterated. -/
theorem Spin.sign_iterate {v : (ZMod p)ˣ} {c : ℤ} {f : ZMod p → ℤ}
    (h : ∀ x, x ≠ 0 → f ((v : ZMod p) * x) = c * f x) (k : ℕ) :
    ∀ x, x ≠ 0 → f (((v ^ k : (ZMod p)ˣ) : ZMod p) * x) = c ^ k * f x := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [pow_succ', Units.val_mul, mul_assoc, h _ (Spin.unit_mul_ne _ hx), ih x hx, pow_succ', mul_assoc]

/-- The sign of a relation `f (v x) = c f x` off zero is `1` when `v` has an odd power equal to `1`. -/
theorem Spin.sign_eq_one {v : (ZMod p)ˣ} {c : ℤ} {f : ZMod p → ℤ} {k : ℕ} (hk : Odd k) (hv : v ^ k = 1)
    (hc : c = 1 ∨ c = -1) (hf : f 1 = 1 ∨ f 1 = -1)
    (h : ∀ x, x ≠ 0 → f ((v : ZMod p) * x) = c * f x) : c = 1 := by
  have h1 := Spin.sign_iterate h k 1 one_ne_zero
  rw [hv, Units.val_one, one_mul] at h1
  rcases hc with rfl | rfl
  · rfl
  · rw [hk.neg_one_pow] at h1
    omega

/-- Signs `+1` are no loss, for every odd `h` with `3 ∣ h`. If a GS quadruple
satisfies the off-zero relation with signs `s₁, s₂, s₃, σ = ±1`, then after replacing `f₂` by `s₁ f₂`
and `f₃` by `s₁ s₂ f₃` all four signs are `+1`: the third relation then carries the sign `s₁ s₂ s₃`,
which is `1`, and `σ = 1`; the new quadruple is again a GS quadruple.


-/
theorem propR_signs (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) (h3 : 3 ∣ orderOf u)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (s₁ s₂ s₃ σ : ℤ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₃ : s₃ = 1 ∨ s₃ = -1)
    (hσ : σ = 1 ∨ σ = -1) (hrel : SpinOffZeroSigned u s₁ s₂ s₃ σ f) :
    s₁ * s₂ * s₃ = 1 ∧ σ = 1 ∧ IsGSQuad (spinNormalize s₁ s₂ f) ∧
      SpinOffZero u (spinNormalize s₁ s₂ f) := by
  obtain ⟨h', hh⟩ := h3
  have hodd3 : Odd h' := by rw [hh] at hodd; exact (Nat.odd_mul.mp hodd).2
  have hu3 : (u ^ 3) ^ h' = 1 := by rw [← pow_mul, ← hh]; exact pow_orderOf_eq_one u
  have h123 : s₁ * s₂ * s₃ = 1 := by
    refine Spin.sign_eq_one hodd3 hu3 (c := s₁ * s₂ * s₃) (f := f 0) ?_ (hf.1 0 1) ?_
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> simp
    · intro x hx
      have h1 := Spin.unit_mul_ne u hx
      have h2 := Spin.unit_mul_ne u h1
      have e : ((u ^ 3 : (ZMod p)ˣ) : ZMod p) * x =
          (u : ZMod p) * ((u : ZMod p) * ((u : ZMod p) * x)) := by push_cast; ring
      rw [e, (hrel _ h2).2.2.1, (hrel _ h1).2.1, (hrel _ hx).1]
      ring
  have hσ1 : σ = 1 :=
    Spin.sign_eq_one hodd (pow_orderOf_eq_one u) hσ (hf.1 3 1) (fun x hx => (hrel x hx).2.2.2)
  have q1 := Spin.pm_mul_self hs₁
  have q2 := Spin.pm_mul_self hs₂
  have q12 : (s₁ * s₂) * (s₁ * s₂) = 1 := by linear_combination (s₂ * s₂) * q1 + q2
  have h3' : s₃ = s₁ * s₂ := by linear_combination (s₁ * s₂) * h123 - s₃ * q12
  have n0 : ∀ x, spinNormalize s₁ s₂ f 0 x = f 0 x := fun x => by simp [spinNormalize]
  have n1 : ∀ x, spinNormalize s₁ s₂ f 1 x = s₁ * f 1 x := fun x => by simp [spinNormalize]
  have n2 : ∀ x, spinNormalize s₁ s₂ f 2 x = s₁ * s₂ * f 2 x := fun x => by simp [spinNormalize]
  have n3 : ∀ x, spinNormalize s₁ s₂ f 3 x = f 3 x := fun x => by simp [spinNormalize]
  refine ⟨h123, hσ1, ⟨?_, ?_⟩, ?_⟩
  · intro i x
    have hx := hf.1 i x
    unfold spinNormalize
    split_ifs
    · rcases hs₁ with rfl | rfl <;> rcases hx with h | h <;> simp [h]
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hx with h | h <;> simp [h]
    · exact hx
  · intro s hs
    have h := hf.2 s hs
    rw [Fin.sum_univ_four] at h ⊢
    have e1 : pafG (spinNormalize s₁ s₂ f 1) s = pafG (f 1) s := by
      unfold pafG
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [n1, n1]; linear_combination (f 1 x * f 1 (x + s)) * q1
    have e2 : pafG (spinNormalize s₁ s₂ f 2) s = pafG (f 2) s := by
      unfold pafG
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [n2, n2]; linear_combination (f 2 x * f 2 (x + s)) * q12
    rw [e1, e2, funext n0, funext n3]
    exact h
  · intro x hx
    obtain ⟨r1, r2, r3, r4⟩ := hrel x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [n1, n0, r1]; linear_combination (f 0 x) * q1
    · rw [n2, n1, r2]; linear_combination (s₁ * f 1 x) * q2
    · rw [n0, n2, r3, h3']
    · rw [n3, n3, r4, hσ1, one_mul]

theorem Spin.spinG_ne (f : Fin 4 → ZMod p → ℤ) {x : ZMod p} (hx : x ≠ 0) : spinG f x = f 0 x := by
  simp [spinG, hx]

theorem Spin.spinG_zero (f : Fin 4 → ZMod p → ℤ) : spinG f 0 = 0 := by simp [spinG]

/-- With signs `+1`: `fᵢ(x) = g(u^{-(i-1)} x)` for `x ≠ 0` and
`i = 1, 2, 3` (blocks 0, 1, 2), and `g(u³x) = g(x)` (at `x = 0` both sides are `0`).
 -/
theorem propR_structure (u : (ZMod p)ˣ) (f : Fin 4 → ZMod p → ℤ) (hrel : SpinOffZero u f) :
    (∀ x : ZMod p, x ≠ 0 → f 0 x = spinG f x ∧
        f 1 x = spinG f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) ∧
        f 2 x = spinG f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * x)) ∧
      ∀ x : ZMod p, spinG f ((u : ZMod p) ^ 3 * x) = spinG f x := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · have e : ∀ y : ZMod p, (u : ZMod p) * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y) = y := fun y => by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have h1 := Spin.unit_mul_ne u⁻¹ hx
    have h2 := Spin.unit_mul_ne u⁻¹ h1
    refine ⟨(Spin.spinG_ne f hx).symm, ?_, ?_⟩
    · rw [Spin.spinG_ne f h1, ← (hrel _ h1).1, e]
    · rw [sq, mul_assoc, Spin.spinG_ne f h2, ← (hrel _ h2).1, e, ← (hrel _ h1).2.1, e]
  · by_cases hx : x = 0
    · subst hx; rw [mul_zero]
    · have h1 := Spin.unit_mul_ne u hx
      have h2 := Spin.unit_mul_ne u h1
      have h3 := Spin.unit_mul_ne u h2
      have e : (u : ZMod p) ^ 3 * x = (u : ZMod p) * ((u : ZMod p) * ((u : ZMod p) * x)) := by ring
      rw [e, Spin.spinG_ne f h3, Spin.spinG_ne f hx, (hrel _ h2).2.2.1, (hrel _ h1).2.1, (hrel _ hx).1]

/-- For `±1` blocks, `G` takes its values in `{2, 0, -2}`, and in the mixed
case `eps = e₁ + e₂ + e₃ = ±1`. -/
theorem propR_values (f : Fin 4 → ZMod p → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1) :
    (∀ x : ZMod p, spinSym f x = 2 ∨ spinSym f x = 0 ∨ spinSym f x = -2) ∧
      (¬ (f 0 0 = f 1 0 ∧ f 1 0 = f 2 0) →
        f 0 0 + f 1 0 + f 2 0 = 1 ∨ f 0 0 + f 1 0 + f 2 0 = -1) := by
  refine ⟨fun x => ?_, fun hmix => ?_⟩
  · unfold spinSym
    by_cases hx : x = 0
    · subst hx; right; left; rw [neg_zero, Spin.spinG_zero]; rfl
    · rw [Spin.spinG_ne f hx, Spin.spinG_ne f (neg_ne_zero.mpr hx)]
      have h1 := hpm 0 x
      have h2 := hpm 0 (-x)
      omega
  · have h0 := hpm 0 0
    have h1 := hpm 1 0
    have h2 := hpm 2 0
    omega

/-- If `e₁ = e₂ = e₃` the relation holds at `x = 0` as well: these are
the hypotheses `h10 h21 h02 h33` of `spin_form`, so Theorem 2(c), (c') apply. -/
theorem propR_uniform (u : (ZMod p)ˣ) (f : Fin 4 → ZMod p → ℤ) (hrel : SpinOffZero u f)
    (h01 : f 0 0 = f 1 0) (h12 : f 1 0 = f 2 0) :
    (∀ x, f 1 ((u : ZMod p) * x) = f 0 x) ∧ (∀ x, f 2 ((u : ZMod p) * x) = f 1 x) ∧
      (∀ x, f 0 ((u : ZMod p) * x) = f 2 x) ∧ ∀ x, f 3 ((u : ZMod p) * x) = f 3 x := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x = 0
  · subst hx; rw [mul_zero, h01]
  · exact (hrel x hx).1
  · subst hx; rw [mul_zero, h12]
  · exact (hrel x hx).2.1
  · subst hx; rw [mul_zero, h01, h12]
  · exact (hrel x hx).2.2.1
  · subst hx; rw [mul_zero]
  · exact (hrel x hx).2.2.2

/-- PAF of a function that differs from `g` only at `0`, where `g` vanishes. -/
theorem Spin.pafG_add_delta {f g : ZMod p → ℤ} (h : ∀ x, x ≠ 0 → f x = g x) (hg : g 0 = 0)
    {s : ZMod p} (hs : s ≠ 0) : pafG f s = pafG g s + f 0 * (g s + g (-s)) := by
  have h1 : ∀ x, f x = g x + if x = 0 then f 0 else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hg]
    · simp [hx, h x hx]
  have h2 : ∀ x, f x * f (x + s) = g x * g (x + s) + (if x = 0 then f 0 * g s else 0) +
      (if x = -s then f 0 * g (-s) else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have : (0 : ZMod p) ≠ -s := fun h => hs (neg_eq_zero.mp h.symm)
      rw [zero_add, h s hs]; simp [hg, this]
    · by_cases hx' : x = -s
      · subst hx'
        rw [neg_add_cancel, h _ hx]; simp [hg, hs]; ring
      · have : x + s ≠ 0 := fun h => hx' (eq_neg_of_add_eq_zero_left h)
        rw [h _ hx, h _ this]; simp [hx, hx']
  unfold pafG
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ (0 : ZMod p), Finset.sum_ite_eq' univ (-s)]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- PAF of a dilated function. -/
theorem Spin.pafG_dilate (v : (ZMod p)ˣ) (g : ZMod p → ℤ) (s : ZMod p) :
    pafG (fun x => g ((v : ZMod p) * x)) s = pafG g ((v : ZMod p) * s) := by
  unfold pafG
  refine Fintype.sum_equiv (Units.mulLeft v) _ _ fun x => ?_
  simp only [Units.mulLeft_apply, mul_add]

/-- A function invariant under `v` has a PAF invariant under `v`. -/
theorem Spin.pafG_inv {v : (ZMod p)ˣ} {g : ZMod p → ℤ} (h : ∀ x, g ((v : ZMod p) * x) = g x)
    (s : ZMod p) : pafG g ((v : ZMod p) * s) = pafG g s := by
  rw [← Spin.pafG_dilate, funext h]

section offzero

variable (u : (ZMod p)ˣ) (f : Fin 4 → ZMod p → ℤ) (hrel : SpinOffZero u f)
include hrel

theorem Spin.spinG_cube (x : ZMod p) : spinG f (((u ^ 3 : (ZMod p)ˣ) : ZMod p) * x) = spinG f x := by
  rw [Units.val_pow_eq_pow_val]; exact (propR_structure u f hrel).2 x

theorem Spin.spinG_inv_one (x : ZMod p) :
    spinG f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) = spinG f (((u ^ 2 : (ZMod p)ˣ) : ZMod p) * x) := by
  rw [← Spin.spinG_cube u f hrel, ← mul_assoc, ← Units.val_mul]
  congr 3
  group

theorem Spin.spinG_inv_two (x : ZMod p) :
    spinG f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * x) = spinG f ((u : ZMod p) * x) := by
  rw [← Spin.spinG_cube u f hrel, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 3
  group

/-- Blocks 1 and 2 off zero, with positive powers of `u`. -/
theorem Spin.block_one {x : ZMod p} (hx : x ≠ 0) :
    f 1 x = spinG f (((u ^ 2 : (ZMod p)ˣ) : ZMod p) * x) := by
  rw [((propR_structure u f hrel).1 x hx).2.1, Spin.spinG_inv_one u f hrel]

theorem Spin.block_two {x : ZMod p} (hx : x ≠ 0) : f 2 x = spinG f ((u : ZMod p) * x) := by
  rw [((propR_structure u f hrel).1 x hx).2.2, Spin.spinG_inv_two u f hrel]

theorem Spin.block_three (x : ZMod p) : f 3 ((u : ZMod p) * x) = f 3 x := by
  by_cases hx : x = 0
  · subst hx; rw [mul_zero]
  · exact (hrel x hx).2.2.2

theorem Spin.paf_three_mul (s : ZMod p) : pafG (f 3) ((u : ZMod p) * s) = pafG (f 3) s :=
  Spin.pafG_inv (Spin.block_three u f hrel) s

theorem Spin.spinSym_cube (x : ZMod p) : spinSym f ((u : ZMod p) ^ 3 * x) = spinSym f x := by
  unfold spinSym
  rw [← mul_neg, (propR_structure u f hrel).2, (propR_structure u f hrel).2]

theorem Spin.spinSym_sq_mul (x : ZMod p) :
    spinSym f ((u : ZMod p) ^ 2 * ((u : ZMod p) * x)) = spinSym f x := by
  rw [← Spin.spinSym_cube u f hrel x]; congr 1; ring

theorem Spin.spinSym_mul_sq (x : ZMod p) :
    spinSym f ((u : ZMod p) * ((u : ZMod p) ^ 2 * x)) = spinSym f x := by
  rw [← Spin.spinSym_cube u f hrel x]; congr 1; ring

theorem Spin.spinT_mul (s : ZMod p) :
    spinT (u : ZMod p) f ((u : ZMod p) * s) = spinT (u : ZMod p) f s := by
  have h : pafG (spinG f) ((u : ZMod p) ^ 2 * ((u : ZMod p) * s)) = pafG (spinG f) s := by
    rw [← Spin.pafG_inv (Spin.spinG_cube u f hrel) s, Units.val_pow_eq_pow_val]; congr 1; ring
  unfold spinT
  rw [h, ← mul_assoc, ← sq]; ring

/-- The sum of the four PAFs off zero, before any use of the GS condition. -/
theorem Spin.gs_sum_eq {s : ZMod p} (hs : s ≠ 0) :
    ∑ i, pafG (f i) s = spinT (u : ZMod p) f s + (f 0 0 * spinSym f s +
      f 1 0 * spinSym f ((u : ZMod p) ^ 2 * s) + f 2 0 * spinSym f ((u : ZMod p) * s)) +
      pafG (f 3) s := by
  have p0 := Spin.pafG_add_delta (f := f 0) (g := spinG f) (fun x hx => (Spin.spinG_ne f hx).symm)
    (Spin.spinG_zero f) hs
  have p1 := Spin.pafG_add_delta (f := f 1)
    (g := fun x => spinG f (((u ^ 2 : (ZMod p)ˣ) : ZMod p) * x))
    (fun x hx => Spin.block_one u f hrel hx) (by simp [Spin.spinG_zero]) hs
  have p2 := Spin.pafG_add_delta (f := f 2) (g := fun x => spinG f ((u : ZMod p) * x))
    (fun x hx => Spin.block_two u f hrel hx) (by simp [Spin.spinG_zero]) hs
  rw [Spin.pafG_dilate] at p1 p2
  rw [Fin.sum_univ_four, p0, p1, p2]
  unfold spinT spinSym
  simp only [Units.val_pow_eq_pow_val, mul_neg]
  ring

end offzero

/-- Mixed case: `G` is `U`-invariant, `G(ux) = G(x)` for every `x`.



-/
theorem propR_G_inv (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) (h3 : 3 ∣ orderOf u)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (hrel : SpinOffZero u f)
    (hmix : ¬ (f 0 0 = f 1 0 ∧ f 1 0 = f 2 0)) :
    ∀ x : ZMod p, spinSym f ((u : ZMod p) * x) = spinSym f x := by
  intro x
  by_cases hx : x = 0
  · subst hx; rw [mul_zero]
  have h1 := Spin.unit_mul_ne u hx
  have h2 := Spin.unit_mul_ne u h1
  have e : (u : ZMod p) ^ 2 * x = (u : ZMod p) * ((u : ZMod p) * x) := by ring
  have k0 := Spin.gs_sum_eq u f hrel hx
  have k1 := Spin.gs_sum_eq u f hrel h1
  have k2 := Spin.gs_sum_eq u f hrel h2
  rw [hf.2 _ hx, e] at k0
  rw [hf.2 _ h1, Spin.spinT_mul u f hrel, Spin.paf_three_mul u f hrel, ← e, Spin.spinSym_sq_mul u f hrel] at k1
  rw [hf.2 _ h2, Spin.spinT_mul u f hrel, Spin.spinT_mul u f hrel, Spin.paf_three_mul u f hrel,
    Spin.paf_three_mul u f hrel, Spin.spinSym_sq_mul u f hrel, ← e, Spin.spinSym_mul_sq u f hrel, e] at k2
  rw [e] at k1
  have e0 := hf.1 0 0
  have e1 := hf.1 1 0
  have e2 := hf.1 2 0
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    rw [e0, e1, e2] at k0 k1 k2 hmix <;> first
    | exact absurd ⟨rfl, rfl⟩ hmix
    | linarith

/-- Mixed case: for four `±1` blocks with the off-zero relation, the GS condition
is equivalent to `T(s) + eps G(s) + PAF_{f₄}(s) = 0` for all `s ≠ 0`, `eps = e₁ + e₂ + e₃`.
`IsGSQuad` is not assumed: it is the left side of the equivalence.

-/
theorem propR_gs_iff (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) (h3 : 3 ∣ orderOf u)
    (f : Fin 4 → ZMod p → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1) (hrel : SpinOffZero u f)
    (hmix : ¬ (f 0 0 = f 1 0 ∧ f 1 0 = f 2 0)) :
    IsGSQuad f ↔ ∀ s : ZMod p, s ≠ 0 →
      spinT (u : ZMod p) f s + (f 0 0 + f 1 0 + f 2 0) * spinSym f s + pafG (f 3) s = 0 := by
  constructor
  · intro hf s hs
    have hG := propR_G_inv hp2 u hodd h3 f hf hrel hmix
    have k := Spin.gs_sum_eq u f hrel hs
    have e : (u : ZMod p) ^ 2 * s = (u : ZMod p) * ((u : ZMod p) * s) := by ring
    rw [hf.2 s hs, e, hG, hG] at k
    linarith
  · intro h
    refine ⟨hpm, fun s hs => ?_⟩
    have h1 := Spin.unit_mul_ne u hs
    have h2 := Spin.unit_mul_ne u h1
    have e : (u : ZMod p) ^ 2 * s = (u : ZMod p) * ((u : ZMod p) * s) := by ring
    have k0 := h _ hs
    have k1 := h _ h1
    have k2 := h _ h2
    rw [Spin.spinT_mul u f hrel, Spin.paf_three_mul u f hrel] at k1
    rw [Spin.spinT_mul u f hrel, Spin.spinT_mul u f hrel, Spin.paf_three_mul u f hrel,
      Spin.paf_three_mul u f hrel] at k2
    rw [Spin.gs_sum_eq u f hrel hs, e]
    rcases (propR_values f hpm).2 hmix with he | he
    · rw [he] at k0 k1 k2
      have a1 : spinSym f ((u : ZMod p) * s) = spinSym f s := by linarith
      have a2 : spinSym f ((u : ZMod p) * ((u : ZMod p) * s)) = spinSym f s := by linarith
      rw [a1, a2]; linear_combination k0 + spinSym f s * he
    · rw [he] at k0 k1 k2
      have a1 : spinSym f ((u : ZMod p) * s) = spinSym f s := by linarith
      have a2 : spinSym f ((u : ZMod p) * ((u : ZMod p) * s)) = spinSym f s := by linarith
      rw [a1, a2]; linear_combination k0 + spinSym f s * he

/-- Row sums of the three blocks of the cycle: `aᵢ = eᵢ + ∑ g`. -/
theorem Spin.rs_blocks (u : (ZMod p)ˣ) (f : Fin 4 → ZMod p → ℤ) (hrel : SpinOffZero u f) :
    ∀ i : Fin 4, i ≠ 3 → rs (f i) = f i 0 + rs (spinG f) := by
  have key : ∀ (a g : ZMod p → ℤ), (∀ x, x ≠ 0 → a x = g x) → g 0 = 0 → rs a = a 0 + rs g := by
    intro a g h hg
    have h1 : ∀ x, a x = (if x = 0 then a 0 else 0) + g x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [hg]
      · simp [hx, h x hx]
    unfold rs
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib,
      Finset.sum_ite_eq' univ (0 : ZMod p)]
    simp
  have k0 := key (f 0) (spinG f) (fun x hx => (Spin.spinG_ne f hx).symm) (Spin.spinG_zero f)
  have k1 := key (f 1) (fun x => spinG f (((u ^ 2 : (ZMod p)ˣ) : ZMod p) * x))
    (fun x hx => Spin.block_one u f hrel hx) (by simp [Spin.spinG_zero])
  have k2 := key (f 2) (fun x => spinG f ((u : ZMod p) * x))
    (fun x hx => Spin.block_two u f hrel hx) (by simp [Spin.spinG_zero])
  rw [← rowSum_perm (u ^ 2) (fun x => spinG f (((u ^ 2 : (ZMod p)ˣ) : ZMod p) * x)) (spinG f)
    (fun x => rfl)] at k1
  rw [← rowSum_perm u (fun x => spinG f ((u : ZMod p) * x)) (spinG f) (fun x => rfl)] at k2
  intro i hi
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact absurd rfl hi

/-- For `u` of odd order `h`, `-u` has order `2h`. -/
theorem Spin.orderOf_neg_unit (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) :
    orderOf (-u) = 2 * orderOf u := by
  have h1 : orderOf (-1 : (ZMod p)ˣ) = 2 := by
    rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ZMod.ringChar_zmod_n]
    simp [hp2]
  have h2 : (-u) = (-1) * u := by rw [neg_one_mul]
  rw [h2, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h1]
  rw [h1]
  exact Nat.coprime_two_left.mpr hodd

/-- `G` invariant under `u` gives `∑ g = 2 h W`, `|W| ≤ m'`, where
`p = 2 h m' + 1`. `G` is the sum of two `±1` functions invariant under `⟨-u⟩` (order `2h`), and
`rowSum_inv` applies to each. -/
theorem Spin.sum_spinG_of_inv (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) {m : ℕ}
    (hm : p = 2 * orderOf u * m + 1) (f : Fin 4 → ZMod p → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hG : ∀ x : ZMod p, spinSym f ((u : ZMod p) * x) = spinSym f x) :
    ∃ W : ℤ, rs (spinG f) = 2 * orderOf u * W ∧ |W| ≤ m := by
  have hc : Fintype.card (ZMod p) = Nat.card (Subgroup.zpowers (-u)) * m + 1 := by
    rw [ZMod.card, Nat.card_zpowers, Spin.orderOf_neg_unit hp2 u hodd]; exact hm
  have hsym : ∀ x, spinSym f (((-u : (ZMod p)ˣ) : ZMod p) * x) = spinSym f x := by
    intro x
    rw [← hG x]
    unfold spinSym
    rw [Units.val_neg, neg_mul, neg_neg, add_comm]
  have hsr := semiregular_units (Subgroup.zpowers (-u))
  have hv := (propR_values f hpm).1
  let a : ZMod p → ℤ := fun x => if 0 ≤ spinSym f x then 1 else -1
  let b : ZMod p → ℤ := fun x => if spinSym f x = 2 then 1 else -1
  have ha : ∀ x, a x = 1 ∨ a x = -1 := fun x => by simp only [a]; split_ifs <;> simp
  have hb : ∀ x, b x = 1 ∨ b x = -1 := fun x => by simp only [b]; split_ifs <;> simp
  have hab : ∀ x, a x + b x = spinSym f x := by
    intro x
    simp only [a, b]
    rcases hv x with h | h | h <;> rw [h] <;> norm_num
  have h0 : spinSym f 0 = 0 := by simp [spinSym, Spin.spinG_zero]
  have a0 : a 0 = 1 := by simp [a, h0]
  have b0 : b 0 = -1 := by simp [b, h0]
  obtain ⟨s, s1, s2, s3⟩ := rowSum_inv hsr hc ha ((isInv_units_iff _ a).2
    (Spin.inv_zpowers fun x => by simp only [a, hsym]))
  obtain ⟨t, t1, t2, t3⟩ := rowSum_inv hsr hc hb ((isInv_units_iff _ b).2
    (Spin.inv_zpowers fun x => by simp only [b, hsym]))
  have hsum : rs a + rs b = 2 * rs (spinG f) := by
    have h1 : ∑ x, spinG f (-x) = ∑ x, spinG f x := Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
    unfold rs
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hab x]
    unfold spinSym
    rw [Finset.sum_add_distrib, h1]; ring
  obtain ⟨W, hW⟩ : ∃ W, s + t = 2 * W := by
    have d1 := Int.modEq_iff_dvd.mp s3
    have d2 := Int.modEq_iff_dvd.mp t3
    exact ⟨(s + t) / 2, by omega⟩
  refine ⟨W, ?_, ?_⟩
  · rw [s1, t1, a0, b0, Nat.card_zpowers, Spin.orderOf_neg_unit hp2 u hodd] at hsum
    push_cast at hsum
    have h2 : 2 * rs (spinG f) = 2 * (2 * orderOf u * W) := by
      linear_combination (2 * (orderOf u : ℤ)) * hW - hsum
    exact mul_left_cancel₀ two_ne_zero h2
  · rw [abs_le] at s2 t2 ⊢
    constructor <;> omega

/-- Mixed case, `p = h m + 1`. The sum of `g` is `2hW` with `W` an integer,
`|W| ≤ m/2`; the row sums are `aᵢ = eᵢ + 2hW` (`i = 1, 2, 3`) and `b = a₄ = e₄ + h t` with `t` even.
So all four row sums are `±1 (mod 2h)`, `h` passes for `p`, and `p ≥ h² - h + 1`.


-/
theorem propR_rowSums (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) (h3 : 3 ∣ orderOf u)
    {m : ℕ} (hm : p = orderOf u * m + 1)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (hrel : SpinOffZero u f)
    (hmix : ¬ (f 0 0 = f 1 0 ∧ f 1 0 = f 2 0)) :
    (∃ W : ℤ, rs (spinG f) = 2 * orderOf u * W ∧ 2 * |W| ≤ m ∧
        ∀ i : Fin 4, i ≠ 3 → rs (f i) = f i 0 + 2 * orderOf u * W) ∧
      (∃ t : ℤ, rs (f 3) = f 3 0 + orderOf u * t ∧ Even t) ∧
      (∀ i, rs (f i) ≡ 1 [ZMOD 2 * (orderOf u : ℤ)] ∨
        rs (f i) ≡ -1 [ZMOD 2 * (orderOf u : ℤ)]) ∧
      Passes p (orderOf u) ∧
      (orderOf u : ℤ) ^ 2 - orderOf u + 1 ≤ p := by
  have hG := propR_G_inv hp2 u hodd h3 f hf hrel hmix
  have hhpos : 0 < orderOf u := hodd.pos
  have hmev : Even m := by
    have h1 : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    rw [hm] at h1
    have h2 : Even (orderOf u * m) := by
      by_contra h
      exact (Nat.not_odd_iff_even.mpr (Nat.not_even_iff_odd.mp h).add_one) h1
    exact (Nat.even_mul.mp h2).resolve_left (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨m', hm'⟩ := hmev
  obtain ⟨W, hW, hWle⟩ := Spin.sum_spinG_of_inv hp2 u hodd (m := m') (hm.trans (by rw [hm']; ring)) f hf.1 hG
  have hrs := Spin.rs_blocks u f hrel
  obtain ⟨t, ht, htm⟩ := Spin.rowSum_gen hm (hf.1 3) (Spin.block_three u f hrel)
  have htev : Even t := by
    have := Int.modEq_iff_dvd.mp htm
    rw [even_iff_two_dvd]; omega
  have hW3 : ∀ i : Fin 4, i ≠ 3 → rs (f i) = f i 0 + 2 * orderOf u * W := fun i hi => by
    rw [hrs i hi, hW]
  have hs : ∃ s : Fin 4 → ℤ, ∀ i, rs (f i) = f i 0 + orderOf u * s i ∧ Even (s i) := by
    refine ⟨fun i => if i = 3 then t else 2 * W, fun i => ?_⟩
    by_cases hi : i = 3
    · subst hi; simpa using ⟨ht, htev⟩
    · simp only [hi, ite_false]
      exact ⟨by rw [hW3 i hi]; ring, even_two_mul W⟩
  obtain ⟨s, hs⟩ := hs
  have hmod : ∀ i, rs (f i) ≡ 1 [ZMOD 2 * (orderOf u : ℤ)] ∨
      rs (f i) ≡ -1 [ZMOD 2 * (orderOf u : ℤ)] := by
    intro i
    obtain ⟨h1, k, hk⟩ := hs i
    have h2 : rs (f i) ≡ f i 0 [ZMOD 2 * (orderOf u : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨-k, ?_⟩
      rw [h1, hk]; ring
    rcases hf.1 i 0 with h0 | h0 <;> rw [h0] at h2
    · exact Or.inl h2
    · exact Or.inr h2
  have hsq := Spin.sum_sq_rs_zmod hf
  have hpz : (p : ℤ) = orderOf u * m + 1 := by exact_mod_cast hm
  have hhz : (0 : ℤ) < orderOf u := by exact_mod_cast hhpos
  have hm1 : (1 : ℤ) ≤ m := by
    have h1 : 1 < p := (Fact.out : p.Prime).one_lt
    have h2 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
    exact_mod_cast Nat.pos_of_ne_zero h2
  have hbound : (orderOf u : ℤ) - 1 ≤ m := by
    refine four_terms_bound (h := orderOf u) (m := m) (by omega) hm1 ?_ (fun i => f i 0) s
      (fun i => hf.1 i 0) ?_ ?_
    · exact Even.mul_left ⟨(m' : ℤ), by rw [hm']; push_cast; ring⟩ _
    · intro i
      obtain ⟨k, hk⟩ := (hs i).2
      refine Int.modEq_iff_dvd.mpr ⟨m' - k, ?_⟩
      rw [hk, hm']; push_cast; ring
    · have h1 : ∀ i, rs (f i) ^ 2 =
          1 + (orderOf u : ℤ) * ((orderOf u : ℤ) * s i ^ 2 + 2 * f i 0 * s i) := by
        intro i
        rw [(hs i).1]; linear_combination Spin.pm_mul_self (hf.1 i 0)
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum, hpz]
        at hsq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq
      refine mul_left_cancel₀ hhz.ne' ?_
      push_cast at hsq
      linarith
  refine ⟨⟨W, hW, ?_, hW3⟩, ⟨t, ht, htev⟩, hmod, ⟨fun i => rs (f i), hmod, hsq⟩, ?_⟩
  · rw [hm']; push_cast; linarith
  · rw [hpz]; nlinarith

/-- Mixed case, `W` as in (iii) (`∑ g = 2hW`):
`3(2hW)² + 2 eps (2hW) + 3 + b² = 4p`; the three `|aᵢ|`, `i ≤ 3`, are equal exactly when `W = 0`, and
then `3 + b² = 4p`.

-/
theorem propR_identity (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hodd : Odd (orderOf u)) (h3 : 3 ∣ orderOf u)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (hrel : SpinOffZero u f)
    (hmix : ¬ (f 0 0 = f 1 0 ∧ f 1 0 = f 2 0))
    (W : ℤ) (hW : rs (spinG f) = 2 * orderOf u * W) :
    3 * (2 * orderOf u * W) ^ 2 + 2 * (f 0 0 + f 1 0 + f 2 0) * (2 * orderOf u * W) + 3 +
        rs (f 3) ^ 2 = 4 * p ∧
      ((|rs (f 0)| = |rs (f 1)| ∧ |rs (f 1)| = |rs (f 2)|) ↔ W = 0) ∧
      (W = 0 → 3 + rs (f 3) ^ 2 = 4 * p) := by
  have hrs := Spin.rs_blocks u f hrel
  have r0 := hrs 0 (by decide)
  have r1 := hrs 1 (by decide)
  have r2 := hrs 2 (by decide)
  rw [hW] at r0 r1 r2
  have hsq := Spin.sum_sq_rs_zmod hf
  rw [Fin.sum_univ_four, r0, r1, r2] at hsq
  have q0 := Spin.pm_mul_self (hf.1 0 0)
  have q1 := Spin.pm_mul_self (hf.1 1 0)
  have q2 := Spin.pm_mul_self (hf.1 2 0)
  have key : 3 * (2 * (orderOf u : ℤ) * W) ^ 2 +
      2 * (f 0 0 + f 1 0 + f 2 0) * (2 * orderOf u * W) + 3 + rs (f 3) ^ 2 = 4 * p := by
    linear_combination hsq - q0 - q1 - q2
  refine ⟨key, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hh : (2 * (orderOf u : ℤ)) ≠ 0 := by
      have : (0 : ℤ) < orderOf u := by exact_mod_cast hodd.pos
      omega
    refine (mul_eq_zero.mp (?_ : 2 * (orderOf u : ℤ) * W = 0)).resolve_left hh
    obtain ⟨h1, h2⟩ := h
    rw [r0, r1, abs_eq_abs] at h1
    rw [r1, r2, abs_eq_abs] at h2
    have e0 := hf.1 0 0
    have e1 := hf.1 1 0
    have e2 := hf.1 2 0
    generalize 2 * (orderOf u : ℤ) * W = X at h1 h2
    omega
  · subst h
    have habs : ∀ i, |f i 0| = 1 := fun i => by rcases hf.1 i 0 with h | h <;> rw [h] <;> rfl
    rw [r0, r1, r2, mul_zero, add_zero, add_zero, add_zero, habs, habs, habs]
    exact ⟨rfl, rfl⟩
  · subst h
    linear_combination key

end propR

/-! ### Counterexamples A and B (p = 31, u = 5, h = 3)

Entries are listed for `x = 0, 1, ..., 30`.
`seqA1 .. seqA4` are `f_1 .. f_4` of A, that is blocks `0 .. 3` here; likewise for B. -/

/-- `f_1` of A (block 0), entries for `x = 0, ..., 30`. -/
def seqA1 : List ℤ :=
  [1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1,
    1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1]

/-- `f_2` of A (block 1), entries for `x = 0, ..., 30`. -/
def seqA2 : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1,
    1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1]

/-- `f_3` of A (block 2), entries for `x = 0, ..., 30`. -/
def seqA3 : List ℤ :=
  [-1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1,
    -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1]

/-- `f_4` of A (block 3), entries for `x = 0, ..., 30`. -/
def seqA4 : List ℤ :=
  [1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1,
    1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1]

/-- The four sequences of Counterexample A: row `i` is the
`f_{i+1}`. -/
def rowsA : Fin 4 → List ℤ := ![seqA1, seqA2, seqA3, seqA4]

/-- As four functions on `ZMod 31`: entry `x.val` of row `i`. (The fallback
`0` of `List.getD` is never used: every row has 31 entries and `x.val < 31`.) -/
def ceA : Fin 4 → ZMod 31 → ℤ := fun i x => (rowsA i).getD (ZMod.val x) 0

/-- `f_1` of B (block 0), entries for `x = 0, ..., 30`. -/
def seqB1 : List ℤ :=
  [-1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1,
    -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1]

/-- `f_2` of B (block 1), entries for `x = 0, ..., 30`. -/
def seqB2 : List ℤ :=
  [-1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1,
    -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1]

/-- `f_3` of B (block 2), entries for `x = 0, ..., 30`. -/
def seqB3 : List ℤ :=
  [1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1,
    -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1]

/-- `f_4` of B (block 3), entries for `x = 0, ..., 30`. -/
def seqB4 : List ℤ :=
  [-1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1,
    1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1]

/-- The four sequences of Counterexample B: row `i` is the
`f_{i+1}`. -/
def rowsB : Fin 4 → List ℤ := ![seqB1, seqB2, seqB3, seqB4]

/-- As four functions on `ZMod 31`. -/
def ceB : Fin 4 → ZMod 31 → ℤ := fun i x => (rowsB i).getD (ZMod.val x) 0

/-- `ceA` is a GS quadruple over `Z_31`; `5` has order 3 (`5³ = 1`, `5 ≠ 1`,
3 prime); for every `x ≠ 0`, `f₂(5x) = f₁(x)`, `f₃(5x) = f₂(x)`, `f₁(5x) = f₃(x)`, `f₄(5x) = f₄(x)`;
`fᵢ(0) = (1, 1, -1, 1)`, so the same relation fails at `x = 0`; the row sums are `(7, 7, 5, 1)`.
`by decide +kernel` (all six conjuncts are decidable; split with `refine ⟨?_, ?_, ...⟩` if one
kernel call is too slow). -/
theorem counterexample_A :
    IsGSQuad ceA ∧
    ((5 : ZMod 31) ^ 3 = 1 ∧ (5 : ZMod 31) ≠ 1) ∧
    (∀ x : ZMod 31, x ≠ 0 →
      ceA 1 (5 * x) = ceA 0 x ∧ ceA 2 (5 * x) = ceA 1 x ∧
        ceA 0 (5 * x) = ceA 2 x ∧ ceA 3 (5 * x) = ceA 3 x) ∧
    (ceA 0 0 = 1 ∧ ceA 1 0 = 1 ∧ ceA 2 0 = -1 ∧ ceA 3 0 = 1) ∧
    ¬ (ceA 1 (5 * 0) = ceA 0 0 ∧ ceA 2 (5 * 0) = ceA 1 0 ∧ ceA 0 (5 * 0) = ceA 2 0) ∧
    (rs (ceA 0) = 7 ∧ rs (ceA 1) = 7 ∧ rs (ceA 2) = 5 ∧ rs (ceA 3) = 1) := by
  decide +kernel

/-- The same for `ceB`: `fᵢ(0) = (-1, -1, 1, -1)`, row sums `(5, 5, 7, 5)`.
`by decide +kernel`. -/
theorem counterexample_B :
    IsGSQuad ceB ∧
    ((5 : ZMod 31) ^ 3 = 1 ∧ (5 : ZMod 31) ≠ 1) ∧
    (∀ x : ZMod 31, x ≠ 0 →
      ceB 1 (5 * x) = ceB 0 x ∧ ceB 2 (5 * x) = ceB 1 x ∧
        ceB 0 (5 * x) = ceB 2 x ∧ ceB 3 (5 * x) = ceB 3 x) ∧
    (ceB 0 0 = -1 ∧ ceB 1 0 = -1 ∧ ceB 2 0 = 1 ∧ ceB 3 0 = -1) ∧
    ¬ (ceB 1 (5 * 0) = ceB 0 0 ∧ ceB 2 (5 * 0) = ceB 1 0 ∧ ceB 0 (5 * 0) = ceB 2 0) ∧
    (rs (ceB 0) = 5 ∧ rs (ceB 1) = 5 ∧ rs (ceB 2) = 7 ∧ rs (ceB 3) = 5) := by
  decide +kernel

/-- The conclusion of `spin_form` (case `3 ∣ orderOf u`)
fails for a GS quadruple that satisfies its hypotheses only off zero: there are a unit `u` of order 3
in `Z_31` and a GS quadruple with `SpinOffZero u f` whose three cycle row sums do not have equal
absolute values and for which `3a² + b² = 4p` fails for both values of `a` (A: `148` and `76`,
against `4p = 124`).
-/
theorem spin_offZero_false : ∃ (u : (ZMod 31)ˣ) (f : Fin 4 → ZMod 31 → ℤ),
    orderOf u = 3 ∧ IsGSQuad f ∧ SpinOffZero u f ∧
      |rs (f 1)| ≠ |rs (f 2)| ∧
      3 * rs (f 0) ^ 2 + rs (f 3) ^ 2 ≠ 4 * 31 ∧ 3 * rs (f 2) ^ 2 + rs (f 3) ^ 2 ≠ 4 * 31 := by
  let u : (ZMod 31)ˣ := ⟨5, 25, by decide +kernel, by decide +kernel⟩
  have hu : (u : ZMod 31) = 5 := rfl
  obtain ⟨h1, ⟨h2, h3⟩, h4, -, -, r0, r1, r2, r3⟩ := counterexample_A
  refine ⟨u, ceA, ?_, h1, ?_, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime (Units.ext ?_) fun h => h3 ?_
    · rw [Units.val_pow_eq_pow_val, hu, h2, Units.val_one]
    · rw [← hu, h, Units.val_one]
  · exact h4
  · rw [r1, r2]; decide
  · rw [r0, r3]; decide
  · rw [r2, r3]; decide

/-! ### Negative controls and Proposition R on the two examples -/

/-- One entry flipped: block `i₀` at `x₀`. -/
def flipAt (f : Fin 4 → ZMod 31 → ℤ) (i₀ : Fin 4) (x₀ : ZMod 31) : Fin 4 → ZMod 31 → ℤ :=
  fun i x => if i = i₀ ∧ x = x₀ then -f i x else f i x

/-- The checks can fail: flipping `f₃(0)`
(block 2) in A or in B breaks the GS property (an off-zero PAF sum becomes `±4`); flipping `f₄(7)`
(block 3) breaks the invariance of the fourth block. `by decide +kernel`. -/
theorem counterexample_controls :
    ¬ IsGSQuad (flipAt ceA 2 0) ∧ ¬ IsGSQuad (flipAt ceB 2 0) ∧
    ¬ (∀ x : ZMod 31, x ≠ 0 → (flipAt ceA 3 7) 3 (5 * x) = (flipAt ceA 3 7) 3 x) ∧
    ¬ (∀ x : ZMod 31, x ≠ 0 → (flipAt ceB 3 7) 3 (5 * x) = (flipAt ceB 3 7) 3 x) := by
  decide +kernel

/-- A is mixed with `eps = 1`; `G` is invariant under `x ↦ 5x` (i);
the identity of (ii) holds off zero; the sum of `g` is `6 = 2 · 3 · 1`, so `W = 1 ≠ 0` (iii); and
`3 · 6² + 2 · 1 · 6 + 3 + 1² = 124 = 4 · 31` (iv). This is also a test of the definitions `spinG`,
`spinSym`, `spinT` on real data. `by decide +kernel`. -/
theorem propR_instance_A :
    ¬ (ceA 0 0 = ceA 1 0 ∧ ceA 1 0 = ceA 2 0) ∧ ceA 0 0 + ceA 1 0 + ceA 2 0 = 1 ∧
    (∀ x : ZMod 31, spinSym ceA (5 * x) = spinSym ceA x) ∧
    (∀ s : ZMod 31, s ≠ 0 →
      spinT (5 : ZMod 31) ceA s + (ceA 0 0 + ceA 1 0 + ceA 2 0) * spinSym ceA s +
        pafG (ceA 3) s = 0) ∧
    rs (spinG ceA) = 6 ∧
    3 * rs (spinG ceA) ^ 2 + 2 * (ceA 0 0 + ceA 1 0 + ceA 2 0) * rs (spinG ceA) + 3 +
      rs (ceA 3) ^ 2 = 4 * 31 := by
  decide +kernel

/-- B is mixed with `eps = -1`; (i) and (ii) as for A; the sum of `g`
is `6`, so `W = 1`; `3 · 6² - 2 · 6 + 3 + 5² = 124` (iv). `by decide +kernel`. -/
theorem propR_instance_B :
    ¬ (ceB 0 0 = ceB 1 0 ∧ ceB 1 0 = ceB 2 0) ∧ ceB 0 0 + ceB 1 0 + ceB 2 0 = -1 ∧
    (∀ x : ZMod 31, spinSym ceB (5 * x) = spinSym ceB x) ∧
    (∀ s : ZMod 31, s ≠ 0 →
      spinT (5 : ZMod 31) ceB s + (ceB 0 0 + ceB 1 0 + ceB 2 0) * spinSym ceB s +
        pafG (ceB 3) s = 0) ∧
    rs (spinG ceB) = 6 ∧
    3 * rs (spinG ceB) ^ 2 + 2 * (ceB 0 0 + ceB 1 0 + ceB 2 0) * rs (spinG ceB) + 3 +
      rs (ceB 3) ^ 2 = 4 * 31 := by
  decide +kernel

/-! ### The GS conjunct through bit masks (lean/HC/Certificate.lean)

Extra statements: a second way to check
`IsGSQuad ceA` and `IsGSQuad ceB`, with bit masks. Bit `x` of
mask `i` is set iff entry `x` of block `i` is `-1`. -/

/-- Masks of Counterexample A (blocks 0 to 3). -/
def masksA : Fin 4 → ℕ := ![164023048, 432204544, 163801865, 585806894]

/-- Masks of Counterexample B (blocks 0 to 3). -/
def masksB : Fin 4 → ℕ := ![269984665, 278258329, 274063768, 552752017]

/-- **[masks, A]** `ceA` is the decoding of `masksA`, and the Bool checker of
lean/HC/T3/Checker.lean accepts the four masks at lags `1 .. 15`. `by decide +kernel`.
Use: `isGSQuad_zmod_iff`, `HC.Cert.ofMask_pm`, `HC.T3.pafSum_of_lagsOK` (after `funext` to rewrite
`ceA i` as `HC.Cert.ofMask 31 (masksA i)`). -/
theorem ceA_masks :
    (∀ (i : Fin 4) (x : ZMod 31), ceA i x = HC.Cert.ofMask 31 (masksA i) x) ∧
      HC.T3.lagsOK 31 (masksA 0) (masksA 1) (masksA 2) (masksA 3) (31 / 2) = true := by
  decide +kernel

/-- **[masks, B]** The same for `ceB` and `masksB`. `by decide +kernel`. -/
theorem ceB_masks :
    (∀ (i : Fin 4) (x : ZMod 31), ceB i x = HC.Cert.ofMask 31 (masksB i) x) ∧
      HC.T3.lagsOK 31 (masksB 0) (masksB 1) (masksB 2) (masksB 3) (31 / 2) = true := by
  decide +kernel

end Obst2
end HC
