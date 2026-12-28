/-
Lemmas named `mixedAux_*` are local helpers.

Layer F: Theorem 2 (i)-(iv) over a general (G, U), cases (a)-(d) over Z_p, Theorem 2(c'), and the remark on the
off-zero relation (negative control below).



Over Z_p with U = ⟨u⟩ the action on blocks is given by the image `σ` of the generator, with
`σ ^ orderOf u = 1` (this is what makes `k ↦ σ^k` an action of U; without it, a 3-cycle would not
force `3 ∣ h`). The relation is asked at every `x`, zero included.


What happens to case (c) when the relation is asked only off zero
(Counterexamples A and B at p = 31, Proposition R) is in Counterexample.lean.
-/
import HC.Obst2.Bound

open Finset

namespace HC
namespace Obst2

/-! ### Theorem 2 (i)-(iv), general (G, U) -/

section general

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {U : Type*} [Group U] [Finite U] [DistribMulAction U G]

/-- Stabiliser of block `i` for an action `π` of `U` on the four indices.

-/
def stab (π : U →* Equiv.Perm (Fin 4)) (i : Fin 4) : Subgroup U :=
  (MulAction.stabilizer (Equiv.Perm (Fin 4)) i).comap π

/-- `U` permutes the blocks by `π` up to signs `e u i = ±1`:
`f (π u i) (u • x) = e u i * f i x` for all `u`, `i` and all `x` (zero included). -/
def SignedPermRel (π : U →* Equiv.Perm (Fin 4)) (e : U → Fin 4 → ℤ) (f : Fin 4 → G → ℤ) : Prop :=
  (∀ u i, e u i = 1 ∨ e u i = -1) ∧ ∀ (u : U) (i : Fin 4) (x : G), f (π u i) (u • x) = e u i * f i x

theorem mixedAux_pm_mul_self {a : ℤ} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- The signs are forced: `e u i = f (π u i) 0 * f i 0`. -/
theorem mixed_sign {π : U →* Equiv.Perm (Fin 4)} {e : U → Fin 4 → ℤ} {f : Fin 4 → G → ℤ}
    (hf : IsGSQuad f) (hrel : SignedPermRel π e f) : ∀ u i, e u i = f (π u i) 0 * f i 0 := by
  intro u i
  have h := hrel.2 u i 0
  rw [smul_zero] at h
  rw [h, mul_assoc, mixedAux_pm_mul_self (hf.1 i 0), mul_one]

/-- `gᵢ = fᵢ(0) fᵢ` is again a GS quadruple and satisfies the relation
with all signs `+1`. -/
theorem mixed_normalize {π : U →* Equiv.Perm (Fin 4)} {e : U → Fin 4 → ℤ} {f : Fin 4 → G → ℤ}
    (hf : IsGSQuad f) (hrel : SignedPermRel π e f) :
    IsGSQuad (fun i x => f i 0 * f i x) ∧
      SignedPermRel π (fun _ _ => 1) (fun i x => f i 0 * f i x) := by
  refine ⟨⟨fun i x => ?_, fun s hs => ?_⟩, fun _ _ => Or.inl rfl, fun u i x => ?_⟩
  · rcases hf.1 i 0 with h | h <;> rcases hf.1 i x with h' | h' <;> simp [h, h']
  · rw [← hf.2 s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pafG
    refine Finset.sum_congr rfl fun x _ => ?_
    linear_combination (f i x * f i (x + s)) * mixedAux_pm_mul_self (hf.1 i 0)
  · show f (π u i) 0 * f (π u i) (u • x) = 1 * (f i 0 * f i x)
    rw [hrel.2 u i x, mixed_sign hf hrel u i]
    linear_combination (f i 0 * f i x) * mixedAux_pm_mul_self (hf.1 (π u i) 0)

/-- `a_{π u i} = e u i · a_i`. -/
theorem mixed_rowSum {π : U →* Equiv.Perm (Fin 4)} {e : U → Fin 4 → ℤ} {f : Fin 4 → G → ℤ}
    (hrel : SignedPermRel π e f) : ∀ u i, rs (f (π u i)) = e u i * rs (f i) := by
  intro u i
  rw [rs_smul u (fun x => e u i * f i x) (f (π u i)) (fun x => hrel.2 u i x)]
  unfold rs
  rw [Finset.mul_sum]

/-- Each block is invariant under its stabiliser.
-/
theorem mixed_stab_inv {π : U →* Equiv.Perm (Fin 4)} {e : U → Fin 4 → ℤ} {f : Fin 4 → G → ℤ}
    (hf : IsGSQuad f) (hrel : SignedPermRel π e f) (i : Fin 4) : IsInv (stab π i) (f i) := by
  rintro ⟨u, hu⟩ x
  have hu' : π u i = i := hu
  have h := hrel.2 u i x
  rw [mixed_sign hf hrel u i, hu', mixedAux_pm_mul_self (hf.1 i 0), one_mul] at h
  exact h

/-- `G` of odd order, `U` semiregular: `aᵢ = fᵢ(0) + hᵢ sᵢ` with
`sᵢ ≡ (n - 1)/hᵢ (mod 2)`, `hᵢ = |Uᵢ|`. (The quotient is written `mᵢ` with `n - 1 = hᵢ mᵢ`.)
 -/
theorem mixed_stab_rowSum (hodd : Odd (Fintype.card G)) (hsr : Semiregular U G)
    {π : U →* Equiv.Perm (Fin 4)} {e : U → Fin 4 → ℤ} {f : Fin 4 → G → ℤ}
    (hf : IsGSQuad f) (hrel : SignedPermRel π e f) (i : Fin 4) :
    ∃ s mᵢ : ℤ, (Fintype.card G : ℤ) - 1 = Nat.card (stab π i) * mᵢ ∧
      rs (f i) = f i 0 + Nat.card (stab π i) * s ∧ s ≡ mᵢ [ZMOD 2] := by
  have hsr' : Semiregular (stab π i) G := by
    rintro ⟨u, hu⟩ x hx h
    exact Subtype.ext (hsr u x hx h)
  obtain ⟨m, hm⟩ := card_eq_mul_add_one hsr'
  obtain ⟨s, h1, -, h2⟩ := rowSum_inv hsr' hm (hf.1 i) (mixed_stab_inv hf hrel i)
  exact ⟨s, m, by rw [hm]; push_cast; ring, h1, h2⟩

/-- If `aᵢ = fᵢ(0) + hᵢ sᵢ` then `∑ hᵢ sᵢ (hᵢ sᵢ + 2 fᵢ(0)) = 4(n - 1)`.
Only Lemma 1 is used. -/
theorem mixed_sum {π : U →* Equiv.Perm (Fin 4)} {f : Fin 4 → G → ℤ} (hf : IsGSQuad f)
    (s : Fin 4 → ℤ) (hs : ∀ i, rs (f i) = f i 0 + Nat.card (stab π i) * s i) :
    ∑ i, (Nat.card (stab π i) : ℤ) * s i * (Nat.card (stab π i) * s i + 2 * f i 0) =
      4 * ((Fintype.card G : ℤ) - 1) := by
  have h := sum_sq_rs hf
  have h1 : ∀ i, (Nat.card (stab π i) : ℤ) * s i * (Nat.card (stab π i) * s i + 2 * f i 0) =
      rs (f i) ^ 2 - 1 := by
    intro i
    rw [hs i]
    linear_combination -mixedAux_pm_mul_self (hf.1 i 0)
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, h]
  simp
  ring

end general

/-! ### Theorem 2 (a)-(d) over Z_p, U = ⟨u⟩ -/

section zmod

variable {p : ℕ} [Fact p.Prime]

/-- The relation for the generator `u`: `σ` is the image of `u`, so
`σ ^ orderOf u = 1`, signs `ε i = ±1`, `f (σ i) (u x) = ε i * f i x` for all `x` (zero included). -/
def GenRel (u : (ZMod p)ˣ) (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) (f : Fin 4 → ZMod p → ℤ) :
    Prop :=
  σ ^ orderOf u = 1 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i (x : ZMod p), f (σ i) ((u : ZMod p) * x) = ε i * f i x

/-- Row sums under the generator relation: `a_{σ i}² = a_i²`. -/
theorem mixedAux_genRel_rs_sq {u : (ZMod p)ˣ} {σ : Equiv.Perm (Fin 4)} {ε : Fin 4 → ℤ}
    {f : Fin 4 → ZMod p → ℤ} (hrel : GenRel u σ ε f) (i : Fin 4) :
    rs (f (σ i)) ^ 2 = rs (f i) ^ 2 := by
  rw [rowSum_perm u (fun x => ε i * f i x) (f (σ i)) (fun x => hrel.2.2 i x)]
  have h : rs (fun x => ε i * f i x) = ε i * rs (f i) := by unfold rs; rw [Finset.mul_sum]
  rw [h, mul_pow, sq (ε i), mixedAux_pm_mul_self (hrel.2.1 i), one_mul]

/-- The normalised blocks `f i 0 * f i x` follow the powers of the generator without signs. -/
theorem mixedAux_genRel_pow {u : (ZMod p)ˣ} {σ : Equiv.Perm (Fin 4)} {ε : Fin 4 → ℤ}
    {f : Fin 4 → ZMod p → ℤ} (hrel : GenRel u σ ε f) (k : ℕ) :
    ∀ i (x : ZMod p), f ((σ ^ k) i) 0 * f ((σ ^ k) i) (((u ^ k : (ZMod p)ˣ) : ZMod p) * x) =
      f i 0 * f i x := by
  induction k with
  | zero => intro i x; simp
  | succ k ih =>
    intro i x
    have h0 := hrel.2.2 ((σ ^ k) i) 0
    have h1 := hrel.2.2 ((σ ^ k) i) (((u ^ k : (ZMod p)ˣ) : ZMod p) * x)
    rw [mul_zero] at h0
    have e1 : (σ ^ (k + 1)) i = σ ((σ ^ k) i) := by rw [pow_succ', Equiv.Perm.mul_apply]
    have e2 : ((u ^ (k + 1) : (ZMod p)ˣ) : ZMod p) * x =
        (u : ZMod p) * (((u ^ k : (ZMod p)ˣ) : ZMod p) * x) := by
      rw [pow_succ', Units.val_mul, mul_assoc]
    rw [e1, e2, h0, h1, ← ih i x]
    linear_combination (f ((σ ^ k) i) 0 * f ((σ ^ k) i) (((u ^ k : (ZMod p)ˣ) : ZMod p) * x)) *
      mixedAux_pm_mul_self (hrel.2.1 ((σ ^ k) i))

/-- If `σ ^ k` fixes `i`, then block `i` is invariant under `u ^ k`. -/
theorem mixedAux_genRel_inv {u : (ZMod p)ˣ} {σ : Equiv.Perm (Fin 4)} {ε : Fin 4 → ℤ}
    {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f) (hrel : GenRel u σ ε f) {k : ℕ} {i : Fin 4}
    (hk : (σ ^ k) i = i) (x : ZMod p) :
    f i (((u ^ k : (ZMod p)ˣ) : ZMod p) * x) = f i x := by
  have h := mixedAux_genRel_pow hrel k i x
  rw [hk] at h
  have h2 := mixedAux_pm_mul_self (hf.1 i 0)
  linear_combination (f i 0) * h +
    (f i x - f i (((u ^ k : (ZMod p)ˣ) : ZMod p) * x)) * h2

/-- Invariance under `v` passes to `⟨v⟩`. -/
theorem mixedAux_inv_zpowers {v : (ZMod p)ˣ} {f : ZMod p → ℤ} (h : ∀ x, f ((v : ZMod p) * x) = f x) :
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
theorem mixedAux_rowSum_gen {v : (ZMod p)ˣ} {m : ℕ} (hm : p = orderOf v * m + 1) {f : ZMod p → ℤ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (h : ∀ x, f ((v : ZMod p) * x) = f x) :
    ∃ s : ℤ, rs f = f 0 + orderOf v * s ∧ s ≡ m [ZMOD 2] := by
  have hc : Fintype.card (ZMod p) = Nat.card (Subgroup.zpowers v) * m + 1 := by
    rw [ZMod.card, Nat.card_zpowers]; exact hm
  obtain ⟨s, h1, -, h2⟩ := rowSum_inv (semiregular_units (Subgroup.zpowers v)) hc hf
    ((isInv_units_iff _ f).2 (mixedAux_inv_zpowers h))
  rw [Nat.card_zpowers] at h1
  exact ⟨s, h1, h2⟩

theorem mixedAux_sum_sq_rs_zmod {f : Fin 4 → ZMod p → ℤ} (hf : IsGSQuad f) :
    ∑ i, rs (f i) ^ 2 = 4 * (p : ℤ) := by
  rw [sum_sq_rs hf, ZMod.card]

theorem mixedAux_orderOf_dvd_of_genRel {u : (ZMod p)ˣ} {σ : Equiv.Perm (Fin 4)} {ε : Fin 4 → ℤ}
    {f : Fin 4 → ZMod p → ℤ} (hrel : GenRel u σ ε f) : orderOf σ ∣ orderOf u :=
  orderOf_dvd_of_pow_eq_one hrel.1

/-- Order of a permutation with a one-part cycle type. -/
theorem mixedAux_orderOf_of_cycleType_single {σ : Equiv.Perm (Fin 4)} {k : ℕ} (h : σ.cycleType = {k}) :
    orderOf σ = k := by
  rw [← Equiv.Perm.lcm_cycleType, h, Multiset.lcm_singleton]; simp

theorem mixedAux_perm4_four : ∀ σ : Equiv.Perm (Fin 4), σ ^ 4 = 1 → σ ^ 2 ≠ 1 →
    σ 0 ≠ 0 ∧ σ (σ 0) ≠ 0 ∧ σ (σ 0) ≠ σ 0 ∧ σ (σ (σ 0)) ≠ 0 ∧ σ (σ (σ 0)) ≠ σ 0 ∧
      σ (σ (σ 0)) ≠ σ (σ 0) := by
  decide +kernel

theorem mixedAux_perm4_three : ∀ σ : Equiv.Perm (Fin 4), σ ^ 3 = 1 → ∀ i j, σ i ≠ i → σ j = j →
    σ (σ i) ≠ i ∧ σ (σ i) ≠ σ i ∧ j ≠ i ∧ j ≠ σ i ∧ j ≠ σ (σ i) := by
  decide +kernel

theorem mixedAux_perm4_two : ∀ σ : Equiv.Perm (Fin 4), ∀ i j k, σ i ≠ i → σ j = j → σ k = k →
    j ≠ i ∧ j ≠ σ i ∧ k ≠ i ∧ k ≠ σ i := by
  decide +kernel

theorem mixedAux_perm4_two_two : ∀ σ : Equiv.Perm (Fin 4), σ ^ 2 = 1 → (∀ i, σ i ≠ i) →
    ∀ i j, j ≠ i → j ≠ σ i → σ j ≠ i ∧ σ j ≠ σ i ∧ σ j ≠ j ∧ σ i ≠ i := by
  decide +kernel

theorem mixedAux_univ4 : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
    (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  decide +kernel

/-- A sum over the four indices, listed in any order. -/
theorem mixedAux_sum4 (g : Fin 4 → ℤ) {a b c d : Fin 4} (h1 : b ≠ a) (h2 : c ≠ a) (h3 : c ≠ b)
    (h4 : d ≠ a) (h5 : d ≠ b) (h6 : d ≠ c) : ∑ i, g i = g a + g b + g c + g d := by
  rw [mixedAux_univ4 a b c d h1 h2 h3 h4 h5 h6, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  · simpa using h6.symm
  · simpa using ⟨h3.symm, h5.symm⟩
  · simpa using ⟨h1.symm, h2.symm, h4.symm⟩

/-- One 4-cycle: impossible (`4a² = 4p` and `p` is not a square). -/
theorem no_four_cycle (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (hrel : GenRel u σ ε f)
    (hσ : σ.cycleType = {4}) : False := by
  have ho := mixedAux_orderOf_of_cycleType_single hσ
  have h4 : σ ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.1 ho.dvd
  have h2 : σ ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mixedAux_perm4_four σ h4 h2
  have hs := mixedAux_sum_sq_rs_zmod hf
  rw [mixedAux_sum4 (fun i => rs (f i) ^ 2) a1 a2 a3 a4 a5 a6] at hs
  simp only [mixedAux_genRel_rs_sq hrel] at hs
  have hsq : rs (f 0) * rs (f 0) = (p : ℤ) := by linarith
  exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible.not_isSquare
    ⟨_, hsq.symm⟩

theorem mixedAux_sum_two_sq_mod {p : ℕ} (hodd : p % 2 = 1) {a b : ℤ} (h : a ^ 2 + b ^ 2 = 2 * p) :
    p % 4 = 1 := by
  have h8 : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have hx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> simp [pow_two, Int.mul_emod, hx]
  have ha := h8 a
  have hb := h8 b
  omega

/-- Two 2-cycles: `a² + b² = 2p` for blocks `i`, `j` in different 2-cycles, hence
`p ≡ 1 (mod 4)`. -/
theorem two_two_cycles (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f) (hrel : GenRel u σ ε f)
    (hσ : σ.cycleType = {2, 2}) :
    (∀ i j, j ≠ i → j ≠ σ i → rs (f i) ^ 2 + rs (f j) ^ 2 = 2 * p) ∧ p % 4 = 1 := by
  have ho : σ ^ 2 = 1 := by
    have h : orderOf σ = 2 := by rw [← Equiv.Perm.lcm_cycleType, hσ]; decide
    rw [← h]; exact pow_orderOf_eq_one σ
  have hfix : ∀ i, σ i ≠ i := by
    have hc : σ.supportFinset.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    have hu : σ.supportFinset = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by simpa using hc)
    intro i
    exact Equiv.Perm.mem_supportFinset_iff.1 (hu ▸ Finset.mem_univ i)
  have key : ∀ i j, j ≠ i → j ≠ σ i → rs (f i) ^ 2 + rs (f j) ^ 2 = 2 * p := by
    intro i j h1 h2
    obtain ⟨b1, b2, b3, b4⟩ := mixedAux_perm4_two_two σ ho hfix i j h1 h2
    have hs := mixedAux_sum_sq_rs_zmod hf
    rw [mixedAux_sum4 (fun i => rs (f i) ^ 2) b4 h1 h2 b1 b2 b3] at hs
    simp only [mixedAux_genRel_rs_sq hrel] at hs
    linarith
  refine ⟨key, ?_⟩
  obtain ⟨j, hj0, hj1⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ σ 0 := by
    generalize σ 0 = a
    revert a
    decide
  have h := key 0 j hj0 hj1
  have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  exact mixedAux_sum_two_sq_mod hodd h

theorem mixedAux_orderOf_pow_of_eq_mul {u : (ZMod p)ˣ} {k h' : ℕ} (hk : k ≠ 0) (hh : orderOf u = k * h') :
    orderOf (u ^ k) = h' := by
  rw [orderOf_pow_of_dvd hk ⟨h', hh⟩, hh, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]

/-- Row sum of a block invariant under `u³`, `3 ∣ orderOf u`. -/
theorem mixedAux_rowSum_cube {u : (ZMod p)ˣ} {m h₃ : ℕ} (hm : p = orderOf u * m + 1)
    (hh : orderOf u = 3 * h₃) {f : ZMod p → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (h : ∀ x, f (((u ^ 3 : (ZMod p)ˣ) : ZMod p) * x) = f x) :
    ∃ s : ℤ, rs f = f 0 + h₃ * s ∧ s ≡ m [ZMOD 2] := by
  have ho := mixedAux_orderOf_pow_of_eq_mul (by norm_num) hh
  obtain ⟨s, h1, h2⟩ := mixedAux_rowSum_gen (v := u ^ 3) (m := 3 * m)
    (by rw [ho]; rw [hh] at hm; linarith) hf h
  rw [ho] at h1
  refine ⟨s, h1, h2.trans ?_⟩
  push_cast
  exact Int.modEq_iff_dvd.2 ⟨-m, by ring⟩

/-- One 3-cycle and one fixed block, `h = orderOf u`, `p = h m + 1`:
`3 ∣ h`, and for `i` moved, `j` fixed: `3aᵢ² + aⱼ² = 4p`, `aᵢ = fᵢ(0) + (h/3) s`, `aⱼ = fⱼ(0) + h t`,
`s ≡ t ≡ m (mod 2)`. -/
theorem three_cycle (hp2 : p ≠ 2) (u : (ZMod p)ˣ) {m : ℕ} (hm : p = orderOf u * m + 1)
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f)
    (hrel : GenRel u σ ε f) (hσ : σ.cycleType = {3}) :
    ∃ h₃ : ℕ, orderOf u = 3 * h₃ ∧ ∀ i j, σ i ≠ i → σ j = j →
      3 * rs (f i) ^ 2 + rs (f j) ^ 2 = 4 * p ∧
      (∃ s : ℤ, rs (f i) = f i 0 + h₃ * s ∧ s ≡ m [ZMOD 2]) ∧
      (∃ t : ℤ, rs (f j) = f j 0 + orderOf u * t ∧ t ≡ m [ZMOD 2]) := by
  have ho := mixedAux_orderOf_of_cycleType_single hσ
  have h3 : σ ^ 3 = 1 := by rw [← ho]; exact pow_orderOf_eq_one σ
  obtain ⟨h₃, hh⟩ : 3 ∣ orderOf u := ho ▸ mixedAux_orderOf_dvd_of_genRel hrel
  refine ⟨h₃, hh, fun i j hi hj => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := mixedAux_perm4_three σ h3 i j hi hj
    have hs := mixedAux_sum_sq_rs_zmod hf
    rw [mixedAux_sum4 (fun i => rs (f i) ^ 2) hi b1 b2 b3 b4 b5] at hs
    simp only [mixedAux_genRel_rs_sq hrel] at hs
    linarith
  · exact mixedAux_rowSum_cube hm hh (hf.1 i) (mixedAux_genRel_inv hf hrel (by rw [h3]; rfl))
  · exact mixedAux_rowSum_gen hm (hf.1 j) (fun x => by
      simpa using mixedAux_genRel_inv hf hrel (k := 1) (by simpa using hj) x)

/-- One 2-cycle and two fixed blocks: `h` even, and for `i` moved, `j ≠ k` fixed:
`2aᵢ² + aⱼ² + a_k² = 4p`, `aᵢ ≡ ±1 (mod h)`, `aⱼ = fⱼ(0) + h t`, `a_k = f_k(0) + h t'`,
`t ≡ t' ≡ m (mod 2)`. -/
theorem two_cycle (hp2 : p ≠ 2) (u : (ZMod p)ˣ) {m : ℕ} (hm : p = orderOf u * m + 1)
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f)
    (hrel : GenRel u σ ε f) (hσ : σ.cycleType = {2}) :
    2 ∣ orderOf u ∧ ∀ i j k, σ i ≠ i → σ j = j → σ k = k → j ≠ k →
      2 * rs (f i) ^ 2 + rs (f j) ^ 2 + rs (f k) ^ 2 = 4 * p ∧
      (rs (f i) ≡ 1 [ZMOD orderOf u] ∨ rs (f i) ≡ -1 [ZMOD orderOf u]) ∧
      (∃ t : ℤ, rs (f j) = f j 0 + orderOf u * t ∧ t ≡ m [ZMOD 2]) ∧
      (∃ t : ℤ, rs (f k) = f k 0 + orderOf u * t ∧ t ≡ m [ZMOD 2]) := by
  have ho := mixedAux_orderOf_of_cycleType_single hσ
  have h2 : σ ^ 2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one σ
  have hd : 2 ∣ orderOf u := ho ▸ mixedAux_orderOf_dvd_of_genRel hrel
  refine ⟨hd, fun i j k hi hj hk hjk => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4⟩ := mixedAux_perm4_two σ i j k hi hj hk
    have hs := mixedAux_sum_sq_rs_zmod hf
    rw [mixedAux_sum4 (fun i => rs (f i) ^ 2) hi b1 b2 b3 b4 hjk.symm] at hs
    simp only [mixedAux_genRel_rs_sq hrel] at hs
    linarith
  · obtain ⟨h', hh⟩ := hd
    have ho' := mixedAux_orderOf_pow_of_eq_mul (by norm_num) hh
    obtain ⟨s, h3, h4⟩ := mixedAux_rowSum_gen (v := u ^ 2) (m := 2 * m)
      (by rw [ho']; rw [hh] at hm; linarith) (hf.1 i) (mixedAux_genRel_inv hf hrel (by rw [h2]; rfl))
    rw [ho'] at h3
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ s := by
      have h5 := Int.modEq_iff_dvd.1 h4
      push_cast at h5
      omega
    have h6 : rs (f i) ≡ f i 0 [ZMOD orderOf u] := by
      refine Int.modEq_iff_dvd.2 ⟨-t, ?_⟩
      rw [h3, ht, hh]; push_cast; ring
    rcases hf.1 i 0 with h0 | h0 <;> rw [h0] at h6
    · exact Or.inl h6
    · exact Or.inr h6
  · exact mixedAux_rowSum_gen hm (hf.1 j) (fun x => by
      simpa using mixedAux_genRel_inv hf hrel (k := 1) (by simpa using hj) x)
  · exact mixedAux_rowSum_gen hm (hf.1 k) (fun x => by
      simpa using mixedAux_genRel_inv hf hrel (k := 1) (by simpa using hk) x)

/-- Spin form: `f₂(ux) = f₁(x)`, `f₃(ux) = f₂(x)`, `f₁(ux) = f₃(x)` (blocks 0, 1, 2
here) and `f₄` (block 3) `u`-invariant, `h = orderOf u`, `p = h m + 1`.
If `3 ∣ h`: `a₁ = a₂ = a₃ = a`, `3a² + b² = 4p`, `a = f₁(0) + (h/3) s`, `b = f₄(0) + h t`,
`s ≡ t ≡ m (mod 2)`. If `3 ∤ h`: `f₁ = f₂ = f₃` and all four blocks are `u`-invariant. -/
theorem spin_form (hp2 : p ≠ 2) (u : (ZMod p)ˣ) {m : ℕ} (hm : p = orderOf u * m + 1)
    (f : Fin 4 → ZMod p → ℤ) (hf : IsGSQuad f)
    (h10 : ∀ x, f 1 ((u : ZMod p) * x) = f 0 x) (h21 : ∀ x, f 2 ((u : ZMod p) * x) = f 1 x)
    (h02 : ∀ x, f 0 ((u : ZMod p) * x) = f 2 x) (h33 : ∀ x, f 3 ((u : ZMod p) * x) = f 3 x) :
    (3 ∣ orderOf u → rs (f 0) = rs (f 1) ∧ rs (f 1) = rs (f 2) ∧
      3 * rs (f 0) ^ 2 + rs (f 3) ^ 2 = 4 * p ∧
      ∃ h₃ : ℕ, orderOf u = 3 * h₃ ∧
        (∃ s : ℤ, rs (f 0) = f 0 0 + h₃ * s ∧ s ≡ m [ZMOD 2]) ∧
        (∃ t : ℤ, rs (f 3) = f 3 0 + orderOf u * t ∧ t ≡ m [ZMOD 2])) ∧
    (¬ 3 ∣ orderOf u → f 0 = f 1 ∧ f 1 = f 2 ∧ ∀ i x, f i ((u : ZMod p) * x) = f i x) := by
  have e3 : ∀ x : ZMod p, ((u ^ 3 : (ZMod p)ˣ) : ZMod p) * x =
      (u : ZMod p) * ((u : ZMod p) * ((u : ZMod p) * x)) := by
    intro x; push_cast; ring
  have c0 : ∀ x, f 0 (((u ^ 3 : (ZMod p)ˣ) : ZMod p) * x) = f 0 x := by
    intro x; rw [e3, h02, h21, h10]
  have r1 := rowSum_perm u (f 0) (f 1) h10
  have r2 := rowSum_perm u (f 1) (f 2) h21
  refine ⟨fun h3 => ⟨r1.symm, r2.symm, ?_, ?_⟩, fun h3 => ?_⟩
  · have hs := mixedAux_sum_sq_rs_zmod hf
    rw [Fin.sum_univ_four, r2, r1] at hs
    linarith
  · obtain ⟨h₃, hh⟩ := h3
    exact ⟨h₃, hh, mixedAux_rowSum_cube hm hh (hf.1 0) c0, mixedAux_rowSum_gen hm (hf.1 3) h33⟩
  · obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := u) (n := 3)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    have i0 : ∀ x, f 0 ((u : ZMod p) * x) = f 0 x :=
      mixedAux_inv_zpowers c0 u (Subgroup.mem_zpowers_iff.2 ⟨k, by exact_mod_cast hk⟩)
    have hsurj : ∀ y : ZMod p, ∃ x, (u : ZMod p) * x = y := fun y =>
      ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    have e01 : f 0 = f 1 := by
      funext y; obtain ⟨x, rfl⟩ := hsurj y; rw [i0, h10]
    have e12 : f 1 = f 2 := by
      funext y; obtain ⟨x, rfl⟩ := hsurj y; rw [h10, h21, ← e01]
    refine ⟨e01, e12, fun i x => ?_⟩
    fin_cases i
    · exact i0 x
    · show f 1 _ = f 1 x
      rw [← e01]; exact i0 x
    · show f 2 _ = f 2 x
      rw [← e12, ← e01]; exact i0 x
    · exact h33 x

end zmod

/-! ### Negative control: the relation at `x = 0` is load-bearing (Section 3, remark) -/

/-- A quadruple over `Z_5` (blocks (1,1,1,1,-1), (1,1,1,-1,1), (-1,-1,1,1,1),
(-1,1,-1,1,1); row sums (3, 3, 1, 1)).
-/
def f5 : Fin 4 → ZMod 5 → ℤ :=
  ![![1, 1, 1, 1, -1], ![1, 1, 1, -1, 1], ![-1, -1, 1, 1, 1], ![-1, 1, -1, 1, 1]]

/-- `f5` is a GS quadruple, the 4-cycle `finRotate 4` (0 → 1 → 2 → 3 → 0) with `u = 2`
and all signs `+1` relates the blocks for every `x ≠ 0`, and the relation fails at `x = 0`.
So `no_four_cycle` would be false without the `x = 0` part of `GenRel`.

-/
example : IsGSQuad f5 ∧ (∀ i (x : ZMod 5), x ≠ 0 → f5 (finRotate 4 i) (2 * x) = f5 i x) ∧
    ¬ (∀ i, f5 (finRotate 4 i) 0 = f5 i 0) := by
  decide +kernel

/-- The permutation of the control is a 4-cycle (Mathlib root lemma `cycleType_finRotate`,
GroupTheory/Perm/Fin.lean:148, stated for `n + 2`). -/
example : (finRotate 4).cycleType = {4} := cycleType_finRotate

end Obst2
end HC
