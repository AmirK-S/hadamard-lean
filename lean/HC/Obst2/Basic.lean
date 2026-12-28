/-



Layer 0: definitions shared by every later layer, Lemma 1 over any finite abelian group, and the bridges to
`HC/Obstruction.lean` and `HC/GoethalsSeidel.lean`.


Conventions (all layers).
* A GS quadruple is `f : Fin 4 → G → ℤ`; the blocks f_1..f_4 are `f 0 .. f 3`.
* `rs f` is the row sum a(f). `Nat.card U` is h = |U|.
* A multiplier group over Z_p is `U : Subgroup (ZMod p)ˣ`; "u x" is `(u : ZMod p) * x`.
  Over a general group, U is any finite group acting by `DistribMulAction` (so by additive automorphisms).
* No Nat subtraction in a hypothesis that could hide a case: n = h m + 1 is written `card = h * m + 1`.
-/
import HC.Obstruction

open Finset

namespace HC
namespace Obst2

/-! ### Definitions over a finite abelian group -/

section general

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Periodic autocorrelation of `f : G → ℤ` at shift `s`: `∑ₓ f x * f (x + s)`.
Over `ZMod n` this is `HC.paf` (bridge `pafG_eq_paf`). -/
def pafG (f : G → ℤ) (s : G) : ℤ := ∑ x, f x * f (x + s)

/-- Row sum `a(f) = ∑ₓ f x`. -/
def rs (f : G → ℤ) : ℤ := ∑ x, f x

/-- Four `±1` functions on `G` whose autocorrelations add to `0` at every
non-zero shift. -/
def IsGSQuad (f : Fin 4 → G → ℤ) : Prop :=
  (∀ i x, f i x = 1 ∨ f i x = -1) ∧ ∀ s : G, s ≠ 0 → ∑ i, pafG (f i) s = 0

/-- Decidability, for the computed examples (`decide`). `inferInstanceAs` keeps the instance
kernel-reducible (no `Eq.mpr` cast). -/
instance [DecidableEq G] (f : Fin 4 → G → ℤ) : Decidable (IsGSQuad f) :=
  inferInstanceAs (Decidable ((∀ i x, f i x = 1 ∨ f i x = -1) ∧
    ∀ s : G, s ≠ 0 → ∑ i, pafG (f i) s = 0))

end general

/-- No `u ≠ 1` fixes a non-zero element. (This is the strong
reading, not "no non-zero element is fixed by all of U".) -/
def Semiregular (U G : Type*) [Group U] [AddCommGroup G] [MulAction U G] : Prop :=
  ∀ (u : U) (x : G), x ≠ 0 → u • x = x → u = 1

/-- `f (u • x) = f x` for every `u` and every `x` (zero included). -/
def IsInv (U : Type*) {G : Type*} [SMul U G] (f : G → ℤ) : Prop :=
  ∀ (u : U) (x : G), f (u • x) = f x

/-! ### Lemma 1 -/

section lemma1

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `a(f)² = ∑ₛ PAF_f(s)`, any `f : G → ℤ`.
 -/
theorem rs_sq_eq_sum_pafG (f : G → ℤ) : rs f ^ 2 = ∑ s, pafG f s := by
  unfold rs pafG
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => rfl).symm

/-- For a GS quadruple over `G`: `a₁² + a₂² + a₃² + a₄² = 4n`, `n = |G|`.

-/
theorem sum_sq_rs {f : Fin 4 → G → ℤ} (hf : IsGSQuad f) :
    ∑ i, rs (f i) ^ 2 = 4 * (Fintype.card G : ℤ) := by
  have h0 : ∀ i, pafG (f i) 0 = (Fintype.card G : ℤ) := fun i => by
    have h1 : ∀ x, f i x * f i x = 1 := fun x => by
      rcases hf.1 i x with h | h <;> rw [h] <;> norm_num
    simp only [pafG, add_zero, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [rs_sq_eq_sum_pafG]
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : G) (fun s _ hs => hf.2 s hs) (by simp)]
  simp [h0]

/-- A semiregular group gives `|G| = |U| m + 1` for some `m`
(every non-zero orbit has `|U|` elements). Holds for trivial `G` with `m = 0`.

-/
theorem card_eq_mul_add_one {U : Type*} [Group U] [Finite U] [DistribMulAction U G]
    (hsr : Semiregular U G) : ∃ m : ℕ, Fintype.card G = Nat.card U * m + 1 := by
  classical
  have := Fintype.ofFinite U
  -- Burnside: the identity fixes `|G|` points, every other element fixes only `0`.
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group U G
  have hone : Fintype.card (MulAction.fixedBy G (1 : U)) = Fintype.card G :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => one_smul U x)
  have hne : ∀ u ∈ (Finset.univ : Finset U).erase 1,
      Fintype.card (MulAction.fixedBy G u) = 1 := by
    intro u hu
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0, smul_zero u⟩, fun y => Subtype.ext ?_⟩
    by_contra hy
    exact (Finset.ne_of_mem_erase hu) (hsr u y.1 hy y.2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : U)), hone, Finset.sum_congr rfl hne,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul, mul_one] at hB
  have hU : 0 < Fintype.card U := Fintype.card_pos
  have hG : 0 < Fintype.card G := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]
  generalize Fintype.card (Quotient (MulAction.orbitRel U G)) = k at hB
  cases k with
  | zero => rw [zero_mul] at hB; omega
  | succ m => exact ⟨m, by rw [Nat.succ_mul, mul_comm m] at hB; omega⟩

end lemma1

/-! ### Bridges to the proved files (Goethals–Seidel) -/

section bridges

/-- **[bridge]** `pafG` is `HC.paf` on `ZMod n`. -/
theorem pafG_eq_paf {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (s : ZMod n) : pafG f s = paf f s := by
  rfl

/-- **[bridge]** `IsGSQuad` on `ZMod n` is the hypothesis form of `HC.Obstruction.sum_sq_four` and of
`HC.GoethalsSeidelStatement`. -/
theorem isGSQuad_zmod_iff {n : ℕ} [NeZero n] (f : Fin 4 → ZMod n → ℤ) :
    IsGSQuad f ↔ (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      ∀ s : ZMod n, s ≠ 0 → paf (f 0) s + paf (f 1) s + paf (f 2) s + paf (f 3) s = 0 := by
  unfold IsGSQuad
  simp only [Fin.sum_univ_four, pafG_eq_paf]

/-- **[bridge]** A GS quadruple on `ZMod n` gives a Hadamard matrix of order `4n`.
 -/
theorem hasOrder_of_isGSQuad {n : ℕ} [NeZero n] {f : Fin 4 → ZMod n → ℤ} (hf : IsGSQuad f) :
    HasOrder (4 * n) := by
  obtain ⟨h1, h2⟩ := (isGSQuad_zmod_iff f).mp hf
  exact goethalsSeidel n (f 0) (f 1) (f 2) (f 3) (h1 0) (h1 1) (h1 2) (h1 3) h2

variable {p : ℕ} [Fact p.Prime]

/-- Every subgroup of `(ZMod p)ˣ` acts semiregularly on `ZMod p` (`u x = x`, `x ≠ 0`
forces `u = 1` in a field). The action is `u • x = (u : ZMod p) * x`
(`Subgroup.smul_def`, `Units.smul_def`, `smul_eq_mul`).
-/
theorem semiregular_units (U : Subgroup (ZMod p)ˣ) : Semiregular U (ZMod p) := by
  intro u x hx hux
  have h1 : ((u : (ZMod p)ˣ) : ZMod p) * x = 1 * x := by rw [one_mul]; exact hux
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hx h1))

/-- **[bridge]** `IsInv` for a subgroup of `(ZMod p)ˣ` is the invariance hypothesis. -/
theorem isInv_units_iff (U : Subgroup (ZMod p)ˣ) (f : ZMod p → ℤ) :
    IsInv U f ↔ ∀ u ∈ U, ∀ x : ZMod p, f ((u : ZMod p) * x) = f x := by
  exact ⟨fun h u hu x => h ⟨u, hu⟩ x, fun h u x => h u.1 u.2 x⟩

end bridges

end Obst2
end HC
