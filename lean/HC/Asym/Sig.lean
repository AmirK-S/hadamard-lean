/-
Signed supports: an element of `ℤ[ZMod n]` with coefficients `±1` on a finite set `S` and `0` outside.





Depends on: HC.Asym.GroupRing.
-/
import HC.Asym.GroupRing

namespace HC
namespace Asym

noncomputable
section

variable {n : ℕ}

/-- `Sig S x`: the coefficient of `x` at `g` is `±1` for `g ∈ S` and `0` for `g ∉ S`. -/
def Sig (S : Finset (ZMod n)) (x : A n) : Prop :=
  ∀ g, (g ∈ S → x.coeff g = 1 ∨ x.coeff g = -1) ∧ (g ∉ S → x.coeff g = 0)

/-- Two signed elements with disjoint supports add to a signed element on the union.
 -/
theorem Sig.add {S S' : Finset (ZMod n)} {x y : A n} (hx : Sig S x) (hy : Sig S' y)
    (hd : Disjoint S S') : Sig (S ∪ S') (x + y) := by
  intro g
  have hx' := hx g
  have hy' := hy g
  rw [Finset.disjoint_left] at hd
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.mem_union]
  by_cases h1 : g ∈ S
  · rw [hy'.2 (hd h1), add_zero]
    exact ⟨fun _ => hx'.1 h1, fun h => absurd (Or.inl h1) h⟩
  · by_cases h2 : g ∈ S'
    · rw [hx'.2 h1, zero_add]
      exact ⟨fun _ => hy'.1 h2, fun h => absurd (Or.inr h2) h⟩
    · rw [hx'.2 h1, hy'.2 h2]
      exact ⟨fun h => (h.elim h1 h2).elim, fun _ => by simp⟩

/-- Same for the difference. -/
theorem Sig.sub {S S' : Finset (ZMod n)} {x y : A n} (hx : Sig S x) (hy : Sig S' y)
    (hd : Disjoint S S') : Sig (S ∪ S') (x - y) := by
  intro g
  have hx' := hx g
  have hy' := hy g
  rw [Finset.disjoint_left] at hd
  simp only [AddMonoidAlgebra.coeff_sub_apply, Finset.mem_union]
  by_cases h1 : g ∈ S
  · rw [hy'.2 (hd h1), sub_zero]
    exact ⟨fun _ => hx'.1 h1, fun h => absurd (Or.inl h1) h⟩
  · by_cases h2 : g ∈ S'
    · rw [hx'.2 h1, zero_sub]
      refine ⟨fun _ => ?_, fun h => absurd (Or.inr h2) h⟩
      rcases hy'.1 h2 with h | h <;> rw [h] <;> simp
    · rw [hx'.2 h1, hy'.2 h2]
      exact ⟨fun h => (h.elim h1 h2).elim, fun _ => by simp⟩

/-- Multiplying by `T^p` shifts the support by `p`.
 -/
theorem Sig.mono_mul {S : Finset (ZMod n)} {x : A n} (hx : Sig S x) (p : ZMod n) :
    Sig (S.image (p + ·)) (mono p * x) := by
  intro g
  rw [coeff_mono_mul]
  have hmem : g ∈ S.image (p + ·) ↔ g - p ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro h
      exact ⟨g - p, h, by ring⟩
  rw [hmem]
  exact hx (g - p)

/-- `inv` negates the support. -/
theorem Sig.map_inv {S : Finset (ZMod n)} {x : A n} (hx : Sig S x) :
    Sig (S.image Neg.neg) (inv x) := by
  intro g
  rw [coeff_inv]
  have hmem : g ∈ S.image Neg.neg ↔ -g ∈ S := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro h
      exact ⟨-g, h, neg_neg g⟩
  rw [hmem]
  exact hx (-g)

/-- `1 = T^0` is signed on `{0}`. -/
theorem sig_one : Sig ({0} : Finset (ZMod n)) (1 : A n) := by
  intro g
  have h1 := coeff_intCast_apply (n := n) 1 g
  simp only [Int.cast_one] at h1
  rw [h1]
  by_cases h : g = 0 <;> simp [h]

/-- On its support, a signed element has coefficient squares `1`. Two cases. -/
theorem Sig.coeff_mul_self {S : Finset (ZMod n)} {x : A n} (hx : Sig S x) {g : ZMod n}
    (hg : g ∈ S) : x.coeff g * x.coeff g = 1 := by
  rcases (hx g).1 hg with h | h <;> rw [h] <;> norm_num

end

end Asym
end HC
