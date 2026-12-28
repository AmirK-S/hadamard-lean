/-
More on signed supports.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Asym.Golay.
-/
import HC.Asym.Golay

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- The negative of a signed element is signed on the same set.
 -/
theorem sig_neg {N : ℕ} {S : Finset (ZMod N)} {x : A N} (hx : Sig S x) : Sig S (-x) := by
  intro g
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  refine ⟨fun h => ?_, fun h => by rw [(hx g).2 h, neg_zero]⟩
  rcases (hx g).1 h with h1 | h1 <;> rw [h1] <;> simp

/-- Multiplying by the integer `1` or `-1` keeps a signed element signed on the same set.
 -/
theorem sig_pm_mul {N : ℕ} {S : Finset (ZMod N)} {x : A N} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hx : Sig S x) : Sig S ((ε : A N) * x) := by
  rcases hε with rfl | rfl
  · rwa [Int.cast_one, one_mul]
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact sig_neg hx

/-- Zero is signed on the empty set.
 -/
theorem sig_zero {N : ℕ} : Sig (∅ : Finset (ZMod N)) (0 : A N) := by
  intro g
  simp

/-- The arc of length `0` is empty.
 -/
theorem arc_zero {N : ℕ} : (arc 0 : Finset (ZMod N)) = ∅ := by
  simp [arc]

/-- The arc of length `1` is `{0}`.
 -/
theorem arc_one {N : ℕ} : (arc 1 : Finset (ZMod N)) = {0} := by
  simp [arc]

/-- The arc of length `N` is all of `ZMod N`.

-/
theorem arc_univ {N : ℕ} [NeZero N] : (arc N : Finset (ZMod N)) = Finset.univ := by
  ext g
  simp only [arc, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
  exact ⟨g.val, ZMod.val_lt g, ZMod.natCast_zmod_val g⟩

/-- On the arc `[0, l)` the coefficients of a signed element are `±1`.
 -/
theorem sig_coeff_pm {N l s : ℕ} {x : A N} (hx : Sig (arc l) x) (hs : s < l) :
    x.coeff ((s : ℕ) : ZMod N) = 1 ∨ x.coeff ((s : ℕ) : ZMod N) = -1 := by
  exact (hx _).1 (Finset.mem_image.2 ⟨s, Finset.mem_range.2 hs, rfl⟩)

/-- `x` on `[0, a)` plus `T^a y` with `y` on `[0, b)` is signed on `[0, a + b)`, when nothing wraps
around.

-/
theorem sig_join_add {N a b : ℕ} {x y : A N} (hx : Sig (arc a) x) (hy : Sig (arc b) y)
    (hab : a + b ≤ N) : Sig (arc (a + b)) (x + mono ((a : ℕ) : ZMod N) * y) := by
  rw [arc_add]
  exact Sig.add hx (Sig.mono_mul hy _) (disjoint_arc_shift hab)

/-- The same with a minus sign.
 -/
theorem sig_join_sub {N a b : ℕ} {x y : A N} (hx : Sig (arc a) x) (hy : Sig (arc b) y)
    (hab : a + b ≤ N) : Sig (arc (a + b)) (x - mono ((a : ℕ) : ZMod N) * y) := by
  rw [arc_add]
  exact Sig.sub hx (Sig.mono_mul hy _) (disjoint_arc_shift hab)

/-- Negative control: the hypothesis `a + b ≤ N` is needed. In `ℤ[ZMod 1]` the two
pieces of length `1` fall on the same point, and the coefficient there is `2`.

-/
example : ¬ Sig (arc (1 + 1)) ((1 : A 1) + mono ((1 : ℕ) : ZMod 1) * (1 : A 1)) := by
  intro h
  have hm : (0 : ZMod 1) ∈ arc (1 + 1) :=
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by norm_num), Nat.cast_zero⟩
  have h1 := (h 0).1 hm
  have hc : ((1 : A 1) + mono ((1 : ℕ) : ZMod 1) * (1 : A 1)).coeff 0 = 2 := by
    rw [Subsingleton.elim ((1 : ℕ) : ZMod 1) 0, mul_one, ← mono_zero, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_mono]
    norm_num
  rw [hc] at h1
  norm_num at h1



/-- The map `g ↦ (b - 1) - g` sends the arc `[0, b)` onto itself (every `b`, every `N`).

-/
theorem arc_reflect {N : ℕ} (b : ℕ) :
    (((arc b : Finset (ZMod N)).image Neg.neg).image ((((b : ℕ) : ZMod N) - 1) + ·))
      = (arc b : Finset (ZMod N)) := by
  ext g
  simp only [arc, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨b - 1 - s, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : s ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨b - 1 - s, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : s ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    ring

/-- If `y` is signed on `[0, b)` then so is `T^(b-1) y*`.

-/
theorem sig_reflect {N b : ℕ} {y : A N} (hy : Sig (arc b) y) :
    Sig (arc b) (mono (((b : ℕ) : ZMod N) - 1) * inv y) := by
  have h := (Sig.map_inv hy).mono_mul (((b : ℕ) : ZMod N) - 1)
  rwa [arc_reflect] at h

/-- `Q` blocks of length `n`, the block `q` shifted by `q * n`, are signed on `[0, Q * n)`.

-/
theorem sig_cat {N : ℕ} (n : ℕ) : ∀ (Q : ℕ) (y : Fin Q → A N),
    (∀ q : Fin Q, Sig (arc n) (y q)) → Q * n ≤ N →
    Sig (arc (Q * n)) (∑ q : Fin Q, mono (((q : ℕ) * n : ℕ) : ZMod N) * y q) := by
  intro Q
  induction Q with
  | zero =>
    intro y _ _
    rw [Fin.sum_univ_zero, Nat.zero_mul, arc_zero]
    exact sig_zero
  | succ Q ih =>
    intro y hy hQ
    rw [Nat.succ_mul] at hQ ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact sig_join_add (ih (fun q => y q.castSucc) (fun q => hy _) (by omega)) (hy _) hQ



/-- An element signed on `[0, l)`, `l ≤ N`, is the sum of its `l` monomials.






-/
theorem sig_expand {N l : ℕ} {x : A N} (hx : Sig (arc l) x) (hl : l ≤ N) :
    x = ∑ s : Fin l, mono ((s : ℕ) : ZMod N) * ((x.coeff ((s : ℕ) : ZMod N) : ℤ) : A N) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [coeff_mono_mul, coeff_intCast_apply, sub_eq_zero]
  by_cases hg : g ∈ (arc l : Finset (ZMod N))
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_range] at hs
    rw [Finset.sum_eq_single (⟨s, hs⟩ : Fin l)]
    · simp
    · intro t _ ht
      refine ite_eq_right fun h => ht (Fin.ext ?_)
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have := t.isLt; omega)] at h
      exact h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [(hx g).2 hg]
    refine (Finset.sum_eq_zero fun t _ => ite_eq_right fun h => hg ?_).symm
    exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 t.isLt, h.symm⟩

end

end Sub
end HC
