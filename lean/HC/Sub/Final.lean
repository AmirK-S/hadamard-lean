/-
From a witness of length `m` in `ℤ[ZMod m]` to a Hadamard matrix; `KLen` is closed.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Product, HC.Sub.SumLen, HC.Sub.Dense, HC.Asym.Develop.
-/
import HC.Sub.Product
import HC.Sub.SumLen
import HC.Sub.Dense
import HC.Asym.Develop

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section

/-- If every entry of `X` is `±1` on all of `ZMod N`, the developed matrix is a `±1` matrix.
 -/
theorem dev_pm {N : ℕ} [NeZero N] {ι : Type*} {X : Matrix ι ι (A N)}
    (h : ∀ p q : ι, Sig (Finset.univ : Finset (ZMod N)) (X p q)) (a b : ι × ZMod N) :
    dev X a b = 1 ∨ dev X a b = -1 := by
  exact (h a.1 b.1 (b.2 - a.2)).1 (Finset.mem_univ _)

/-- A member `m ≥ 1` of the family at width exponent `e` gives a Hadamard matrix of order
`2 ^ e * m`.




-/
theorem hasOrder_of_klen {e m : ℕ} (h : KLen e m) (hm : 0 < m) : HasOrder (2 ^ e * m) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ι, _, _, X, hc, hS, hG⟩ := h m le_rfl
  have hcard : Fintype.card (ι × ZMod m) = 2 ^ e * m := by
    rw [Fintype.card_prod, ZMod.card, hc]
  have : Nonempty (ι × ZMod m) :=
    Fintype.card_pos_iff.1 (by rw [hcard]; exact Nat.mul_pos (Nat.two_pow_pos e) hm)
  have hpm : ∀ a b, dev X a b = 1 ∨ dev X a b = -1 :=
    dev_pm fun p q => by rw [← arc_univ]; exact hS p q
  refine hasOrder_of_isHadamard (isHadamard_of_pm (dev X) hpm ?_) hcard
  rw [dev_mul_transpose hG, Fintype.card_prod, ZMod.card]

/-- The family `KLen` satisfies the six closure rules.

-/
theorem klen_closed : Closed KLen := by
  exact ⟨klen_zero, klen_one, fun hee h => KLen.of_le hee h, fun h => KLen.double h,
    fun ha hb => KLen.add ha hb, fun hl hn => KLen.mul hl hn⟩

/-- Non-vacuity of the matrix half: order `24 = 2 ^ 3 * 3`.

-/
example : HasOrder 24 := by
  have h := hasOrder_of_klen (KLen.add (klen_one 1) (klen_two_pow 0 1)) (by norm_num)
  norm_num at h
  exact h

/-- Non-vacuity of the matrix half: order `40 = 2 ^ 3 * 5`.
 -/
example : HasOrder 40 := by
  have h := hasOrder_of_klen (KLen.add (klen_one 1) (klen_two_pow 0 2)) (by norm_num)
  norm_num at h
  exact h

end

end Sub
end HC
