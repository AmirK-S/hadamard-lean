/-
Lemma 2.2 of C. Young, hexagonmath 2612.08633 v1, p. 2, for the packets of this library (`HC.Packet.PLen`):
a two-colour packet of length `a` and width `2 ^ (v + 1)` gives an `R(2 a, 2 ^ v)`.
This is a port of a published statement.





Construction of the paper: take `N = a`; `W = ∑ s, S ^ s ⊗ V s` with `S` the cyclic shift of order `a` and `V s` the
coefficient matrices of the packet; the labels are (block column, colour), the positions are the `2 ^ v` indices of
one colour.
-/
import HC.Attack.Density.RCalculus
import HC.Attack.Packet.Kolpakov

open Matrix

namespace HC.Packet

open HC.Density Asym

/-- The coefficient of the packet polynomial at `g`, when nothing wraps around: `N = a`. -/
theorem coeff_poly {a : ℕ} [NeZero a] {ι : Type*} (V : ℕ → Matrix ι ι ℤ) (i j : ι) (g : ZMod a) :
    (poly a a V i j).coeff g = V g.val i j := by
  rw [poly_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single g.val]
  · rw [coeff_mono_mul, coeff_intCast_apply, ZMod.natCast_zmod_val, sub_self, ite_eq_left rfl]
  · intro s hs hne
    rw [coeff_mono_mul, coeff_intCast_apply, ite_eq_right]
    intro h
    refine hne ?_
    rw [sub_eq_zero.1 h, ZMod.val_cast_of_lt (Finset.mem_range.1 hs)]
  · exact fun h => absurd (Finset.mem_range.2 (ZMod.val_lt g)) h

/-- Columns of the developed matrix, sorted as ((block column, colour), position). -/
def colEquiv (a : ℕ) (κ : Type*) : (ZMod a × Bool) × κ ≃ (Bool × κ) × ZMod a where
  toFun y := ((y.1.2, y.2), y.1.1)
  invFun z := ((z.2, z.1.1), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The development of a packet with `N = a` is an `R(2 a, ·)`, before renaming the indices. -/
theorem isR_dev {a : ℕ} [NeZero a] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : ℕ → Matrix (Bool × κ) (Bool × κ) ℤ} (hV : IsPacket a Prod.fst a V) :
    IsR ((dev (poly a a V)).submatrix id (colEquiv a κ)) := by
  have hent : ∀ (x : (Bool × κ) × ZMod a) (y : ZMod a) (c : Bool) (p : κ),
      (dev (poly a a V)).submatrix id (colEquiv a κ) x ((y, c), p) = V (y - x.2).val x.1 (c, p) :=
    fun x y c p => coeff_poly V x.1 (c, p) (y - x.2)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨y, c⟩, p⟩
    rw [hent]
    obtain ⟨j, -, hs, h0⟩ := (hV.1 _ (ZMod.val_lt (y - x.2))).1 x.1 c
    by_cases hj : (c, p) = j
    · rw [hj]
      exact Or.inr hs
    · exact Or.inl (h0 (c, p) rfl hj)
  · rw [transpose_submatrix, submatrix_mul_equiv, dev_mul_transpose hV.2, submatrix_id_id,
      Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm a 2]
  · rintro x ⟨y, c⟩
    obtain ⟨⟨c', p⟩, hj, hs, h0⟩ := (hV.1 _ (ZMod.val_lt (y - x.2))).1 x.1 c
    obtain rfl : c' = c := hj
    refine ⟨p, ?_, fun q hq => ?_⟩
    · change (dev (poly a a V)).submatrix id (colEquiv a κ) x ((y, c'), p) ≠ 0
      rw [hent]
      rcases hs with h | h <;> rw [h] <;> decide
    · by_contra hne
      refine hq ?_
      rw [hent]
      exact h0 (c', q) rfl fun h => hne (congrArg Prod.snd h)

/-- Lemma 2.2: a packet of length `a ≥ 1` and width `2 ^ (v + 1)` gives an `R(2 a, 2 ^ v)`. -/
theorem PLen.hasR {v a : ℕ} (h : PLen (v + 1) a) (ha : 0 < a) : HasR (2 * a) (2 ^ v) := by
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨V, hV⟩ := h.exists_on (Fin (2 ^ v)) (Fintype.card_fin _) a le_rfl
  have hrow : Fintype.card (Fin (2 * a * 2 ^ v)) = Fintype.card ((Bool × Fin (2 ^ v)) × ZMod a) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    ring
  have hlab : Fintype.card (Fin (2 * a)) = Fintype.card (ZMod a × Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    ring
  exact ⟨_, (isR_dev hV).reindex (Fintype.equivOfCardEq hrow) (Fintype.equivOfCardEq hlab) (Equiv.refl _)⟩

/-- The dyadic size of a packet adds to any other size with the same number of labels; one Hadamard matrix of the
total size then fills. -/
theorem PLen.hasOrder_add {v a b : ℕ} (h : PLen (v + 1) a) (ha : 0 < a) (hR : HasR (2 * a) b)
    (hH : HasOrder (2 ^ v + b)) : HasOrder (2 * a * (2 ^ v + b)) :=
  ((h.hasR ha).add hR).fill hH

end HC.Packet
