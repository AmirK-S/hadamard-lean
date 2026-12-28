/-
Symmetries of the solutions of the order 404 search problem, and how many solutions one hit brings with it.
No matrix is claimed. EVERYTHING ABOUT LENGTH 101 IS CONDITIONAL: no hit is known, this file does not prove
that one exists, and the statements about hits may be about an empty set.

Any length `n`:
* The conditions on the three free blocks only involve their autocorrelations (`SkewGSQuad.congr_paf`). So a
  shift, a reversal or a negation of a free block, a swap of two free blocks, and one common multiplier on all
  four blocks send solutions to solutions (`SkewGSQuad.shift`, `reverse_b`, `neg_b`, `swap_bc`, `dilate`, ...;
  all at once: `SkewGSQuad.affine`).
* A skew Goethals-Seidel quadruple needs an odd length (`SkewGSQuad.odd`). This is a remark: it follows from
  the condition on the first block alone.

Prime length `p`:
* A `±1` sequence whose row sum is not `±p` is fixed by no shift (`shift_inj`).
* A `±1` sequence fixed by a map `x ↦ u x + t`, `u ≠ 1` of odd order `h`, has row sum `±1` modulo `2h`
  (`rowSum_of_affine`; with `t = 0` this is `Obstruction.rowSum_modEq`). A necessary condition only.


Length 101:
* No free block is fixed by a map `x ↦ u x + t` with `u` of order 5 (`SkewGSQuad.no_affine_fixed`), and no
  free block is invariant under a group of multipliers of order divisible by 5 (`SkewGSQuad.no_invariant_block`,
  a corollary). This is stronger than `Obstruction.no_skew_101`, which asks it of the three free blocks
  together and of a group of odd order. It says nothing about the first block, which may well be fixed by
  such a group.
* A `±1` sequence with row sum 3, 13 or 15 in absolute value that is not symmetric up to a shift has no
  affine symmetry at all (`affine_fixed_101`, `affine_inj_101`).
* A hit comes with AT LEAST `101^3 = 1030301` pairwise different hits with the same first block
  (`SearchHit.exists_shifts`). If the first block is unchanged by a multiplier of order 5: at least
  `5 * 101^3 = 5151505` (`SearchHit.exists_many`).
* Reversals. A free block may be symmetric up to a shift (`f (t - x) = f x` for some `t`), and then its
  reversal is one of its shifts. IF no free block is symmetric up to a shift (an assumption, not a proved
  fact), the counts are at least `8 * 101^3 = 8242408` (`SearchHit.exists_shifts_rev`) and, with the
  multiplier, at least `40 * 101^3 = 41212040` (`SearchHit.exists_many_rev`).

How to read the counts. They are lower bounds on the number of hits with the same first block, never exact
numbers. The hits counted are the images of the given one under shifts, reversals and powers of the
multiplier (`image`, `imageR`; that they are hits: `image_hit`, `imageR_hit`; that they are pairwise different:
`image_injective`, `imageR_injective`). They are one solution seen in many ways, not many different designs.
That a hit has no other image is not claimed. Not in Lean (reasoned): each free block that is symmetric up to
a shift halves the last count; a first block fixed by a group of order 25 would give 25 in place of 5.

The link with all solutions: every skew Goethals-Seidel quadruple of length 101 gives a hit with the same
first block, after reordering and negating free blocks (`skew404_search_iff` in HC/Skew404Search.lean), and a
hit is a quadruple (`searchHit_iff_quad` below: shift 50 is not forgotten, it follows from the row sums).






Kernel evaluation: `decide` on `95^5 = 1` in `ZMod 101` and on six congruences modulo 10. No `native_decide`.
Elementary mathematics.
-/
import HC.Skew404Search

open Finset

namespace HC
namespace Skew404

/-! ### Any length: what the autocorrelations do not see -/

section general
variable {n : ℕ} [NeZero n]

/-- A shift of the sequence does not change its autocorrelations. -/
theorem paf_shift (f : ZMod n → ℤ) (t s : ZMod n) : paf (fun x => f (x + t)) s = paf f s := by
  unfold paf
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
  show f (x + t) * f (x + s + t) = f (x + t) * f (x + t + s)
  rw [add_right_comm]

/-- Reading the sequence backwards does not change its autocorrelations. -/
theorem paf_reverse (f : ZMod n → ℤ) (s : ZMod n) : paf (fun x => f (-x)) s = paf f s := by
  unfold paf
  refine Fintype.sum_equiv ((Equiv.addRight s).trans (Equiv.neg _)) _ _ fun x => ?_
  show f (-x) * f (-(x + s)) = f (-(x + s)) * f (-(x + s) + s)
  rw [neg_add, neg_add_cancel_right, mul_comm]

/-- Changing every sign does not change the autocorrelations. -/
theorem paf_neg_seq (f : ZMod n → ℤ) (s : ZMod n) : paf (fun x => -f x) s = paf f s := by
  simp [paf]

/-- A multiplier `u` moves the autocorrelation at `s` to the one at `u s`. -/
theorem paf_dilate (u : (ZMod n)ˣ) (f : ZMod n → ℤ) (s : ZMod n) :
    paf (fun x : ZMod n => f (u * x)) s = paf f (u * s) := by
  unfold paf
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun x => ?_
  show f (u * x) * f (u * (x + s)) = f (u * x) * f (u * x + u * s)
  rw [mul_add]

/-- The autocorrelations of `x ↦ f (w x + t)`. -/
theorem paf_affine (w : (ZMod n)ˣ) (t : ZMod n) (f : ZMod n → ℤ) (s : ZMod n) :
    paf (fun x : ZMod n => f (w * x + t)) s = paf f (w * s) := by
  rw [← paf_shift f t (w * s)]
  exact paf_dilate w (fun y => f (y + t)) s

theorem sum_shift (f : ZMod n → ℤ) (t : ZMod n) : ∑ x, f (x + t) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl

theorem sum_reverse (f : ZMod n → ℤ) : ∑ x, f (-x) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

theorem sum_dilate (u : (ZMod n)ˣ) (f : ZMod n → ℤ) : ∑ x, f (u * x) = ∑ x, f x :=
  Fintype.sum_equiv (Units.mulLeft u) _ _ fun _ => rfl

variable {a b c d : ZMod n → ℤ}

/-- **The free blocks only count through their autocorrelations.** Replace the three free blocks by `±1`
sequences with the same autocorrelations: the quadruple stays a skew Goethals-Seidel quadruple. -/
theorem SkewGSQuad.congr_paf (h : SkewGSQuad n a b c d) {b' c' d' : ZMod n → ℤ}
    (hb : ∀ x, b' x = 1 ∨ b' x = -1) (hc : ∀ x, c' x = 1 ∨ c' x = -1) (hd : ∀ x, d' x = 1 ∨ d' x = -1)
    (pb : ∀ s, paf b' s = paf b s) (pc : ∀ s, paf c' s = paf c s) (pd : ∀ s, paf d' s = paf d s) :
    SkewGSQuad n a b' c' d' :=
  ⟨h.ha, hb, hc, hd, h.a_zero, h.a_skew, fun s hs => by rw [pb, pc, pd]; exact h.paf_sum s hs⟩

/-- One shift per free block. -/
theorem SkewGSQuad.shift (h : SkewGSQuad n a b c d) (t1 t2 t3 : ZMod n) :
    SkewGSQuad n a (fun x => b (x + t1)) (fun x => c (x + t2)) (fun x => d (x + t3)) :=
  h.congr_paf (fun _ => h.hb _) (fun _ => h.hc _) (fun _ => h.hd _) (paf_shift b t1) (paf_shift c t2)
    (paf_shift d t3)

theorem SkewGSQuad.reverse_b (h : SkewGSQuad n a b c d) : SkewGSQuad n a (fun x => b (-x)) c d :=
  h.congr_paf (fun _ => h.hb _) h.hc h.hd (paf_reverse b) (fun _ => rfl) (fun _ => rfl)

theorem SkewGSQuad.reverse_c (h : SkewGSQuad n a b c d) : SkewGSQuad n a b (fun x => c (-x)) d :=
  h.congr_paf h.hb (fun _ => h.hc _) h.hd (fun _ => rfl) (paf_reverse c) (fun _ => rfl)

theorem SkewGSQuad.reverse_d (h : SkewGSQuad n a b c d) : SkewGSQuad n a b c (fun x => d (-x)) :=
  h.congr_paf h.hb h.hc (fun _ => h.hd _) (fun _ => rfl) (fun _ => rfl) (paf_reverse d)

theorem SkewGSQuad.neg_b (h : SkewGSQuad n a b c d) : SkewGSQuad n a (fun x => -b x) c d :=
  h.congr_paf (fun x => GS.pm_neg (h.hb x)) h.hc h.hd (paf_neg_seq b) (fun _ => rfl) (fun _ => rfl)

theorem SkewGSQuad.neg_c (h : SkewGSQuad n a b c d) : SkewGSQuad n a b (fun x => -c x) d :=
  h.congr_paf h.hb (fun x => GS.pm_neg (h.hc x)) h.hd (fun _ => rfl) (paf_neg_seq c) (fun _ => rfl)

theorem SkewGSQuad.neg_d (h : SkewGSQuad n a b c d) : SkewGSQuad n a b c (fun x => -d x) :=
  h.congr_paf h.hb h.hc (fun x => GS.pm_neg (h.hd x)) (fun _ => rfl) (fun _ => rfl) (paf_neg_seq d)

theorem SkewGSQuad.swap_bc (h : SkewGSQuad n a b c d) : SkewGSQuad n a c b d :=
  ⟨h.ha, h.hc, h.hb, h.hd, h.a_zero, h.a_skew, fun s hs => by linarith [h.paf_sum s hs]⟩

theorem SkewGSQuad.swap_cd (h : SkewGSQuad n a b c d) : SkewGSQuad n a b d c :=
  ⟨h.ha, h.hb, h.hd, h.hc, h.a_zero, h.a_skew, fun s hs => by linarith [h.paf_sum s hs]⟩

/-- **One common multiplier on the four blocks.** -/
theorem SkewGSQuad.dilate (h : SkewGSQuad n a b c d) (u : (ZMod n)ˣ) :
    SkewGSQuad n (fun x => a (u * x)) (fun x => b (u * x)) (fun x => c (u * x)) (fun x => d (u * x)) := by
  refine ⟨fun _ => h.ha _, fun _ => h.hb _, fun _ => h.hc _, fun _ => h.hd _, ?_, fun x hx => ?_,
    fun s hs => ?_⟩
  · show a (u * 0) = 1
    rw [mul_zero]; exact h.a_zero
  · show a (u * -x) = -a (u * x)
    rw [mul_neg]; exact h.a_skew _ ((Units.mul_right_eq_zero u).not.mpr hx)
  · simp only [paf_dilate]
    exact h.paf_sum _ ((Units.mul_right_eq_zero u).not.mpr hs)

/-- If the multiplier keeps the first block, it acts on the three free blocks alone. -/
theorem SkewGSQuad.dilate_free (h : SkewGSQuad n a b c d) (u : (ZMod n)ˣ) (hinv : ∀ x, a (u * x) = a x) :
    SkewGSQuad n a (fun x => b (u * x)) (fun x => c (u * x)) (fun x => d (u * x)) := by
  have h' := h.dilate u
  rwa [show (fun x => a (u * x)) = a from funext hinv] at h'

/-- **All these symmetries at once.** Let the multiplier `v` keep the first block. Replace each free block
`f` by `x ↦ f (w x + t)`, with its own shift `t` and with `w = v` or `w = -v`. The result is again a skew
Goethals-Seidel quadruple. -/
theorem SkewGSQuad.affine (h : SkewGSQuad n a b c d) (v : (ZMod n)ˣ) (hinv : ∀ x, a (v * x) = a x)
    {w1 w2 w3 : (ZMod n)ˣ} (h1 : w1 = v ∨ w1 = -v) (h2 : w2 = v ∨ w2 = -v) (h3 : w3 = v ∨ w3 = -v)
    (t1 t2 t3 : ZMod n) :
    SkewGSQuad n a (fun x => b (w1 * x + t1)) (fun x => c (w2 * x + t2)) (fun x => d (w3 * x + t3)) := by
  have key : ∀ (f : ZMod n → ℤ) (w : (ZMod n)ˣ) (t s : ZMod n), (w = v ∨ w = -v) →
      paf (fun x : ZMod n => f (w * x + t)) s = paf f (v * s) := by
    intro f w t s hw
    rw [paf_affine]
    rcases hw with rfl | rfl
    · rfl
    · rw [Units.val_neg, neg_mul, GS.paf_neg]
  have pa : ∀ s, paf a (v * s) = paf a s := fun s => by
    rw [← paf_dilate v a s, show (fun x : ZMod n => a (v * x)) = a from funext hinv]
  refine ⟨h.ha, fun _ => h.hb _, fun _ => h.hc _, fun _ => h.hd _, h.a_zero, h.a_skew, fun s hs => ?_⟩
  rw [key b w1 t1 s h1, key c w2 t2 s h2, key d w3 t3 s h3, ← pa s]
  exact h.paf_sum _ ((Units.mul_right_eq_zero v).not.mpr hs)

/-- **Odd length** (a remark: only the condition on the first block is used). For even `n` no sequence is of
skew type: at `x = n / 2` it would be its own opposite. Odd length is necessary, not sufficient. -/
theorem SkewGSQuad.odd (h : SkewGSQuad n a b c d) : Odd n := by
  by_contra hodd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
  have hmpos : 0 < m := by have := NeZero.pos n; omega
  have hm0 : ((m : ℕ) : ZMod n) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd hmpos ((ZMod.natCast_eq_zero_iff m n).mp h0)
    omega
  have hneg : -((m : ℕ) : ZMod n) = m := by
    have h2 : ((m : ℕ) : ZMod n) + m = 0 := by
      rw [← Nat.cast_add, ← hm]; exact ZMod.natCast_self n
    exact neg_eq_of_add_eq_zero_left h2
  have hs := h.a_skew _ hm0
  rw [hneg] at hs
  rcases h.ha (m : ZMod n) with h1 | h1 <;> rw [h1] at hs <;> norm_num at hs

end general

/-! ### Prime length: which maps can fix a sequence -/

section prime
variable {p : ℕ} [Fact p.Prime]

/-- A sequence of prime length that is unchanged by a non-zero shift is constant. -/
theorem eq_const_of_shift {f : ZMod p → ℤ} {t : ZMod p} (ht : t ≠ 0) (h : ∀ x, f (x + t) = f x)
    (x : ZMod p) : f x = f 0 := by
  have key : ∀ k : ℕ, f ((k : ZMod p) * t) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  have hx : x = ((x * t⁻¹).val : ZMod p) * t := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ht]
  rw [hx]; exact key _

/-- A `±1` sequence of prime length `p` whose row sum is not `±p` is unchanged by no non-zero shift. -/
theorem shift_eq_zero {f : ZMod p → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hs : (∑ x, f x) ^ 2 ≠ (p : ℤ) ^ 2) {t : ZMod p} (h : ∀ x, f (x + t) = f x) : t = 0 := by
  by_contra ht
  apply hs
  have hc : ∀ x, f x = f 0 := eq_const_of_shift ht h
  rw [Finset.sum_congr rfl fun x _ => hc x, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rcases hf 0 with h0 | h0 <;> rw [h0] <;> ring

/-- Two shifts of such a sequence that give the same sequence are the same shift. -/
theorem shift_inj {f : ZMod p → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hs : (∑ x, f x) ^ 2 ≠ (p : ℤ) ^ 2) {t t' : ZMod p} (h : ∀ x, f (x + t) = f (x + t')) : t = t' := by
  have h0 : t' - t = 0 := shift_eq_zero hf hs fun y => by
    have hy := h (y - t)
    rw [sub_add_cancel] at hy
    rw [hy]; congr 1; ring
  exact (sub_eq_zero.mp h0).symm

/-- **Row sum of a sequence with an affine symmetry.** A `±1` sequence of prime length that is unchanged by
`x ↦ u x + t`, with `u ≠ 1` of odd order `h`, has row sum `±1` modulo `2h`. (The length is then odd: modulo 2
the only unit is 1.) A necessary condition on the row sum, nothing more. -/
theorem rowSum_of_affine {f : ZMod p → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (u : (ZMod p)ˣ) (hu : u ≠ 1) (hodd : Odd (orderOf u)) (t : ZMod p)
    (h : ∀ x, f (u * x + t) = f x) :
    (∑ x, f x) ≡ 1 [ZMOD 2 * orderOf u] ∨ (∑ x, f x) ≡ -1 [ZMOD 2 * orderOf u] := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hu (Subsingleton.elim u 1)
  have h1 : (1 - (u : ZMod p)) ≠ 0 := fun h0 =>
    hu (Units.ext (by rw [Units.val_one]; exact (sub_eq_zero.mp h0).symm))
  -- the fixed point of `x ↦ u x + t`
  obtain ⟨x0, hfix⟩ : ∃ x0 : ZMod p, (u : ZMod p) * x0 + t = x0 :=
    ⟨t * (1 - (u : ZMod p))⁻¹, by field_simp; ring⟩
  -- moved to the fixed point, the sequence is unchanged by `x ↦ u x`
  have ginv : ∀ y, f ((u : ZMod p) * y + x0) = f (y + x0) := fun y => by
    rw [← h (y + x0)]
    congr 1
    rw [mul_add, add_assoc, hfix]
  -- the multipliers that keep it form a group
  let S : Subgroup (ZMod p)ˣ :=
    { carrier := {v | ∀ y, f ((v : ZMod p) * y + x0) = f (y + x0)}
      one_mem' := fun y => by simp
      mul_mem' := fun {v w} hv hw y => by
        show f (((v * w : (ZMod p)ˣ) : ZMod p) * y + x0) = f (y + x0)
        rw [Units.val_mul, mul_assoc, hv, hw]
      inv_mem' := fun {v} hv y => by
        show f (((v⁻¹ : (ZMod p)ˣ) : ZMod p) * y + x0) = f (y + x0)
        have hy := hv (((v⁻¹ : (ZMod p)ˣ) : ZMod p) * y)
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hy
        exact hy.symm }
  have hle : Subgroup.zpowers u ≤ S := Subgroup.zpowers_le.mpr ginv
  have hcard : Nat.card (Subgroup.zpowers u) = orderOf u := Nat.card_zpowers u
  have key := Obstruction.rowSum_modEq hp2 (Subgroup.zpowers u) (by rw [hcard]; exact hodd)
    (fun y => f (y + x0)) (fun _ => hf _) (fun v hv y => hle hv y)
  rw [hcard, sum_shift f x0] at key
  exact key

end prime

/-! ### Length 101 -/

section at101
variable {a b c d : ZMod 101 → ℤ}

/-- A `±1` sequence of length 101 whose row sum is 3, 13 or 15 in absolute value is unchanged by no map
`x ↦ u x + t` with `u` of order 5: its row sum would be `±1` modulo 10. -/
theorem no_affine_fixed_101 {f : ZMod 101 → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hs : (∑ x, f x).natAbs = 3 ∨ (∑ x, f x).natAbs = 13 ∨ (∑ x, f x).natAbs = 15)
    (u : (ZMod 101)ˣ) (hu : orderOf u = 5) (t : ZMod 101) : ¬ ∀ x, f (u * x + t) = f x := by
  intro h
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hu1 : u ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hu; omega
  have key := rowSum_of_affine hf u hu1 (by rw [hu]; decide) t h
  rw [hu] at key
  have h10 : (2 : ℤ) * ((5 : ℕ) : ℤ) = 10 := by norm_num
  rw [h10] at key
  have hcases : ∀ r : ℤ, (r = 3 ∨ r = -3 ∨ r = 13 ∨ r = -13 ∨ r = 15 ∨ r = -15) →
      ¬ (r ≡ 1 [ZMOD 10] ∨ r ≡ -1 [ZMOD 10]) := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  exact hcases _ (by omega) key

/-- **No free block with a symmetry of order 5.** In a skew Goethals-Seidel quadruple over `ZMod 101`, none
of the three free blocks is unchanged by a map `x ↦ u x + t` with `u` of order 5. -/
theorem SkewGSQuad.no_affine_fixed (h : SkewGSQuad 101 a b c d) (u : (ZMod 101)ˣ) (hu : orderOf u = 5)
    (t : ZMod 101) :
    ¬ (∀ x, b (u * x + t) = b x) ∧ ¬ (∀ x, c (u * x + t) = c x) ∧ ¬ (∀ x, d (u * x + t) = d x) := by
  have hr := skew404_rowSums h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  refine ⟨no_affine_fixed_101 h.hb ?_ u hu t, no_affine_fixed_101 h.hc ?_ u hu t,
    no_affine_fixed_101 h.hd ?_ u hu t⟩ <;>
  rcases hr with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
  simp [e1, e2, e3]

/-- **Stronger form** (a corollary of `no_affine_fixed`: such a group has an element of order 5). In a
skew Goethals-Seidel quadruple over `ZMod 101`, none of the three free blocks is invariant under a group of
multipliers whose order is divisible by 5. Nothing is said of the first block. -/
theorem SkewGSQuad.no_invariant_block (h : SkewGSQuad 101 a b c d) (U : Subgroup (ZMod 101)ˣ)
    (h5 : 5 ∣ Nat.card U) :
    ¬ (∀ u ∈ U, ∀ x, b ((u : ZMod 101) * x) = b x) ∧ ¬ (∀ u ∈ U, ∀ x, c ((u : ZMod 101) * x) = c x) ∧
      ¬ (∀ u ∈ U, ∀ x, d ((u : ZMod 101) * x) = d x) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 5 h5
  have hu : orderOf (g : (ZMod 101)ˣ) = 5 := by rw [Subgroup.orderOf_coe]; exact hg
  have key := h.no_affine_fixed (g : (ZMod 101)ˣ) hu 0
  simp only [add_zero] at key
  exact ⟨fun hb => key.1 (hb _ g.2), fun hc => key.2.1 (hc _ g.2), fun hd => key.2.2 (hd _ g.2)⟩

/-- A search hit is a skew Goethals-Seidel quadruple with row sums 3, 13, 15 in this order. -/
theorem searchHit_iff_quad :
    SearchHit a b c d ↔ SkewGSQuad 101 a b c d ∧ ∑ x, b x = 3 ∧ ∑ x, c x = 13 ∧ ∑ x, d x = 15 := by
  constructor
  · exact fun h => ⟨h.toQuad, h.sum_b, h.sum_c, h.sum_d⟩
  · rintro ⟨h, sb, sc, sd⟩
    refine ⟨h.ha, h.hb, h.hc, h.hd, h.a_zero, h.a_skew, sb, sc, sd, fun k h1 h2 =>
      h.paf_sum _ fun h0 => ?_⟩
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k 101).mp h0)
    omega

/-- The image of three free blocks under the multiplier `u ^ k` (`k = 0, ..., 4`) and one shift per block. -/
def image (u : (ZMod 101)ˣ) (b c d : ZMod 101 → ℤ) (q : Fin 5 × ZMod 101 × ZMod 101 × ZMod 101) :
    (ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ) :=
  (fun x => b (((u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.1),
   fun x => c (((u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.2.1),
   fun x => d (((u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.2.2))

/-- If the multiplier `u` keeps the first block, every image of a hit is a hit with the same first block. -/
theorem SearchHit.image_hit (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hinv : ∀ x, a (u * x) = a x)
    (q : Fin 5 × ZMod 101 × ZMod 101 × ZMod 101) :
    SearchHit a (image u b c d q).1 (image u b c d q).2.1 (image u b c d q).2.2 := by
  have hpow : ∀ k : ℕ, ∀ x, a (((u ^ k : (ZMod 101)ˣ) : ZMod 101) * x) = a x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ, Units.val_mul, mul_assoc, ih, hinv]
  exact searchHit_iff_quad.mpr
    ⟨(h.toQuad.shift q.2.1 q.2.2.1 q.2.2.2).dilate_free (u ^ q.1.val) (hpow _),
      (sum_dilate _ fun y => b (y + q.2.1)).trans ((sum_shift b _).trans h.sum_b),
      (sum_dilate _ fun y => c (y + q.2.2.1)).trans ((sum_shift c _).trans h.sum_c),
      (sum_dilate _ fun y => d (y + q.2.2.2)).trans ((sum_shift d _).trans h.sum_d)⟩

/-- **The images of a hit are pairwise different**, when `u` has order 5. Nothing is asked of `a` here: only
the `±1` property and the row sums of `b`, `c`, `d` are used. -/
theorem SearchHit.image_injective (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hu : orderOf u = 5) :
    Function.Injective (image u b c d) := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hsb : (∑ x, b x) ^ 2 ≠ ((101 : ℕ) : ℤ) ^ 2 := by rw [h.sum_b]; norm_num
  have hsc : (∑ x, c x) ^ 2 ≠ ((101 : ℕ) : ℤ) ^ 2 := by rw [h.sum_c]; norm_num
  have hsd : (∑ x, d x) ^ 2 ≠ ((101 : ℕ) : ℤ) ^ 2 := by rw [h.sum_d]; norm_num
  have e5 : u ^ 5 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  rintro ⟨i, t1, t2, t3⟩ ⟨j, s1, s2, s3⟩ heq
  have hb : ∀ x, b (((u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t1)
      = b (((u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s1) :=
    fun x => congrFun (congrArg Prod.fst heq) x
  have hc : ∀ x, c (((u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t2)
      = c (((u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s2) :=
    fun x => congrFun (congrArg (fun T => T.2.1) heq) x
  have hd : ∀ x, d (((u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t3)
      = d (((u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s3) :=
    fun x => congrFun (congrArg (fun T => T.2.2) heq) x
  have hcancel : ∀ (w : (ZMod 101)ˣ) (z : ZMod 101), (w : ZMod 101) * (((w⁻¹ : (ZMod 101)ˣ) : ZMod 101) * z) = z :=
    fun w z => by rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  -- step 1: the two multipliers are the same, or `b` would have a symmetry of order 5
  have hij : u ^ i.val = u ^ j.val := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : (ZMod 101)ˣ, v = u ^ j.val * (u ^ i.val)⁻¹ := ⟨_, rfl⟩
    have hv1 : v ≠ 1 := fun h1 => hne (by rw [hv, mul_inv_eq_one] at h1; exact h1.symm)
    have hv5 : v ^ 5 = 1 := by
      rw [hv, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j.val 5, mul_comm i.val 5, pow_mul, pow_mul,
        e5, one_pow, one_pow, inv_one, mul_one]
    have hov : orderOf v = 5 := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime hv5 hv1
    refine no_affine_fixed_101 h.hb (Or.inl (by rw [h.sum_b]; rfl)) v hov (s1 - v * t1) fun y => ?_
    have hy := hb (((u ^ i.val)⁻¹ : (ZMod 101)ˣ) * (y - t1))
    rw [hcancel, sub_add_cancel] at hy
    rw [hy]
    congr 1
    rw [hv, Units.val_mul]
    ring
  have hfin : i = j :=
    Fin.ext (pow_injOn_Iio_orderOf (by rw [hu]; exact i.isLt) (by rw [hu]; exact j.isLt) hij)
  subst hfin
  -- step 2: with the same multiplier, each block gives its shift
  have e1 : t1 = s1 := shift_inj h.hb hsb fun y => by
    have hy := hb (((u ^ i.val)⁻¹ : (ZMod 101)ˣ) * y)
    rwa [hcancel] at hy
  have e2 : t2 = s2 := shift_inj h.hc hsc fun y => by
    have hy := hc (((u ^ i.val)⁻¹ : (ZMod 101)ˣ) * y)
    rwa [hcancel] at hy
  have e3 : t3 = s3 := shift_inj h.hd hsd fun y => by
    have hy := hd (((u ^ i.val)⁻¹ : (ZMod 101)ˣ) * y)
    rwa [hcancel] at hy
  rw [e1, e2, e3]

/-- **A hit never comes alone.** One hit gives at least `101^3 = 1030301` pairwise different hits with the
same first block: one shift per free block. A lower bound, not an exact number; the hits are the shifts of
the given one (the proof takes them), not different designs. -/
theorem SearchHit.exists_shifts (h : SearchHit a b c d) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 101 ^ 3 ∧ ∀ T ∈ S, SearchHit a T.1 T.2.1 T.2.2 := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  let F : ZMod 101 × ZMod 101 × ZMod 101 → (ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ) :=
    fun t => (fun x => b (x + t.1), fun x => c (x + t.2.1), fun x => d (x + t.2.2))
  have hF : Function.Injective F := by
    rintro ⟨t1, t2, t3⟩ ⟨s1, s2, s3⟩ heq
    have e1 : t1 = s1 := shift_inj h.hb (by rw [h.sum_b]; norm_num)
      fun x => congrFun (congrArg Prod.fst heq) x
    have e2 : t2 = s2 := shift_inj h.hc (by rw [h.sum_c]; norm_num)
      fun x => congrFun (congrArg (fun T => T.2.1) heq) x
    have e3 : t3 = s3 := shift_inj h.hd (by rw [h.sum_d]; norm_num)
      fun x => congrFun (congrArg (fun T => T.2.2) heq) x
    rw [e1, e2, e3]
  refine ⟨Finset.univ.map ⟨F, hF⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
    simp [ZMod.card]
  · rw [Finset.forall_mem_map]
    exact fun t _ => searchHit_iff_quad.mpr ⟨h.toQuad.shift _ _ _, (sum_shift b _).trans h.sum_b,
      (sum_shift c _).trans h.sum_c, (sum_shift d _).trans h.sum_d⟩

/-- **With a multiplier of order 5 that keeps the first block**, one hit gives at least `5 * 101^3 = 5151505`
pairwise different hits with the same first block: the images under `image`. A lower bound. -/
theorem SearchHit.exists_many (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hu : orderOf u = 5)
    (hinv : ∀ x, a (u * x) = a x) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 5 * 101 ^ 3 ∧ ∀ T ∈ S, SearchHit a T.1 T.2.1 T.2.2 := by
  refine ⟨Finset.univ.map ⟨image u b c d, h.image_injective u hu⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
    simp [ZMod.card]
  · rw [Finset.forall_mem_map]
    exact fun q _ => h.image_hit u hinv q

/-- Hypotheses that can be met: `95` is a multiplier of order 5 modulo 101. -/
theorem orderOf_95 : orderOf (ZMod.unitOfCoprime 95 (by norm_num) : (ZMod 101)ˣ) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime (Units.ext ?_) fun h1 => ?_
  · rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    decide
  · have h2 := congrArg Units.val h1
    rw [ZMod.coe_unitOfCoprime, Units.val_one] at h2
    exact absurd h2 (by decide)

/-! ### Length 101, with the reversals -/

/-- `1` or `-1`, as a multiplier. -/
def sgn (e : Bool) : (ZMod 101)ˣ := if e then -1 else 1

theorem sgn_sq (e : Bool) : sgn e ^ 2 = 1 := by
  cases e
  · show (1 : (ZMod 101)ˣ) ^ 2 = 1
    exact one_pow 2
  · show (-1 : (ZMod 101)ˣ) ^ 2 = 1
    exact neg_one_sq

theorem sgn_pow_five (e : Bool) : sgn e ^ 5 = sgn e := by
  cases e
  · show (1 : (ZMod 101)ˣ) ^ 5 = 1
    exact one_pow 5
  · show (-1 : (ZMod 101)ˣ) ^ 5 = -1
    exact Odd.neg_one_pow (by decide)

theorem sgn_injective : Function.Injective sgn := by
  have hneg : (-1 : (ZMod 101)ˣ) ≠ 1 := fun h =>
    absurd (congrArg Units.val h) (by rw [Units.val_neg, Units.val_one]; decide)
  intro e e' h
  cases e <;> cases e'
  · rfl
  · exact absurd h.symm hneg
  · exact absurd h hneg
  · rfl

theorem sgn_mul_cases (e : Bool) (v : (ZMod 101)ˣ) : sgn e * v = v ∨ sgn e * v = -v := by
  cases e
  · exact Or.inl (one_mul v)
  · exact Or.inr (neg_one_mul v)

/-- **Two affine images that agree are the same image.** Let `f` be a `±1` sequence of length 101 with row
sum 3, 13 or 15 in absolute value that is not symmetric up to a shift. If `x ↦ f (w x + t)` and
`x ↦ f (w' x + t')` are the same sequence, then `w = w'` and `t = t'`. Any two multipliers are allowed: a
multiplier other than 1 has a power equal to `-1` or a power of order 5. -/
theorem affine_inj_101 {f : ZMod 101 → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hs : (∑ x, f x).natAbs = 3 ∨ (∑ x, f x).natAbs = 13 ∨ (∑ x, f x).natAbs = 15)
    (hsym : ∀ t, ¬ ∀ x, f (-x + t) = f x) {w w' : (ZMod 101)ˣ}
    {t t' : ZMod 101} (h : ∀ x, f (w * x + t) = f (w' * x + t')) : w = w' ∧ t = t' := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ : ∃ g : (ZMod 101)ˣ, g = w' * w⁻¹ := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ZMod 101, s = t' - g * t := ⟨_, rfl⟩
  -- the sequence is unchanged by `y ↦ g y + s`
  have hfix : ∀ y, f (g * y + s) = f y := fun y => by
    have hy := h (((w⁻¹ : (ZMod 101)ˣ) : ZMod 101) * (y - t))
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel] at hy
    rw [hy]
    congr 1
    rw [hsdef, hg, Units.val_mul]
    ring
  -- and by every power of that map
  have hpow : ∀ k : ℕ, ∃ s' : ZMod 101, ∀ y, f (((g ^ k : (ZMod 101)ˣ) : ZMod 101) * y + s') = f y := by
    intro k
    induction k with
    | zero => exact ⟨0, fun y => by simp⟩
    | succ k ih =>
      obtain ⟨s', hs'⟩ := ih
      refine ⟨((g ^ k : (ZMod 101)ˣ) : ZMod 101) * s + s', fun y => ?_⟩
      have e1 := hs' (g * y + s)
      rw [hfix y] at e1
      rw [← e1]
      congr 1
      rw [pow_succ, Units.val_mul]
      ring
  have hsq : (∑ x, f x) ^ 2 ≠ ((101 : ℕ) : ℤ) ^ 2 := by
    have hr : ∀ r : ℤ, (r.natAbs = 3 ∨ r.natAbs = 13 ∨ r.natAbs = 15) → r ^ 2 ≠ ((101 : ℕ) : ℤ) ^ 2 := by
      intro r hr
      have h6 : r = 3 ∨ r = -3 ∨ r = 13 ∨ r = -13 ∨ r = 15 ∨ r = -15 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact hr _ hs
  have hg100 : g ^ 100 = 1 := ZMod.units_pow_card_sub_one_eq_one 101 g
  have hg1 : g = 1 := by
    by_contra hne
    -- no power of `g` is `-1`: the sequence would be symmetric up to a shift
    have hneg : ∀ k : ℕ, ((g ^ k : (ZMod 101)ˣ) : ZMod 101) = -1 → False := by
      intro k hk
      obtain ⟨s', hs'⟩ := hpow k
      exact hsym s' fun y => by
        have := hs' y
        rwa [hk, neg_one_mul] at this
    -- no power of `g` has order 5: the row sum forbids it
    have hfive : ∀ k : ℕ, g ^ k ≠ 1 → (g ^ k) ^ 5 = 1 → False := by
      intro k h1 h5
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      obtain ⟨s', hs'⟩ := hpow k
      exact no_affine_fixed_101 hf hs (g ^ k) (orderOf_eq_prime h5 h1) s' hs'
    -- a unit whose square is 1 is 1 or -1
    have hsq1 : ∀ v : (ZMod 101)ˣ, v ^ 2 = 1 → v = 1 ∨ (v : ZMod 101) = -1 := by
      intro v hv
      have hv' : (v : ZMod 101) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hv, Units.val_one]
      rcases sq_eq_one_iff.mp hv' with h1 | h1
      · exact Or.inl (Units.ext (by rw [h1, Units.val_one]))
      · exact Or.inr h1
    by_cases h4 : g ^ 4 = 1
    · -- order 2 or 4: `g` or `g^2` is `-1`
      rcases hsq1 (g ^ 2) (by rw [← pow_mul]; exact h4) with h2 | h2
      · rcases hsq1 g h2 with h1 | h1
        · exact hne h1
        · exact hneg 1 (by rw [pow_one]; exact h1)
      · exact hneg 2 h2
    · -- otherwise `g^4` or `g^20` has order 5
      by_cases h20 : g ^ 20 = 1
      · exact hfive 4 h4 (by rw [← pow_mul]; exact h20)
      · exact hfive 20 h20 (by rw [← pow_mul]; exact hg100)
  have hs0 : s = 0 := shift_eq_zero hf hsq fun y => by
    have := hfix y
    rwa [hg1, Units.val_one, one_mul] at this
  refine ⟨?_, ?_⟩
  · rw [hg1] at hg
    exact (mul_inv_eq_one.mp hg.symm).symm
  · rw [hs0, hg1, Units.val_one, one_mul] at hsdef
    exact (sub_eq_zero.mp hsdef.symm).symm

/-- **No affine symmetry at all.** A `±1` sequence of length 101 with row sum 3, 13 or 15 in absolute value
that is not symmetric up to a shift is unchanged by no map `x ↦ w x + t` other than the identity. -/
theorem affine_fixed_101 {f : ZMod 101 → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hs : (∑ x, f x).natAbs = 3 ∨ (∑ x, f x).natAbs = 13 ∨ (∑ x, f x).natAbs = 15)
    (hsym : ∀ t, ¬ ∀ x, f (-x + t) = f x) {w : (ZMod 101)ˣ} {t : ZMod 101}
    (h : ∀ x, f (w * x + t) = f x) : w = 1 ∧ t = 0 :=
  affine_inj_101 hf hs hsym (w := w) (w' := 1) (t := t) (t' := 0) fun x => by rw [h x]; simp

/-- The general form of the symmetries, for hits: a multiplier `v` that keeps the first block, one shift per
free block, and for each free block the choice between `v` and `-v`. -/
theorem SearchHit.affine (h : SearchHit a b c d) (v : (ZMod 101)ˣ) (hinv : ∀ x, a (v * x) = a x)
    {w1 w2 w3 : (ZMod 101)ˣ} (h1 : w1 = v ∨ w1 = -v) (h2 : w2 = v ∨ w2 = -v) (h3 : w3 = v ∨ w3 = -v)
    (t1 t2 t3 : ZMod 101) :
    SearchHit a (fun x => b (w1 * x + t1)) (fun x => c (w2 * x + t2)) (fun x => d (w3 * x + t3)) := by
  have hsum : ∀ (f : ZMod 101 → ℤ) (w : (ZMod 101)ˣ) (t : ZMod 101), ∑ x, f (w * x + t) = ∑ x, f x :=
    fun f w t => (sum_dilate w fun y => f (y + t)).trans (sum_shift f t)
  exact searchHit_iff_quad.mpr ⟨h.toQuad.affine v hinv h1 h2 h3 t1 t2 t3,
    (hsum b w1 t1).trans h.sum_b, (hsum c w2 t2).trans h.sum_c, (hsum d w3 t3).trans h.sum_d⟩

/-- The image of three free blocks under the multiplier `u ^ k` (`k = 0, ..., 4`), with one shift and one
optional reversal per block. -/
def imageR (u : (ZMod 101)ˣ) (b c d : ZMod 101 → ℤ)
    (q : Fin 5 × (Bool × ZMod 101) × (Bool × ZMod 101) × (Bool × ZMod 101)) :
    (ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ) :=
  (fun x => b (((sgn q.2.1.1 * u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.1.2),
   fun x => c (((sgn q.2.2.1.1 * u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.2.1.2),
   fun x => d (((sgn q.2.2.2.1 * u ^ q.1.val : (ZMod 101)ˣ) : ZMod 101) * x + q.2.2.2.2))

/-- If the multiplier `u` keeps the first block, every such image of a hit is a hit with the same first
block. -/
theorem SearchHit.imageR_hit (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hinv : ∀ x, a (u * x) = a x)
    (q : Fin 5 × (Bool × ZMod 101) × (Bool × ZMod 101) × (Bool × ZMod 101)) :
    SearchHit a (imageR u b c d q).1 (imageR u b c d q).2.1 (imageR u b c d q).2.2 := by
  have hpow : ∀ k : ℕ, ∀ x, a (((u ^ k : (ZMod 101)ˣ) : ZMod 101) * x) = a x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ, Units.val_mul, mul_assoc, ih, hinv]
  exact h.affine (u ^ q.1.val) (hpow _) (sgn_mul_cases q.2.1.1 _) (sgn_mul_cases q.2.2.1.1 _)
    (sgn_mul_cases q.2.2.2.1 _) q.2.1.2 q.2.2.1.2 q.2.2.2.2

/-- **These images are pairwise different**, when `u` has order 5 and no free block is symmetric up to a
shift. All three conditions are needed: a block with `f (t - x) = f x` has its reversal among its shifts.
Nothing is asked of `a` here. -/
theorem SearchHit.imageR_injective (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hu : orderOf u = 5)
    (hb : ∀ t, ¬ ∀ x, b (-x + t) = b x) (hc : ∀ t, ¬ ∀ x, c (-x + t) = c x)
    (hd : ∀ t, ¬ ∀ x, d (-x + t) = d x) : Function.Injective (imageR u b c d) := by
  have e5 : u ^ 5 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  -- a multiplier `± u^k` determines its sign and its exponent
  have hdec : ∀ (e e' : Bool) (i j : Fin 5), sgn e * u ^ i.val = sgn e' * u ^ j.val → e = e' ∧ i = j := by
    intro e e' i j heq
    have h5 : ∀ (e : Bool) (k : ℕ), (sgn e * u ^ k) ^ 5 = sgn e := by
      intro e k
      rw [mul_pow, ← pow_mul, mul_comm k 5, pow_mul, e5, one_pow, mul_one, sgn_pow_five]
    have he : e = e' := sgn_injective (by rw [← h5 e i.val, ← h5 e' j.val, heq])
    subst he
    exact ⟨rfl, Fin.ext (pow_injOn_Iio_orderOf (by rw [hu]; exact i.isLt) (by rw [hu]; exact j.isLt)
      (mul_left_cancel heq))⟩
  rintro ⟨i, ⟨e1, t1⟩, ⟨e2, t2⟩, ⟨e3, t3⟩⟩ ⟨j, ⟨g1, s1⟩, ⟨g2, s2⟩, ⟨g3, s3⟩⟩ heq
  have hbq : ∀ x, b (((sgn e1 * u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t1)
      = b (((sgn g1 * u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s1) :=
    fun x => congrFun (congrArg Prod.fst heq) x
  have hcq : ∀ x, c (((sgn e2 * u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t2)
      = c (((sgn g2 * u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s2) :=
    fun x => congrFun (congrArg (fun T => T.2.1) heq) x
  have hdq : ∀ x, d (((sgn e3 * u ^ i.val : (ZMod 101)ˣ) : ZMod 101) * x + t3)
      = d (((sgn g3 * u ^ j.val : (ZMod 101)ˣ) : ZMod 101) * x + s3) :=
    fun x => congrFun (congrArg (fun T => T.2.2) heq) x
  obtain ⟨w1, r1⟩ := affine_inj_101 h.hb (Or.inl (by rw [h.sum_b]; rfl)) hb hbq
  obtain ⟨w2, r2⟩ := affine_inj_101 h.hc (Or.inr (Or.inl (by rw [h.sum_c]; rfl))) hc hcq
  obtain ⟨w3, r3⟩ := affine_inj_101 h.hd (Or.inr (Or.inr (by rw [h.sum_d]; rfl))) hd hdq
  obtain ⟨k1, kij⟩ := hdec _ _ _ _ w1
  obtain ⟨k2, -⟩ := hdec _ _ _ _ w2
  obtain ⟨k3, -⟩ := hdec _ _ _ _ w3
  rw [k1, k2, k3, kij, r1, r2, r3]

/-- **With the reversals, no multiplier.** If no free block is symmetric up to a shift (an assumption), one
hit gives at least `8 * 101^3 = 8242408` pairwise different hits with the same first block. -/
theorem SearchHit.exists_shifts_rev (h : SearchHit a b c d)
    (hb : ∀ t, ¬ ∀ x, b (-x + t) = b x) (hc : ∀ t, ¬ ∀ x, c (-x + t) = c x)
    (hd : ∀ t, ¬ ∀ x, d (-x + t) = d x) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 8 * 101 ^ 3 ∧ ∀ T ∈ S, SearchHit a T.1 T.2.1 T.2.2 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 101)ˣ, orderOf u = 5 := ⟨_, orderOf_95⟩
  have h0 : ∀ e : Bool, sgn e * u ^ (0 : Fin 5).val = 1 ∨ sgn e * u ^ (0 : Fin 5).val = -1 := by
    intro e
    have hz : u ^ (0 : Fin 5).val = 1 := by simp
    rw [hz]
    exact sgn_mul_cases e 1
  let F : (Bool × ZMod 101) × (Bool × ZMod 101) × (Bool × ZMod 101) →
      (ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ) := fun q => imageR u b c d (0, q)
  have hF : Function.Injective F :=
    (h.imageR_injective u hu hb hc hd).comp (Prod.mk_right_injective 0)
  refine ⟨Finset.univ.map ⟨F, hF⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
    simp [ZMod.card]
  · rw [Finset.forall_mem_map]
    exact fun q _ => h.affine 1 (fun x => by simp) (h0 q.1.1) (h0 q.2.1.1) (h0 q.2.2.1) q.1.2 q.2.1.2
      q.2.2.2

/-- **With the reversals and a multiplier of order 5 that keeps the first block.** If no free block is
symmetric up to a shift (an assumption), one hit gives at least `40 * 101^3 = 41212040` pairwise different
hits with the same first block: the images under `imageR`. A lower bound. -/
theorem SearchHit.exists_many_rev (h : SearchHit a b c d) (u : (ZMod 101)ˣ) (hu : orderOf u = 5)
    (hinv : ∀ x, a (u * x) = a x) (hb : ∀ t, ¬ ∀ x, b (-x + t) = b x)
    (hc : ∀ t, ¬ ∀ x, c (-x + t) = c x) (hd : ∀ t, ¬ ∀ x, d (-x + t) = d x) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 40 * 101 ^ 3 ∧ ∀ T ∈ S, SearchHit a T.1 T.2.1 T.2.2 := by
  refine ⟨Finset.univ.map ⟨imageR u b c d, h.imageR_injective u hu hb hc hd⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
    simp [ZMod.card]
  · rw [Finset.forall_mem_map]
    exact fun q _ => h.imageR_hit u hinv q

end at101

/-! ### Checks -/

/-- The symmetries in use on a real quadruple (length 5, order 20): swap two free blocks, change the signs
of one, shift the three, read one backwards. -/
example : SkewGSQuad 5 (Cert.ofMask 5 Cert.mA20) (fun x => Cert.ofMask 5 Cert.mC20 (-x + 2))
    (fun x => -Cert.ofMask 5 Cert.mB20 (x + 1)) (fun x => Cert.ofMask 5 Cert.mD20 (x + 3)) :=
  (skewGSQuad_five.swap_bc.neg_c.shift 2 1 3).reverse_b

/-- A real quadruple has odd length. -/
example : Odd 5 := skewGSQuad_five.odd

/-- **Control.** The condition on the row sum in `shift_inj` cannot be dropped: the constant sequence of
length 3 has row sum 3 and all its shifts agree. -/
theorem shift_control : ∃ f : ZMod 3 → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧ (∑ x, f x) ^ 2 = ((3 : ℕ) : ℤ) ^ 2 ∧
    (∀ x, f (x + 1) = f (x + 0)) ∧ (1 : ZMod 3) ≠ 0 :=
  ⟨fun _ => 1, fun _ => Or.inl rfl, by decide, fun _ => rfl, by decide⟩

end Skew404
end HC
