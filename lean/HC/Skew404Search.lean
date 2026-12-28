/-
What a skew Goethals-Seidel solution of order 404 = 4 * 101 must look like, and the exact finite
problem that a computer search has to solve. No matrix is claimed here: whether such a solution exists is OPEN.

General facts (any `n`):
* `SkewGSQuad n a b c d`: the hypotheses of `HC.skewGoethalsSeidel`, bundled.
* `SkewGSQuad.sum_sq`: the row sums of the three free blocks satisfy `b² + c² + d² = 4n - 1`.
* `last_lag`: if the squares of the four row sums add up to `4n` and the autocorrelations cancel at every
  non-zero shift except `t` and `-t`, they also cancel at `t`. So one lag never needs to be tested.

Order 404:
* `skew404_rowSums`: up to order and sign, the row sums of `b, c, d` are 3, 13, 15.
* `no_two_skew_404`: none of the free blocks `b, c, d` is of skew type (402 is not a sum of two squares).
* `skew404_search_iff`: a solution exists if and only if one exists with row sums exactly 3, 13, 15 in this
  order; for that it is enough that the autocorrelations cancel at the 49 lags 1, ..., 49.
* `hasSkewOrder_404_of_search`: such data give a skew Hadamard matrix of order 404.

Kernel evaluation: `decide +kernel` for two bounded searches for sums of squares (at most 21³ cases) and for
one small control at `n = 5`; the order 20 example reuses the kernel checks of HC/Certificate.lean. No `native_decide`. Elementary mathematics, no novelty claim.
-/
import HC.T3.Checker
import HC.Obstruction

open Finset

namespace HC
namespace Skew404

/-- Four `±1` sequences on `ZMod n`, the first of skew type, with autocorrelations that sum to zero at every
non-zero shift: the hypotheses of `HC.skewGoethalsSeidel`. -/
structure SkewGSQuad (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ) : Prop where
  ha : ∀ x, a x = 1 ∨ a x = -1
  hb : ∀ x, b x = 1 ∨ b x = -1
  hc : ∀ x, c x = 1 ∨ c x = -1
  hd : ∀ x, d x = 1 ∨ d x = -1
  a_zero : a 0 = 1
  a_skew : ∀ x, x ≠ 0 → a (-x) = -a x
  paf_sum : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0

section general
variable {n : ℕ} [NeZero n] {a b c d : ZMod n → ℤ}

theorem SkewGSQuad.hasSkewOrder (h : SkewGSQuad n a b c d) : HasSkewOrder (4 * n) :=
  skewGoethalsSeidel n a b c d h.ha h.hb h.hc h.hd h.a_zero h.a_skew h.paf_sum

/-- The row sums of the three free blocks: `b² + c² + d² = 4n - 1`. -/
theorem SkewGSQuad.sum_sq (h : SkewGSQuad n a b c d) :
    (∑ x, b x) ^ 2 + (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 4 * (n : ℤ) - 1 := by
  have h4 := Obstruction.sum_sq_four a b c d h.ha h.hb h.hc h.hd h.paf_sum
  rw [Obstruction.sum_skew a h.a_zero h.a_skew] at h4
  linarith

/-- **One lag is free.** If the squares of the row sums add up to `4n` and the autocorrelations cancel at
every non-zero shift except `t` and `-t`, then they cancel at every non-zero shift. -/
theorem last_lag (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hsum : (∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 + (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 4 * n)
    (t : ZMod n)
    (h : ∀ s : ZMod n, s ≠ 0 → s ≠ t → s ≠ -t → paf a s + paf b s + paf c s + paf d s = 0) :
    ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0 := by
  classical
  set P : ZMod n → ℤ := fun s => paf a s + paf b s + paf c s + paf d s with hP
  have hneg : ∀ s, P (-s) = P s := fun s => by simp only [hP, GS.paf_neg]
  have h0 : P 0 = 4 * n := by
    simp only [hP, GS.paf_zero a ha, GS.paf_zero b hb, GS.paf_zero c hc, GS.paf_zero d hd]; ring
  have htot : ∑ s, P s = 4 * n := by
    rw [← hsum]
    simp only [hP, Obstruction.sum_sq_eq_sum_paf, Finset.sum_add_distrib]
  by_cases ht : t = 0
  · subst ht
    intro s hs
    exact h s hs hs (by simpa using hs)
  have hrest : ∑ s ∈ univ.erase (0 : ZMod n), P s = 0 := by
    have := Finset.add_sum_erase univ P (Finset.mem_univ (0 : ZMod n))
    linarith
  have hsub : ∑ s ∈ ({t, -t} : Finset (ZMod n)), P s = 0 := by
    rw [← hrest]
    refine Finset.sum_subset ?_ ?_
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [ht]
    · intro s hs hs'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
      exact h s (Finset.ne_of_mem_erase hs) hs'.1 hs'.2
  have hPt : P t = 0 := by
    by_cases htt : t = -t
    · rw [← htt] at hsub
      simpa using hsub
    · rw [Finset.sum_pair htt, hneg] at hsub
      linarith
  intro s hs
  by_cases h1 : s = t
  · rw [h1]; exact hPt
  by_cases h2 : s = -t
  · rw [h2]; exact (hneg t).trans hPt
  exact h s hs h1 h2

/-- A sequence can be negated so that its row sum is non-negative; its autocorrelations do not change. -/
theorem exists_sign (f : ZMod n → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ g : ZMod n → ℤ, (∀ x, g x = 1 ∨ g x = -1) ∧ (∀ s, paf g s = paf f s) ∧
      ∑ x, g x = ((∑ x, f x).natAbs : ℤ) := by
  rcases Int.natAbs_eq (∑ x, f x) with h | h
  · exact ⟨f, hf, fun _ => rfl, h⟩
  · refine ⟨fun x => -f x, fun x => GS.pm_neg (hf x), fun s => by simp [paf], ?_⟩
    rw [Finset.sum_neg_distrib]; omega

end general

/-! ### The arithmetic of 404 -/

/-- The only way to write 403 as a sum of three squares is `3² + 13² + 15²`, up to order and sign. -/
theorem three_sq_403 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 403) :
    (x.natAbs, y.natAbs, z.natAbs) ∈
      [(3, 13, 15), (3, 15, 13), (13, 3, 15), (13, 15, 3), (15, 3, 13), (15, 13, 3)] := by
  have key : ∀ u < 21, ∀ v < 21, ∀ w < 21, (u * u + v * v + w * w != 403 || List.elem (u, v, w)
      [(3, 13, 15), (3, 15, 13), (13, 3, 15), (13, 15, 3), (15, 3, 13), (15, 13, 3)]) = true := by
    decide +kernel
  have hN : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs = 403 := by
    zify; simp only [← sq, sq_abs]; exact h
  have := key x.natAbs (by nlinarith) y.natAbs (by nlinarith) z.natAbs (by nlinarith)
  rw [hN] at this
  exact List.elem_iff.mp (by simpa using this)

/-- 402 is not a sum of two squares. -/
theorem two_sq_402 {x y : ℤ} (h : x ^ 2 + y ^ 2 = 402) : False := by
  have key : ∀ u < 21, ∀ v < 21, u * u + v * v ≠ 402 := by decide +kernel
  have hN : x.natAbs * x.natAbs + y.natAbs * y.natAbs = 402 := by
    zify; simp only [← sq, sq_abs]; exact h
  exact key _ (by nlinarith) _ (by nlinarith) hN

/-- **Row sums at order 404.** In every skew Goethals-Seidel quadruple over `ZMod 101`, the row sums of the
three free blocks are 3, 13, 15 up to order and sign. -/
theorem skew404_rowSums {a b c d : ZMod 101 → ℤ} (h : SkewGSQuad 101 a b c d) :
    ((∑ x, b x).natAbs, (∑ x, c x).natAbs, (∑ x, d x).natAbs) ∈
      [(3, 13, 15), (3, 15, 13), (13, 3, 15), (13, 15, 3), (15, 3, 13), (15, 13, 3)] :=
  three_sq_403 (by have := h.sum_sq; push_cast at this; linarith)

/-- A `±1` sequence with `f (-x) = -f x` for all `x ≠ 0` has row sum `±1` (`f 0` may be `1` or `-1`). -/
theorem sq_sum_of_skew {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hskew : ∀ x, x ≠ 0 → f (-x) = -f x) : (∑ x, f x) ^ 2 = 1 := by
  rcases hf 0 with h0 | h0
  · rw [Obstruction.sum_skew f h0 hskew]; norm_num
  · have := Obstruction.sum_skew (fun x => -f x) (by simp [h0])
      (fun x hx => by simp only [hskew x hx])
    rw [Finset.sum_neg_distrib] at this
    rw [show ∑ x, f x = -1 by linarith]; norm_num

/-- **No second skew block at order 404.** None of the free blocks `b`, `c`, `d` satisfies
`f (-x) = -f x` for all `x ≠ 0` (the value at `0` may be `1` or `-1`). -/
theorem no_two_skew_404 {a b c d : ZMod 101 → ℤ} (h : SkewGSQuad 101 a b c d) :
    ¬ (∀ x, x ≠ 0 → b (-x) = -b x) ∧ ¬ (∀ x, x ≠ 0 → c (-x) = -c x) ∧
      ¬ (∀ x, x ≠ 0 → d (-x) = -d x) := by
  have hs := h.sum_sq
  push_cast at hs
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have := sq_sum_of_skew b h.hb hk
    exact two_sq_402 (x := ∑ x, c x) (y := ∑ x, d x) (by linarith)
  · have := sq_sum_of_skew c h.hc hk
    exact two_sq_402 (x := ∑ x, b x) (y := ∑ x, d x) (by linarith)
  · have := sq_sum_of_skew d h.hd hk
    exact two_sq_402 (x := ∑ x, b x) (y := ∑ x, c x) (by linarith)

/-- The finite problem of the search: `a` of skew type, row sums 3, 13, 15 in this order, and the
autocorrelations cancel at the 49 lags `1, ..., 49`. Lag 50 is not asked. -/
structure SearchHit (a b c d : ZMod 101 → ℤ) : Prop where
  ha : ∀ x, a x = 1 ∨ a x = -1
  hb : ∀ x, b x = 1 ∨ b x = -1
  hc : ∀ x, c x = 1 ∨ c x = -1
  hd : ∀ x, d x = 1 ∨ d x = -1
  a_zero : a 0 = 1
  a_skew : ∀ x, x ≠ 0 → a (-x) = -a x
  sum_b : ∑ x, b x = 3
  sum_c : ∑ x, c x = 13
  sum_d : ∑ x, d x = 15
  lags : ∀ k : ℕ, 1 ≤ k → k ≤ 49 →
    paf a (k : ZMod 101) + paf b (k : ZMod 101) + paf c (k : ZMod 101) + paf d (k : ZMod 101) = 0

/-- A search hit is a full solution: lag 50 follows from the row sums. -/
theorem SearchHit.toQuad {a b c d : ZMod 101 → ℤ} (h : SearchHit a b c d) :
    SkewGSQuad 101 a b c d := by
  refine ⟨h.ha, h.hb, h.hc, h.hd, h.a_zero, h.a_skew,
    last_lag h.ha h.hb h.hc h.hd ?_ ((50 : ℕ) : ZMod 101) ?_⟩
  · rw [Obstruction.sum_skew a h.a_zero h.a_skew, h.sum_b, h.sum_c, h.sum_d]; norm_num
  · intro s hs h1 h2
    obtain ⟨k, hk1, hk2, hk⟩ := T3.exists_half_lag s hs
    have hk49 : k ≤ 49 := by
      by_contra hlt
      obtain rfl : k = 50 := by omega
      exact hk.elim h1 h2
    rcases hk with rfl | rfl
    · exact h.lags k hk1 hk49
    · simp only [GS.paf_neg]; exact h.lags k hk1 hk49

/-- Fixing the order and the signs of the row sums loses nothing. -/
theorem SkewGSQuad.exists_searchHit {a b c d : ZMod 101 → ℤ} (h : SkewGSQuad 101 a b c d) :
    ∃ b' c' d', SearchHit a b' c' d' := by
  obtain ⟨b', hb, pb, sb⟩ := exists_sign b h.hb
  obtain ⟨c', hc, pc, sc⟩ := exists_sign c h.hc
  obtain ⟨d', hd, pd, sd⟩ := exists_sign d h.hd
  have hlag : ∀ k : ℕ, 1 ≤ k → k ≤ 49 → paf a (k : ZMod 101) + paf b' (k : ZMod 101)
      + paf c' (k : ZMod 101) + paf d' (k : ZMod 101) = 0 := by
    intro k h1 h2
    rw [pb, pc, pd]
    refine h.paf_sum _ fun h0 => ?_
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k 101).mp h0)
    omega
  have hr := skew404_rowSums h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rw [e1] at sb <;> rw [e2] at sc <;> rw [e3] at sd
  · exact ⟨b', c', d', h.ha, hb, hc, hd, h.a_zero, h.a_skew, sb, sc, sd, hlag⟩
  · exact ⟨b', d', c', h.ha, hb, hd, hc, h.a_zero, h.a_skew, sb, sd, sc,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩
  · exact ⟨c', b', d', h.ha, hc, hb, hd, h.a_zero, h.a_skew, sc, sb, sd,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩
  · exact ⟨d', b', c', h.ha, hd, hb, hc, h.a_zero, h.a_skew, sd, sb, sc,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩
  · exact ⟨c', d', b', h.ha, hc, hd, hb, h.a_zero, h.a_skew, sc, sd, sb,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩
  · exact ⟨d', c', b', h.ha, hd, hc, hb, h.a_zero, h.a_skew, sd, sc, sb,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩

/-- **The search problem is exact.** For every fixed first block `a`: it extends to a skew Goethals-Seidel
quadruple over `ZMod 101` if and only if it extends to one with row sums 3, 13, 15 in this order, and for
the latter only the 49 lags `1, ..., 49` have to be tested. -/
theorem skew404_search_iff (a : ZMod 101 → ℤ) :
    (∃ b c d, SkewGSQuad 101 a b c d) ↔ ∃ b c d, SearchHit a b c d :=
  ⟨fun ⟨_, _, _, h⟩ => h.exists_searchHit, fun ⟨b, c, d, h⟩ => ⟨b, c, d, h.toQuad⟩⟩

/-- A search hit gives a skew Hadamard matrix of order 404. (No hit is known.) -/
theorem hasSkewOrder_404_of_search {a b c d : ZMod 101 → ℤ} (h : SearchHit a b c d) :
    HasSkewOrder 404 := by
  simpa using h.toQuad.hasSkewOrder

/-! ### Checks: the hypotheses are not vacuous, and the arithmetic can fail -/

/-- Non-vacuity of `SkewGSQuad` at `n = 5` (order 20, data of `HC.Cert`). At `n = 101` it is OPEN. -/
theorem skewGSQuad_five : SkewGSQuad 5 (Cert.ofMask 5 Cert.mA20) (Cert.ofMask 5 Cert.mB20)
    (Cert.ofMask 5 Cert.mC20) (Cert.ofMask 5 Cert.mD20) :=
  ⟨Cert.ofMask_pm 5 _, Cert.ofMask_pm 5 _, Cert.ofMask_pm 5 _, Cert.ofMask_pm 5 _,
    Cert.skew_20.1, Cert.skew_20.2, Cert.paf_20⟩

/-- The triple does occur: `3² + 13² + 15² = 403`. -/
example : (3 : ℤ) ^ 2 + 13 ^ 2 + 15 ^ 2 = 403 := by norm_num

/-- Negative control: at another length the triple is not unique (`n = 61`, `4n - 1 = 243`). -/
example : (3 : ℤ) ^ 2 + 3 ^ 2 + 15 ^ 2 = 243 ∧ (9 : ℤ) ^ 2 + 9 ^ 2 + 9 ^ 2 = 243 := by norm_num

/-- Negative control for `two_sq_402`: a neighbour, 401, is a sum of two squares. -/
example : (1 : ℤ) ^ 2 + 20 ^ 2 = 401 := by norm_num

/-- Negative control for `last_lag`: without the row sum condition the free lag can fail. At `n = 5` the
four autocorrelations cancel at every shift except `2` and `-2`, but not at `2`. -/
example : ∃ a b c d : ZMod 5 → ℤ, (∀ s : ZMod 5, s ≠ 0 → s ≠ 2 → s ≠ -2 →
    paf a s + paf b s + paf c s + paf d s = 0) ∧ paf a 2 + paf b 2 + paf c 2 + paf d 2 ≠ 0 :=
  ⟨Cert.ofMask 5 0, Cert.ofMask 5 1, Cert.ofMask 5 5, Cert.ofMask 5 5, by decide +kernel, by decide +kernel⟩

end Skew404
end HC
