/-
The bridge from two explicit lists of signs with complementary aperiodic autocorrelations to a Golay pair in
every group ring `ℤ[ZMod n]`, `n ≥ l`. Wrap-around in `ZMod n` needs no case split.

`GolayData` is an `abbrev`, so that `decide` finds its `Decidable` instance. `HC.golayLen_of_data` is declared
outside `namespace Asym5`.






Depends on: HC.Asym.Golay (`A`, `mono`, `inv`, `Sig`, `arc`, `IsGolay`, `GolayLen`), HC.Asym5.ListPoly.
-/
import HC.Asym.Golay
import HC.Asym5.ListPoly

namespace HC
namespace Asym5

open Asym

/-- Explicit data for a real Golay pair of length `l`, for `l ≥ 1`: two lists of `±1` of length `l` whose
aperiodic autocorrelation lists (`acorr`) add up to `2l` at lag 0 and to `0` at the lags `1 .. l-1`.
An `abbrev`, so that `decide` finds the `Decidable` instance; every conjunct is decidable.
For `l = 0` it is false: the right-hand list has one entry, the left-hand list has none. -/
abbrev GolayData (l : ℕ) (E F : List ℤ) : Prop :=
  E.length = l ∧ F.length = l ∧ (∀ a ∈ E, a = 1 ∨ a = -1) ∧ (∀ a ∈ F, a = 1 ∨ a = -1) ∧
    addL (acorr E) (acorr F) = (2 * (l : ℤ)) :: List.replicate (l - 1) 0

noncomputable
section

variable {n : ℕ}

/-- The list `e` as an element of `ℤ[ZMod n]`: `∑ e_i T^i`. (If `e` is longer than `n`, the exponents
wrap around.) -/
def seqA (n : ℕ) (e : List ℤ) : A n := evalL (mono (1 : ZMod n)) e


/-- The empty list is the element `0`. -/
theorem seqA_nil : seqA n [] = 0 := by
  rfl


/-- `seqA` of `a :: as` is `a + T · seqA as`.
 -/
theorem seqA_cons (a : ℤ) (as : List ℤ) :
    seqA n (a :: as) = ((a : ℤ) : A n) + mono (1 : ZMod n) * seqA n as := by
  rfl

/-! ### Supports -/

/-- An integer `±1`, seen in `ℤ[ZMod n]`, is signed on `{0}`.

-/
theorem sig_intCast {a : ℤ} (ha : a = 1 ∨ a = -1) : Sig ({0} : Finset (ZMod n)) ((a : ℤ) : A n) := by
  intro g
  rw [coeff_intCast_apply]
  by_cases h : g = 0
  · simp [h, ha]
  · simp [h]

/-- `arc (k + 1) = {0} ∪ (1 + arc k)`, for every `n` and `k`.
 -/
theorem arc_one_add (k : ℕ) :
    (arc (k + 1) : Finset (ZMod n)) = {0} ∪ (arc k).image ((1 : ZMod n) + ·) := by
  have h1 : (arc 1 : Finset (ZMod n)) = {0} := by simp [arc]
  rw [Nat.add_comm k 1, arc_add, h1, Nat.cast_one]

/-- If `k + 1 ≤ n`, the point `0` is not in the shifted arc `1 + [0, k)`.
 -/
theorem disjoint_zero_shift {k : ℕ} (h : k + 1 ≤ n) :
    Disjoint ({0} : Finset (ZMod n)) ((arc k).image ((1 : ZMod n) + ·)) := by
  have h1 : (arc 1 : Finset (ZMod n)) = {0} := by simp [arc]
  have hd := disjoint_arc_shift (n := n) (l := 1) (l' := k) (by omega)
  rwa [h1, Nat.cast_one] at hd

/-- A list of `±1` of length at most `n` is signed on the arc `[0, length)` of `ZMod n`.


-/
theorem sig_seqA (e : List ℤ) (he : ∀ a ∈ e, a = 1 ∨ a = -1) (hn : e.length ≤ n) :
    Sig (arc e.length) (seqA n e) := by
  induction e with
  | nil =>
    intro g
    exact ⟨fun hg => by simp [arc] at hg, fun _ => rfl⟩
  | cons a as ih =>
    rw [List.length_cons] at hn
    rw [List.length_cons, arc_one_add, seqA_cons]
    exact (sig_intCast (he a List.mem_cons_self)).add
      ((ih (fun b hb => he b (List.mem_cons_of_mem a hb)) (by omega)).mono_mul 1)
      (disjoint_zero_shift hn)

/-! ### The correlation identity and Lemma 2 -/

/-- The involution sends `∑ e_i T^i` to `∑ e_i T^(-i)`.
 -/
theorem inv_seqA (e : List ℤ) : inv (seqA n e) = evalL (mono (-1 : ZMod n)) e := by
  rw [seqA, map_evalL, inv_mono]

/-- If the autocorrelation lists of `E` and `F` add up to `(c, 0, ..., 0)`, then `E E* + F F* = c` in
`ℤ[ZMod n]`, for every `n`.

-/
theorem seqA_corr {E F : List ℤ} {c : ℤ} {k : ℕ}
    (hc : addL (acorr E) (acorr F) = c :: List.replicate k 0) :
    seqA n E * inv (seqA n E) + seqA n F * inv (seqA n F) = ((c : ℤ) : A n) := by
  have huv : mono (1 : ZMod n) * mono (-1 : ZMod n) = 1 := by
    rw [← inv_mono]
    exact mono_mul_inv_mono 1
  rw [inv_seqA, inv_seqA]
  exact corr_of_delta huv hc

/-- Lemma 2: data of length `l` give a Golay pair of length `l` in `ℤ[ZMod n]` for every
`n ≥ l`.


-/
theorem isGolay_seqA {l : ℕ} {E F : List ℤ} (h : GolayData l E F) (hn : l ≤ n) :
    IsGolay l (seqA n E) (seqA n F) := by
  obtain ⟨hE, hF, hsE, hsF, hc⟩ := h
  have h1 := sig_seqA (n := n) E hsE (by omega)
  have h2 := sig_seqA (n := n) F hsF (by omega)
  rw [hE] at h1
  rw [hF] at h2
  refine ⟨h1, h2, ?_⟩
  rw [seqA_corr hc]
  push_cast
  rfl

end

end Asym5

/-- Theorem C (bridge), for `l ≥ 1`: explicit data for a pair of length `l` make `l` a Golay length.
At `l = 0` the hypothesis is false, so nothing is said there (`GolayLen 0` is true, and not needed).
 -/
theorem golayLen_of_data {l : ℕ} {E F : List ℤ} (h : Asym5.GolayData l E F) : GolayLen l := by
  exact fun n _ hn => ⟨Asym5.seqA n E, Asym5.seqA n F, Asym5.isGolay_seqA h hn⟩

/-! ### Non-vacuity: the hypothesis of B6 can be met (lengths 1 and 2; length 10 is in HC.Asym5.Lengths) -/

example : GolayLen 1 := golayLen_of_data (E := [1]) (F := [1]) (by decide +kernel)

example : GolayLen 2 := golayLen_of_data (E := [1, 1]) (F := [1, -1]) (by decide +kernel)

end HC
