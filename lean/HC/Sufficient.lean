/-
Classical sufficient conditions for the Hadamard conjecture, ported to Lean. Known mathematics, nothing here is ours.

These are sufficient conditions only. None of the hypotheses "for all lengths" (P1 to P4) is known to hold for all
lengths, so nothing in this file is progress on the conjecture itself.

Sources. "Read" means that the source was opened and the pages given were read.
* [EKLO] Egan, Kotsireas, London, Ó Catháin, "Recent progress in the construction of Hadamard matrices",
  arXiv:2610.27175v3, 2026. Read, pp. 1-13. A survey, so a later source for the results below.
* [D] D. Z. Djokovic, "On the base sequence conjecture", arXiv:1003.1454v1. Read, pp. 1-7.
* [KT] Kharaghani, Tayfeh-Rezaie, "A Hadamard matrix of order 428", J. Combin. Designs 13, 2005. Read, pp. 1-6 of the
  authors' copy.
* [DK] Djokovic, Kotsireas, "Some new periodic Golay pairs", arXiv:1310.5773v2. Read, pp. 1-2.
* Not read, so credited second hand: Goethals-Seidel 1970 (the array), Cooper-Wallis 1972 (T-matrices), Turyn 1974 (base sequences to T-sequences),
  Fletcher-Gysin-Seberry 2001 (Legendre pairs), Djokovic 1998 (the base sequence conjecture).

Statements.
* P1 `conjecture_of_gs_quads`. Four sign sequences with periodic autocorrelations summing to zero, at every odd length,
  give the conjecture. Source of the construction: [EKLO] Theorem 3, p. 3 (Goethals-Seidel). It is `HC.goethalsSeidel`
  together with `HC.conjecture_iff_odd`; no source that we saw states it as a named conjecture.
* P2 `hasOrder_of_tQuad`, `conjecture_of_tQuads`. Source: [KT] p. 2 (the four sign combinations in the Goethals-Seidel
  array), [EKLO] p. 7, [D] p. 2 (T-sequence conjecture, all n >= 1). `IsTQuad` is the periodic form: it asks less than
  the aperiodic T-sequences of the sources. That those give this form is standard, and is not proved in this file.
* P3 `hasOrder_of_base`, `conjecture_of_baseSequenceConjecture`. Source: [D] p. 1, eq. (1.1), definition and conjecture
  (BS(n+1,n) is non-empty for all n >= 0); [KT] p. 2, construction through T-sequences; [D] abstract says that the
  base sequence conjecture is stronger than the Hadamard conjecture. The proof here takes a shortcut: the four
  concatenations (A|C), (-B|D), (-A|C), (-B|-D). This algebra was worked out here from the [KT] formulas. It is
  proved below and is not cited as published. Folding lemma `paf_wrap`: [DK] p. 1, eq. (1).
* P4 `hasOrder_of_legendrePair`, `conjecture_of_legendrePairs`. Source: [EKLO] Theorem 4, p. 3 (Fletcher-Gysin-Seberry),
  and p. 4 for the conjecture that a pair exists at every odd length. The exact signs of the bordered array below
  were worked out here; they were not copied from a source.
* P5 `hasOrder_of_periodicGolay`. Source: [DK] section 1.1, eq. (2), p. 2. It does NOT reach the conjecture: by [DK] p. 2
  the length must be a sum of two squares. Note: the two-block array used here, [[A, B], [B^t, -A^t]], negates the
  second block row of the form cited from Djokovic and Kotsireas, [[A, B], [-B^t, A^t]]. The order is the same.

Smallest cases. No hypothesis fails for a silly reason at the smallest length.
* P1, q = 1: there is no non-zero shift, so the sequences constant 1 work (`gs_quad_one`). `Odd q` excludes q = 0, and
  `[NeZero q]` is only there so that the sum over `ZMod q` is finite.
* P2, t = 1: one sequence is 1 and the three others are 0 (`isTQuad_one`); t = 3 is `isTQuad_three`.
* P3, n = 0: A, B have length 1, C, D are empty, and every shift s >= 1 gives an empty sum (`isBase_zero`, order 4).
  n = 1 and n = 2 are `isBase_one` and `isBase_two`. Shift s = 0 is excluded, as in the source.
* P4, l = 1: no non-zero shift, so (1), (1) is a pair (`isLegendrePair_one`, order 4). Pairs for l = 3, 5 are given below.
-/
import HC.Reductions
import HC.GoethalsSeidel
import HC.SkewGoethalsSeidel

open Matrix Finset

namespace HC
namespace Sufficient

/-- Reading a finite list of signs on `ZMod (k + 1)`, which is `Fin (k + 1)` by definition. Used in the examples only. -/
theorem signs (k : ℕ) (f : Fin (k + 1) → ℤ) (h : ∀ i, f i = 1 ∨ f i = -1) :
    ∀ x : ZMod (k + 1), f x = 1 ∨ f x = -1 := h

/-! ### P1. Periodic quadruples -/

/-- **P1.** If at every odd length `q` there are four sign sequences on `ZMod q` whose periodic autocorrelations sum to
zero at every non-zero shift, the Hadamard conjecture holds. -/
theorem conjecture_of_gs_quads
    (h : ∀ (q : ℕ) [NeZero q], Odd q → ∃ a b c d : ZMod q → ℤ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
      ∀ s : ZMod q, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    Conjecture := by
  rw [conjecture_iff_odd]
  intro q hq
  have : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs⟩ := h q hq
  exact goethalsSeidel q a b c d ha hb hc hd hs

/-- The hypothesis of P1 at `q = 1`: constant sequences. -/
theorem gs_quad_one : ∃ a b c d : ZMod 1 → ℤ,
    (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
    ∀ s : ZMod 1, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0 :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, by decide, by decide, by decide, by decide, by decide⟩

/-- The hypothesis of P1 at `q = 3`: one constant sequence and three times `(-1, 1, 1)`. -/
theorem gs_quad_three : ∃ a b c d : ZMod 3 → ℤ,
    (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
    ∀ s : ZMod 3, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0 :=
  ⟨![1, 1, 1], ![-1, 1, 1], ![-1, 1, 1], ![-1, 1, 1],
    signs 2 _ (by decide), signs 2 _ (by decide), signs 2 _ (by decide), signs 2 _ (by decide), by decide⟩

/-! ### P2. T-sequences, periodic form -/

/-- Four `(0, 1, -1)` sequences on `ZMod t`, exactly one of them non-zero at each place, with periodic autocorrelations
summing to zero at every non-zero shift. This is the periodic form of T-sequences of length `t`. -/
def IsTQuad (t : ℕ) [NeZero t] (T : Fin 4 → ZMod t → ℤ) : Prop :=
  (∀ i x, T i x = 0 ∨ T i x = 1 ∨ T i x = -1) ∧ (∀ x, ∃! i, T i x ≠ 0) ∧
    ∀ s : ZMod t, s ≠ 0 → ∑ i, paf (T i) s = 0

/-- **P2.** A T quadruple of length `t` gives a Hadamard matrix of order `4t`. -/
theorem hasOrder_of_tQuad {t : ℕ} [NeZero t] {T : Fin 4 → ZMod t → ℤ} (h : IsTQuad t T) :
    HasOrder (4 * t) := by
  obtain ⟨h1, h2, h3⟩ := h
  -- at each place the four values are one sign and three zeros
  have key : ∀ x, (T 0 x = 1 ∨ T 0 x = -1) ∧ T 1 x = 0 ∧ T 2 x = 0 ∧ T 3 x = 0 ∨
      T 0 x = 0 ∧ (T 1 x = 1 ∨ T 1 x = -1) ∧ T 2 x = 0 ∧ T 3 x = 0 ∨
      T 0 x = 0 ∧ T 1 x = 0 ∧ (T 2 x = 1 ∨ T 2 x = -1) ∧ T 3 x = 0 ∨
      T 0 x = 0 ∧ T 1 x = 0 ∧ T 2 x = 0 ∧ (T 3 x = 1 ∨ T 3 x = -1) := by
    intro x
    obtain ⟨i, hi, hu⟩ := h2 x
    have hz : ∀ j, j ≠ i → T j x = 0 := fun j hj => by
      by_contra hne
      exact hj (hu j hne)
    have hv : T i x = 1 ∨ T i x = -1 := (h1 i x).resolve_left hi
    fin_cases i
    · exact Or.inl ⟨hv, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hz 0 (by decide), hv, hz 2 (by decide), hz 3 (by decide)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hz 0 (by decide), hz 1 (by decide), hv, hz 3 (by decide)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hv⟩))
  refine goethalsSeidel t
    (fun x => T 0 x + T 1 x + T 2 x + T 3 x) (fun x => -T 0 x + T 1 x + T 2 x - T 3 x)
    (fun x => -T 0 x - T 1 x + T 2 x + T 3 x) (fun x => -T 0 x + T 1 x - T 2 x + T 3 x)
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun s hs => ?_)
  · have := key x
    omega
  · have := key x
    omega
  · have := key x
    omega
  · have := key x
    omega
  · have h4 := h3 s hs
    rw [Fin.sum_univ_four] at h4
    have h5 : ∀ u : ℤ, u = 4 * (paf (T 0) s + paf (T 1) s + paf (T 2) s + paf (T 3) s) → u = 0 := by
      intro u hu
      rw [hu, h4, mul_zero]
    apply h5
    simp only [paf, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- **P2.** T quadruples at every odd length give the Hadamard conjecture. -/
theorem conjecture_of_tQuads
    (h : ∀ (t : ℕ) [NeZero t], Odd t → ∃ T : Fin 4 → ZMod t → ℤ, IsTQuad t T) : Conjecture := by
  rw [conjecture_iff_odd]
  intro q hq
  have : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨T, hT⟩ := h q hq
  exact hasOrder_of_tQuad hT

/-- A T quadruple of length 1. -/
theorem isTQuad_one : IsTQuad 1 ![![1], ![0], ![0], ![0]] := by
  refine ⟨by decide, ?_, by decide⟩
  unfold ExistsUnique
  decide

/-- A T quadruple of length 3. -/
theorem isTQuad_three : IsTQuad 3 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] := by
  refine ⟨by decide, ?_, by decide⟩
  unfold ExistsUnique
  decide

/-! ### P3. Base sequences -/

/-- Aperiodic autocorrelation of a finite sequence at shift `s`. It is `0` for `s ≥ L`. -/
def naf {L : ℕ} (f : Fin L → ℤ) (s : ℕ) : ℤ :=
  ∑ i : Fin L, if h : i.1 + s < L then f i * f ⟨i.1 + s, h⟩ else 0

/-- The aperiodic autocorrelation vanishes beyond the length. -/
theorem naf_of_le {L : ℕ} (f : Fin L → ℤ) {s : ℕ} (hs : L ≤ s) : naf f s = 0 :=
  Finset.sum_eq_zero fun i _ => dite_eq_right (by omega)

/-- Base sequences of lengths `n + 1, n + 1, n, n`: signs, with aperiodic autocorrelations summing to zero at every
shift `s ≥ 1`. -/
def IsBase (n : ℕ) (A B : Fin (n + 1) → ℤ) (C D : Fin n → ℤ) : Prop :=
  (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
  (∀ i, C i = 1 ∨ C i = -1) ∧ (∀ i, D i = 1 ∨ D i = -1) ∧
  ∀ s : ℕ, 1 ≤ s → naf A s + naf B s + naf C s + naf D s = 0

/-- The base sequence conjecture: base sequences of lengths `n + 1, n + 1, n, n` exist for every `n ≥ 0`. This is an open conjecture. -/
def BaseSequenceConjecture : Prop :=
  ∀ n : ℕ, ∃ (A B : Fin (n + 1) → ℤ) (C D : Fin n → ℤ), IsBase n A B C D

/-- A finite sequence of length `L` read on `ZMod L`. -/
def wrap {L : ℕ} [NeZero L] (f : Fin L → ℤ) (x : ZMod L) : ℤ := f ⟨x.val, ZMod.val_lt x⟩

/-- A finite sequence continued by zero to all naturals. -/
def ext0 {L : ℕ} (f : Fin L → ℤ) (i : ℕ) : ℤ := if h : i < L then f ⟨i, h⟩ else 0

theorem naf_eq_range {L : ℕ} (f : Fin L → ℤ) (s : ℕ) :
    naf f s = ∑ i ∈ range L, ext0 f i * ext0 f (i + s) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ext0 f i * ext0 f (i + s)) L]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 + s < L
  · simp [ext0, h]
  · simp [ext0, h]

theorem sum_zmod_val {L : ℕ} [NeZero L] (G : ℕ → ℤ) : ∑ x : ZMod L, G x.val = ∑ i ∈ range L, G i := by
  rw [← Fin.sum_univ_eq_sum_range G L]
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

/-- **Folding.** The periodic autocorrelation at a non-zero shift is the sum of two aperiodic ones. -/
theorem paf_wrap {L : ℕ} [NeZero L] (f : Fin L → ℤ) {s : ZMod L} (hs : s ≠ 0) :
    paf (wrap f) s = naf f s.val + naf f (L - s.val) := by
  have hsL : s.val < L := ZMod.val_lt s
  have hs0 : 0 < s.val := Nat.pos_of_ne_zero fun h => hs ((ZMod.val_eq_zero s).mp h)
  have hw : ∀ x : ZMod L, wrap f x = ext0 f x.val := fun x => by
    simp [wrap, ext0, ZMod.val_lt x]
  have h1 : paf (wrap f) s =
      ∑ i ∈ range L, (ext0 f i * ext0 f (i + s.val) +
        ext0 f i * (if L ≤ i + s.val then ext0 f (i + s.val - L) else 0)) := by
    rw [← sum_zmod_val]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := ZMod.val_lt x
    rw [hw, hw]
    by_cases h : x.val + s.val < L
    · rw [ZMod.val_add_of_lt h, ite_eq_right (by omega)]
      ring
    · have hv : (x + s).val = x.val + s.val - L := by
        have := ZMod.val_add_val_of_le (a := x) (b := s) (by omega)
        omega
      have hz : ext0 f (x.val + s.val) = 0 := dite_eq_right h
      rw [hv, ite_eq_left (by omega), hz]
      ring
  rw [h1, Finset.sum_add_distrib, naf_eq_range, naf_eq_range]
  congr 1
  -- both sides live on the places where nothing vanishes; shift by `L - s`
  have e1 : ∑ i ∈ range L, ext0 f i * (if L ≤ i + s.val then ext0 f (i + s.val - L) else 0) =
      ∑ i ∈ (range L).filter (fun i => L ≤ i + s.val), ext0 f i * ext0 f (i + s.val - L) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have e2 : ∑ i ∈ range L, ext0 f i * ext0 f (i + (L - s.val)) =
      ∑ i ∈ (range L).filter (fun i => i + (L - s.val) < L), ext0 f i * ext0 f (i + (L - s.val)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [show ext0 f (i + (L - s.val)) = 0 from dite_eq_right h, mul_zero]
  rw [e1, e2]
  refine Finset.sum_nbij' (fun i => i + s.val - L) (fun i => i + (L - s.val)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rw [show i + s.val - L + (L - s.val) = i by omega, mul_comm]

/-- Four finite sign sequences of the same length `L` with aperiodic autocorrelations summing to zero at every shift
`s ≥ 1` give a Hadamard matrix of order `4L`. -/
theorem hasOrder_of_naf {L : ℕ} [NeZero L] (a b c d : Fin L → ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (h : ∀ s : ℕ, 1 ≤ s → naf a s + naf b s + naf c s + naf d s = 0) : HasOrder (4 * L) := by
  refine goethalsSeidel L (wrap a) (wrap b) (wrap c) (wrap d)
    (fun _ => ha _) (fun _ => hb _) (fun _ => hc _) (fun _ => hd _) (fun s hs => ?_)
  have hsL : s.val < L := ZMod.val_lt s
  have hs0 : 0 < s.val := Nat.pos_of_ne_zero fun h => hs ((ZMod.val_eq_zero s).mp h)
  rw [paf_wrap a hs, paf_wrap b hs, paf_wrap c hs, paf_wrap d hs]
  linear_combination h s.val hs0 + h (L - s.val) (by omega)

/-- **The four concatenations.** For any sequences `A, B` of length `m` and `C, D` of length `k`, the aperiodic
autocorrelations of `(A|C), (-B|D), (-A|C), (-B|-D)` add up to twice those of `A, B, C, D`: the cross terms cancel. -/
theorem naf_concat {m k : ℕ} (A B : Fin m → ℤ) (C D : Fin k → ℤ) (s : ℕ) :
    naf (Fin.append A C) s + naf (Fin.append (-B) D) s + naf (Fin.append (-A) C) s +
      naf (Fin.append (-B) (-D)) s = 2 * (naf A s + naf B s + naf C s + naf D s) := by
  have hl : ∀ (f : Fin m → ℤ) (g : Fin k → ℤ) (j : ℕ) (h : j < m + k) (h' : j < m),
      Fin.append f g ⟨j, h⟩ = f ⟨j, h'⟩ := fun f g j h h' => Fin.append_left f g ⟨j, h'⟩
  have hr : ∀ (f : Fin m → ℤ) (g : Fin k → ℤ) (j : ℕ) (h : j < m + k) (h' : j - m < k), m ≤ j →
      Fin.append f g ⟨j, h⟩ = g ⟨j - m, h'⟩ := fun f g j h h' hm => by
    rw [← Fin.append_right f g ⟨j - m, h'⟩]
    congr 1
    ext
    simp only [Fin.val_natAdd]
    omega
  have e1 : ∑ i : Fin m, ((if h : i.1 + s < m + k then A i * Fin.append A C ⟨i.1 + s, h⟩ else 0) +
        (if h : i.1 + s < m + k then (-B) i * Fin.append (-B) D ⟨i.1 + s, h⟩ else 0) +
        (if h : i.1 + s < m + k then (-A) i * Fin.append (-A) C ⟨i.1 + s, h⟩ else 0) +
        (if h : i.1 + s < m + k then (-B) i * Fin.append (-B) (-D) ⟨i.1 + s, h⟩ else 0)) =
      2 * (naf A s + naf B s) := by
    simp only [naf, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.1 + s < m
    · have h' : i.1 + s < m + k := by omega
      simp only [dite_eq_left h, dite_eq_left h', hl _ _ _ h' h, Pi.neg_apply]
      ring
    · by_cases h' : i.1 + s < m + k
      · have h2 : i.1 + s - m < k := by omega
        simp only [dite_eq_right h, dite_eq_left h', hr _ _ _ h' h2 (by omega), Pi.neg_apply]
        ring
      · simp only [dite_eq_right h, dite_eq_right h']
        ring
  have e2 : ∑ i : Fin k, ((if h : m + i.1 + s < m + k then C i * Fin.append A C ⟨m + i.1 + s, h⟩ else 0) +
        (if h : m + i.1 + s < m + k then D i * Fin.append (-B) D ⟨m + i.1 + s, h⟩ else 0) +
        (if h : m + i.1 + s < m + k then C i * Fin.append (-A) C ⟨m + i.1 + s, h⟩ else 0) +
        (if h : m + i.1 + s < m + k then (-D) i * Fin.append (-B) (-D) ⟨m + i.1 + s, h⟩ else 0)) =
      2 * (naf C s + naf D s) := by
    simp only [naf, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.1 + s < k
    · have h' : m + i.1 + s < m + k := by omega
      have h2 : m + i.1 + s - m < k := by omega
      have h3 : (⟨m + i.1 + s - m, h2⟩ : Fin k) = ⟨i.1 + s, h⟩ := Fin.ext (by dsimp only; omega)
      simp only [dite_eq_left h, dite_eq_left h', hr _ _ _ h' h2 (by omega), h3, Pi.neg_apply]
      ring
    · have h' : ¬ m + i.1 + s < m + k := by omega
      simp only [dite_eq_right h, dite_eq_right h']
      ring
  have split : ∀ (f : Fin m → ℤ) (g : Fin k → ℤ), naf (Fin.append f g) s =
      ∑ i : Fin m, (if h : i.1 + s < m + k then f i * Fin.append f g ⟨i.1 + s, h⟩ else 0) +
      ∑ i : Fin k, (if h : m + i.1 + s < m + k then g i * Fin.append f g ⟨m + i.1 + s, h⟩ else 0) := by
    intro f g
    simp only [naf, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  rw [split, split, split, split]
  simp only [Finset.sum_add_distrib] at e1 e2
  linear_combination e1 + e2

/-- A concatenation of sign sequences is a sign sequence. -/
theorem append_pm {m k : ℕ} {f : Fin m → ℤ} {g : Fin k → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) (i : Fin (m + k)) : Fin.append f g i = 1 ∨ Fin.append f g i = -1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact hf j
  · rw [Fin.append_right]; exact hg j

/-- **P3.** Base sequences of lengths `n + 1, n + 1, n, n` give a Hadamard matrix of order `4 (2n + 1)`. -/
theorem hasOrder_of_base {n : ℕ} {A B : Fin (n + 1) → ℤ} {C D : Fin n → ℤ} (h : IsBase n A B C D) :
    HasOrder (4 * (2 * n + 1)) := by
  obtain ⟨hA, hB, hC, hD, hs⟩ := h
  have hA' : ∀ i, (-A) i = 1 ∨ (-A) i = -1 := fun i => GS.pm_neg (hA i)
  have hB' : ∀ i, (-B) i = 1 ∨ (-B) i = -1 := fun i => GS.pm_neg (hB i)
  have hD' : ∀ i, (-D) i = 1 ∨ (-D) i = -1 := fun i => GS.pm_neg (hD i)
  have : NeZero (n + 1 + n) := ⟨by omega⟩
  have := hasOrder_of_naf (L := n + 1 + n) (Fin.append A C) (Fin.append (-B) D) (Fin.append (-A) C)
    (Fin.append (-B) (-D)) (append_pm hA hC) (append_pm hB' hD) (append_pm hA' hC) (append_pm hB' hD')
    (fun s h1 => by rw [naf_concat, hs s h1, mul_zero])
  rwa [show n + 1 + n = 2 * n + 1 by ring] at this

/-- **P3.** The base sequence conjecture implies the Hadamard conjecture. -/
theorem conjecture_of_baseSequenceConjecture (h : BaseSequenceConjecture) : Conjecture := by
  rw [conjecture_iff_odd]
  rintro q ⟨n, rfl⟩
  obtain ⟨A, B, C, D, hb⟩ := h n
  exact hasOrder_of_base hb

/-- Base sequences at `n = 0`: lengths 1, 1, 0, 0. -/
theorem isBase_zero : IsBase 0 ![1] ![1] ![] ![] := by
  refine ⟨by decide, by decide, by decide, by decide, fun s hs => ?_⟩
  simp only [naf_of_le _ (show 1 ≤ s by omega), naf_of_le _ (show 0 ≤ s by omega), add_zero]

/-- Base sequences at `n = 1`: lengths 2, 2, 1, 1. -/
theorem isBase_one : IsBase 1 ![1, 1] ![1, -1] ![1] ![1] := by
  refine ⟨by decide, by decide, by decide, by decide, fun s hs => ?_⟩
  by_cases h : 2 ≤ s
  · simp only [naf_of_le _ (show 2 ≤ s by omega), naf_of_le _ (show 1 ≤ s by omega), add_zero]
  · obtain rfl : s = 1 := by omega
    decide

/-- Base sequences at `n = 2`: lengths 3, 3, 2, 2. -/
theorem isBase_two : IsBase 2 ![1, 1, 1] ![1, 1, -1] ![1, -1] ![1, -1] := by
  refine ⟨by decide, by decide, by decide, by decide, fun s hs => ?_⟩
  by_cases h : 3 ≤ s
  · simp only [naf_of_le _ (show 3 ≤ s by omega), naf_of_le _ (show 2 ≤ s by omega), add_zero]
  · obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
    · decide
    · decide

/-! ### P4 and P5. Two sequences: Legendre pairs and periodic Golay pairs -/

section two

variable {l : ℕ} [NeZero l]

/-- The two-circulant core `[[A, B], [Bᵀ, -Aᵀ]]`, with `A` the circulant `(x, z) ↦ a (z - x)`. -/
def core (a b : ZMod l → ℤ) : Fin 2 → Fin 2 → ZMod l → ZMod l → ℤ
  | 0, 0, x, z => a (z - x)
  | 0, 1, x, z => b (z - x)
  | 1, 0, x, z => b (x - z)
  | 1, 1, x, z => -a (x - z)

theorem sum_sub_right (f : ZMod l → ℤ) (x : ZMod l) : ∑ z, f (z - x) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl

theorem sum_sub_left (f : ZMod l → ℤ) (x : ZMod l) : ∑ z, f (x - z) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl

theorem sum_cross (f g : ZMod l → ℤ) (x y : ZMod l) : ∑ z, f (z - x) * g (y - z) = GS.T f g (y - x) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> ring).symm

theorem sum_back (f : ZMod l → ℤ) (x y : ZMod l) : ∑ z, f (x - z) * f (y - z) = paf f (x - y) := by
  rw [← GS.paf_yx, ← GS.S_self]
  exact (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> ring).symm

/-- Gram matrix of the core: `paf a + paf b` inside a block, `0` across blocks (circulants commute). -/
theorem core_gram (a b : ZMod l → ℤ) (I J : Fin 2) (x y : ZMod l) :
    ∑ z, core a b I 0 x z * core a b J 0 y z + ∑ z, core a b I 1 x z * core a b J 1 y z =
      if I = J then paf a (x - y) + paf b (x - y) else 0 := by
  have hc : ∀ (f g : ZMod l → ℤ), ∑ z, f (x - z) * g (z - y) = GS.T f g (x - y) := fun f g => by
    rw [GS.T_swap, ← sum_cross]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, core, ite_true, GS.f1, GS.S_self]
  · simp only [Fin.zero_eta, Fin.mk_one, core, mul_neg, Finset.sum_neg_distrib, sum_cross]
    rw [GS.T_swap b a, ite_eq_right (by decide)]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, core, neg_mul, Finset.sum_neg_distrib, hc]
    rw [GS.T_swap b a, ite_eq_right (by decide)]
    ring
  · simp only [Fin.mk_one, core, neg_mul_neg, sum_back, ite_true]
    ring

omit [NeZero l] in
theorem core_pm {a b : ZMod l → ℤ} (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (I J : Fin 2) (x z : ZMod l) : core a b I J x z = 1 ∨ core a b I J x z = -1 := by
  fin_cases I <;> fin_cases J
  · exact ha _
  · exact hb _
  · exact hb _
  · exact GS.pm_neg (ha _)

/-- The sum of all periodic autocorrelations is the square of the row sum. -/
theorem sum_paf (a : ZMod l → ℤ) : ∑ s, paf a s = (∑ x, a x) ^ 2 := by
  unfold paf
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

/-- A Legendre pair of length `l`: two sign sequences on `ZMod l` whose periodic autocorrelations sum to `-2` at every
non-zero shift. -/
def IsLegendrePair (l : ℕ) [NeZero l] (a b : ZMod l → ℤ) : Prop :=
  (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧ ∀ s : ZMod l, s ≠ 0 → paf a s + paf b s = -2

/-- The squares of the two row sums of a Legendre pair add up to `2`. -/
theorem IsLegendrePair.sum_sq {a b : ZMod l → ℤ} (h : IsLegendrePair l a b) :
    (∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 = 2 := by
  obtain ⟨ha, hb, hs⟩ := h
  have hv : ∀ s : ZMod l, paf a s + paf b s = -2 + if s = 0 then 2 * (l : ℤ) + 2 else 0 := by
    intro s
    by_cases h0 : s = 0
    · subst h0
      rw [GS.paf_zero a ha, GS.paf_zero b hb, ite_eq_left rfl]
      ring
    · rw [hs s h0, ite_eq_right h0, add_zero]
  rw [← sum_paf, ← sum_paf, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ => hv s,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Finset.mem_univ, ite_true, nsmul_eq_mul]
  ring

/-- If two squares of integers add up to `2`, both are `1`. -/
theorem sq_eq_one_of_add {u v : ℤ} (h : u ^ 2 + v ^ 2 = 2) : u ^ 2 = 1 ∧ v ^ 2 = 1 := by
  have h1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have h2 : -1 ≤ u := by nlinarith [sq_nonneg v]
  have h3 : v ≤ 1 := by nlinarith [sq_nonneg u]
  have h4 : -1 ≤ v := by nlinarith [sq_nonneg u]
  interval_cases u <;> interval_cases v <;> simp_all

/-- An integer whose square is `1` is a sign. -/
theorem sign_of_sq {u : ℤ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h0 : (u - 1) * (u + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The bordered array of a Legendre pair, on `Fin 2 ⊕ (Fin 2 × ZMod l)`:
the corner is `[[-1, -1], [-1, 1]]`, the borders are `[[1, 1], [1, -1]]`, constant along `ZMod l`. -/
def legMatrix (a b : ZMod l → ℤ) : Matrix (Fin 2 ⊕ Fin 2 × ZMod l) (Fin 2 ⊕ Fin 2 × ZMod l) ℤ
  | .inl i, .inl j => !![-1, -1; -1, 1] i j
  | .inl i, .inr q => !![1, 1; 1, -1] i q.1
  | .inr p, .inl j => !![1, 1; 1, -1] p.1 j
  | .inr p, .inr q => core a b p.1 q.1 p.2 q.2

theorem legMatrix_mul_transpose {a b : ZMod l → ℤ} (h : IsLegendrePair l a b)
    (hsa : ∑ x, a x = 1) (hsb : ∑ x, b x = 1) :
    legMatrix a b * (legMatrix a b)ᵀ = ((2 * l + 2 : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  obtain ⟨ha, hb, hs⟩ := h
  have hrow : ∀ (i I : Fin 2) (x : ZMod l), ∑ j, !![-1, -1; -1, (1 : ℤ)] i j * !![1, 1; 1, (-1 : ℤ)] I j +
      (∑ z, !![1, 1; 1, (-1 : ℤ)] i 0 * core a b I 0 x z +
        ∑ z, !![1, 1; 1, (-1 : ℤ)] i 1 * core a b I 1 x z) = 0 := by
    intro i I x
    simp only [← Finset.mul_sum]
    fin_cases i <;> fin_cases I <;>
      simp [core, Fin.sum_univ_two, sum_sub_right, sum_sub_left, hsa, hsb]
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two (f := fun J => ∑ z, legMatrix a b p (.inr (J, z)) * (legMatrix a b)ᵀ (.inr (J, z)) q)]
  simp only [Matrix.transpose_apply]
  rcases p with i | ⟨I, x⟩ <;> rcases q with j | ⟨J, y⟩
  · simp only [legMatrix, Sum.inl.injEq]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, ZMod.card] <;> ring
  · simp only [legMatrix, reduceCtorEq, ite_false, smul_zero]
    exact hrow i J y
  · simp only [legMatrix, reduceCtorEq, ite_false, smul_zero]
    rw [← hrow j I x]
    simp only [mul_comm]
  · simp only [legMatrix, Sum.inr.injEq, Prod.mk.injEq]
    rw [core_gram]
    by_cases hIJ : I = J
    · subst hIJ
      have hb2 : ∑ j, !![1, 1; 1, (-1 : ℤ)] I j * !![1, 1; 1, (-1 : ℤ)] I j = 2 := by
        fin_cases I <;> decide
      rw [hb2, ite_eq_left rfl]
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, GS.paf_zero a ha, GS.paf_zero b hb, ite_eq_left ⟨rfl, rfl⟩]
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [hs _ (sub_ne_zero.mpr hxy), ite_eq_right fun h => hxy h.2]
        simp
    · have hb0 : ∑ j, !![1, 1; 1, (-1 : ℤ)] I j * !![1, 1; 1, (-1 : ℤ)] J j = 0 := by
        revert hIJ
        revert I J
        decide
      rw [hb0, ite_eq_right hIJ, ite_eq_right fun h => hIJ h.1]
      simp

/-- **P4.** A Legendre pair of length `l` gives a Hadamard matrix of order `2l + 2`. The length is odd by
`IsLegendrePair.odd`, so oddness is not a hypothesis. -/
theorem hasOrder_of_legendrePair {a b : ZMod l → ℤ} (h : IsLegendrePair l a b) : HasOrder (2 * l + 2) := by
  obtain ⟨h1, h2⟩ := sq_eq_one_of_add h.sum_sq
  -- multiply each sequence by its row sum, which is a sign: the row sums become 1
  have hsign : ∀ {u v : ℤ}, u ^ 2 = 1 → (v = 1 ∨ v = -1) → (u * v = 1 ∨ u * v = -1) := by
    intro u v hu hv
    rcases sign_of_sq hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  have hpaf : ∀ (u : ℤ) (f : ZMod l → ℤ) (s : ZMod l), u ^ 2 = 1 → paf (fun x => u * f x) s = paf f s := by
    intro u f s hu
    unfold paf
    exact Finset.sum_congr rfl fun x _ => by linear_combination (f x * f (x + s)) * hu
  obtain ⟨ha, hb, hs⟩ := h
  have h' : IsLegendrePair l (fun x => (∑ y, a y) * a x) (fun x => (∑ y, b y) * b x) :=
    ⟨fun x => hsign h1 (ha x), fun x => hsign h2 (hb x), fun s h0 => by
      rw [hpaf _ _ _ h1, hpaf _ _ _ h2]; exact hs s h0⟩
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2 × ZMod l) = 2 * l + 2 := by
    simp [ZMod.card]; ring
  refine hasOrder_of_isHadamard (isHadamard_of_pm
    (legMatrix (fun x => (∑ y, a y) * a x) (fun x => (∑ y, b y) * b x)) (fun p q => ?_) ?_) hcard
  · rcases p with i | ⟨I, x⟩ <;> rcases q with j | ⟨J, z⟩
    · fin_cases i <;> fin_cases j <;> simp [legMatrix]
    · fin_cases i <;> fin_cases J <;> simp [legMatrix]
    · fin_cases I <;> fin_cases j <;> simp [legMatrix]
    · exact core_pm h'.1 h'.2.1 I J x z
  · rw [hcard]
    exact legMatrix_mul_transpose h' (by rw [← Finset.mul_sum, ← sq, h1]) (by rw [← Finset.mul_sum, ← sq, h2])

/-- The length of a Legendre pair is odd. -/
theorem IsLegendrePair.odd {a b : ZMod l → ℤ} (h : IsLegendrePair l a b) : Odd l := by
  have h1 := (sq_eq_one_of_add h.sum_sq).1
  have h2 : ((∑ x, a x : ℤ) : ZMod 2) = (l : ZMod 2) := by
    push_cast
    rw [Finset.sum_congr rfl fun x _ => show ((a x : ℤ) : ZMod 2) = 1 by
      rcases h.1 x with e | e <;> rw [e] <;> decide]
    simp [ZMod.card]
  have h3 : ((∑ x, a x : ℤ) : ZMod 2) = 1 := by
    rcases sign_of_sq h1 with e | e <;> rw [e] <;> decide
  exact ZMod.natCast_eq_one_iff_odd.mp (h2.symm.trans h3)

/-- The two-circulant core as a matrix on `Fin 2 × ZMod l`. -/
def coreMatrix (a b : ZMod l → ℤ) : Matrix (Fin 2 × ZMod l) (Fin 2 × ZMod l) ℤ :=
  fun p q => core a b p.1 q.1 p.2 q.2

/-- **P5.** A periodic Golay pair of length `v` gives a Hadamard matrix of order `2v`. -/
theorem hasOrder_of_periodicGolay (a b : ZMod l → ℤ) (ha : ∀ x, a x = 1 ∨ a x = -1)
    (hb : ∀ x, b x = 1 ∨ b x = -1) (h : ∀ s : ZMod l, s ≠ 0 → paf a s + paf b s = 0) : HasOrder (2 * l) := by
  have hcard : Fintype.card (Fin 2 × ZMod l) = 2 * l := by simp [ZMod.card]
  refine hasOrder_of_isHadamard (isHadamard_of_pm (coreMatrix a b)
    (fun p q => core_pm ha hb _ _ _ _) ?_) hcard
  rw [hcard]
  ext ⟨I, x⟩ ⟨J, y⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, Prod.mk.injEq, coreMatrix]
  rw [core_gram]
  by_cases hIJ : I = J
  · by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left hIJ, ite_eq_left ⟨hIJ, rfl⟩, sub_self, GS.paf_zero a ha, GS.paf_zero b hb]
      push_cast
      simp only [smul_eq_mul]
      ring
    · rw [ite_eq_left hIJ, ite_eq_right fun h => hxy h.2, h _ (sub_ne_zero.mpr hxy), smul_zero]
  · rw [ite_eq_right hIJ, ite_eq_right fun h => hIJ h.1, smul_zero]

end two

/-- **P4.** Legendre pairs at every odd length give the Hadamard conjecture: for the order `4k` use the
length `2k - 1`. -/
theorem conjecture_of_legendrePairs
    (h : ∀ (l : ℕ) [NeZero l], Odd l → ∃ a b : ZMod l → ℤ, IsLegendrePair l a b) : Conjecture := by
  intro k hk
  have : NeZero (2 * k - 1) := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := h (2 * k - 1) ⟨k - 1, by omega⟩
  have := hasOrder_of_legendrePair hab
  rwa [show 2 * (2 * k - 1) + 2 = 4 * k by omega] at this

/-- A Legendre pair of length 1. -/
theorem isLegendrePair_one : IsLegendrePair 1 ![1] ![1] :=
  ⟨signs 0 _ (by decide), signs 0 _ (by decide), by decide⟩

/-- A Legendre pair of length 3. -/
theorem isLegendrePair_three : IsLegendrePair 3 ![1, 1, -1] ![1, 1, -1] :=
  ⟨signs 2 _ (by decide), signs 2 _ (by decide), by decide⟩

/-- A Legendre pair of length 5. -/
theorem isLegendrePair_five : IsLegendrePair 5 ![1, 1, -1, -1, 1] ![1, -1, 1, 1, -1] :=
  ⟨signs 4 _ (by decide), signs 4 _ (by decide), by decide⟩

/-- A periodic Golay pair of length 2, so P5 is not empty: order 4. -/
theorem hasOrder_four_via_periodicGolay : HasOrder 4 :=
  hasOrder_of_periodicGolay (l := 2) ![1, 1] ![1, -1] (signs 1 _ (by decide)) (signs 1 _ (by decide)) (by decide)

/-! ### Negative controls: each definition refuses a wrong example -/

theorem not_isTQuad_bad : ¬ IsTQuad 3 ![![1, 1, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] :=
  fun h => absurd (h.2.2 1 (by decide)) (by decide)

theorem not_isBase_bad : ¬ IsBase 1 ![1, 1] ![1, 1] ![1] ![1] :=
  fun h => absurd (h.2.2.2.2 1 le_rfl) (by decide)

theorem not_isLegendrePair_bad : ¬ IsLegendrePair 3 ![1, 1, 1] ![1, 1, -1] :=
  fun h => absurd (h.2.2 1 (by decide)) (by decide)

end Sufficient
end HC
