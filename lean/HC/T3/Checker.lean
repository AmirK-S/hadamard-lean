/-
A Bool checker that the kernel runs, plus one soundness lemma, so that a certificate costs `decide +kernel` on a
Bool and never unfolds a `Finset.sum`.

It uses the decoder `HC.Cert.ofMask n m : ZMod n → ℤ` (bit `x` of `m` set gives `-1`, clear gives `1`) and
`HC.Cert.ofMask_pm`.






Design:
1. Structural recursion only: every function the kernel runs (`agreeAux`, `lagsOK`, `skewAux`, and the
   ones in Dispatch.lean) recurses structurally on a `Nat` fuel argument. No `termination_by`, no
   well-founded recursion, no `Nat.minFac`.
2. Bit-mask guard: `gsCheck` checks `m < 2 ^ n` for each mask. With the per-bit loop below, bits at
   position `≥ n` are never read, so soundness does not need the guard; it is there so that each `±1`
   sequence has exactly one accepted mask (`ofMask_inj`), which makes the "flip one bit" negative control
   meaningful.
3. `n > 0`: `gsCheck` checks `n != 0`; the soundness proof builds `NeZero n` from it (`paf` needs it).
4. Half the lags: the loop checks lags `1 .. n / 2`; `exists_half_lag` + `GS.paf_neg` cover the rest.
5. Negative controls use `decide +kernel`, the same evaluator as the certificates.

Encoding: PAF of a ±1 sequence at lag s is `2 · agree − n`, where `agree` counts positions whose bit
equals the bit `s` steps later. The four PAFs sum to 0 iff the four `agree` counts sum to `2n`. So the
kernel only does `Nat` work: `testBit` (= `1 &&& (m >>> i) != 0`), `%`, `+`, `==`, all GMP-accelerated.

-/
import HC.Certificate

open Matrix

namespace HC
namespace T3

open HC.Cert (ofMask ofMask_pm)

/-! ### Decoding and the mask guard -/

/-- Mask guard: all set bits of `m` lie below `n`. -/
def maskOK (n m : ℕ) : Bool := decide (m < 2 ^ n)

/-- Below the guard, the mask is determined by its sequence: two masks `< 2^n` that
decode to the same function on `ZMod n` are equal. (Why the guard makes bit-flip controls meaningful.)

-/
theorem ofMask_inj {n m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ n) (h₂ : m₂ < 2 ^ n)
    (h : ofMask n m₁ = ofMask n m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrFun h (i : ZMod n)
    simp only [ofMask, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at this
    cases h1 : m₁.testBit i <;> cases h2 : m₂.testBit i <;> simp_all
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hp)]

/-! ### Computable autocorrelation, structural on the fuel `i` -/

/-- `agreeAux n m s i` = number of `x < i` such that bit `x` and bit `(x + s) % n` of `m`
are equal. Structural recursion on `i`. -/
def agreeAux (n m s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => agreeAux n m s i + (bif m.testBit i == m.testBit ((i + s) % n) then 1 else 0)

/-- Agreement count over a full period. -/
def agree (n m s : ℕ) : ℕ := agreeAux n m s n

/-- A sum over `ZMod n` of a function of `x.val` is a sum over `range n`.

-/
theorem sum_zmod_eq_sum_range {n : ℕ} [NeZero n] (g : ℕ → ℤ) :
    ∑ x : ZMod n, g x.val = ∑ i ∈ Finset.range n, g i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact Fin.sum_univ_eq_sum_range g (k + 1)

/-- `2 · agreeAux − i` is the sum of the sign products over `x < i`.
 -/
theorem agreeAux_spec (n m s i : ℕ) :
    2 * (agreeAux n m s i : ℤ) - (i : ℤ) =
      ∑ x ∈ Finset.range i,
        (if m.testBit x then (-1 : ℤ) else 1) * (if m.testBit ((x + s) % n) then (-1 : ℤ) else 1) := by
  induction i with
  | zero => simp [agreeAux]
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [agreeAux]
    cases m.testBit i <;> cases m.testBit ((i + s) % n) <;> simp <;> push_cast <;> ring

/-- The checker's count gives the periodic autocorrelation of the decoded sequence:
`paf (ofMask n m) s = 2 · agree n m s − n`, for every lag `s : ℕ` (cast to `ZMod n`).

-/
theorem paf_ofMask (n m s : ℕ) [NeZero n] :
    paf (ofMask n m) (s : ZMod n) = 2 * (agree n m s : ℤ) - (n : ℤ) := by
  rw [agree, agreeAux_spec, ← sum_zmod_eq_sum_range]
  unfold paf
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [ofMask, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

/-! ### The lag loop and the GS checker -/

/-- `lagsOK … j`: at every lag `1, …, j`, the four agreement counts sum to `2n`
(equivalently, the four PAFs sum to `0`). Structural recursion on `j`. -/
def lagsOK (n ma mb mc md : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => lagsOK n ma mb mc md j &&
      (agree n ma (j + 1) + agree n mb (j + 1) + agree n mc (j + 1) + agree n md (j + 1) == 2 * n)

/-- What `lagsOK` certifies. -/
theorem lagsOK_spec {n ma mb mc md j : ℕ} (h : lagsOK n ma mb mc md j = true) :
    ∀ t, 1 ≤ t → t ≤ j →
      agree n ma t + agree n mb t + agree n mc t + agree n md t = 2 * n := by
  induction j with
  | zero => intro t h1 h2; omega
  | succ j ih =>
    simp only [lagsOK, Bool.and_eq_true, beq_iff_eq] at h
    intro t h1 h2
    rcases Nat.lt_or_ge t (j + 1) with hlt | hge
    · exact ih h.1 t h1 (by omega)
    · obtain rfl : t = j + 1 := by omega
      exact h.2

/-- Lag-half lemma: every nonzero `s : ZMod n` is `t` or `-t` for some
natural `t` with `1 ≤ t ≤ n / 2`.
-/
theorem exists_half_lag {n : ℕ} [NeZero n] (s : ZMod n) (hs : s ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n / 2 ∧ (s = (t : ZMod n) ∨ s = -(t : ZMod n)) := by
  have hv : s.val ≠ 0 := fun h' => hs ((ZMod.val_eq_zero s).mp h')
  have hlt := ZMod.val_lt s
  by_cases hle : s.val ≤ n / 2
  · exact ⟨s.val, by omega, hle, Or.inl (ZMod.natCast_zmod_val s).symm⟩
  · refine ⟨n - s.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

/-- `lagsOK` up to `n / 2` gives the exact PAF hypothesis of `HC.goethalsSeidel` for the
decoded sequences.
-/
theorem pafSum_of_lagsOK {n ma mb mc md : ℕ} [NeZero n] (h : lagsOK n ma mb mc md (n / 2) = true) :
    ∀ s : ZMod n, s ≠ 0 →
      paf (ofMask n ma) s + paf (ofMask n mb) s + paf (ofMask n mc) s + paf (ofMask n md) s = 0 := by
  intro s hs
  obtain ⟨t, ht1, ht2, hst⟩ := exists_half_lag s hs
  have hsum := lagsOK_spec h t ht1 ht2
  have e : ∀ m, paf (ofMask n m) s = 2 * (agree n m t : ℤ) - n := by
    intro m
    rcases hst with rfl | rfl
    · exact paf_ofMask n m t
    · rw [GS.paf_neg]; exact paf_ofMask n m t
  rw [e, e, e, e]
  have : ((agree n ma t + agree n mb t + agree n mc t + agree n md t : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by
    rw [hsum]
  push_cast at this
  linarith

/-- The Goethals–Seidel certificate checker: `n > 0`, the four masks pass the guard,
and the PAF sums vanish at lags `1 .. n / 2`. -/
def gsCheck (n ma mb mc md : ℕ) : Bool :=
  (n != 0) && maskOK n ma && maskOK n mb && maskOK n mc && maskOK n md &&
    lagsOK n ma mb mc md (n / 2)

/-- Soundness of the GS checker: if `gsCheck n a b c d` returns `true`, there is a Hadamard
matrix of order `4n`.
-/
theorem gsCheck_sound (n ma mb mc md : ℕ) (h : gsCheck n ma mb mc md = true) : HasOrder (4 * n) := by
  simp only [gsCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, -⟩, -⟩, -⟩, -⟩, hl⟩ := h
  haveI : NeZero n := ⟨hn⟩
  exact goethalsSeidel n _ _ _ _ (ofMask_pm n ma) (ofMask_pm n mb) (ofMask_pm n mc) (ofMask_pm n md)
    (pafSum_of_lagsOK hl)

/-! ### Skew version (needed only by the skew table) -/

/-- For every `1 ≤ v ≤ j`, bits `v` and `n - v` of `m` differ (i.e. `a(-x) = -a(x)`).
Structural recursion on `j`. Called with `j = n - 1`, so `n - v` never truncates. -/
def skewAux (n m : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => skewAux n m j && (m.testBit (j + 1) != m.testBit (n - (j + 1)))

/-- Skew GS checker: `gsCheck`, plus the first sequence is of skew type
(`a 0 = 1`: bit 0 clear; `a (-x) = -a x` for `x ≠ 0`). -/
def skewCheck (n ma mb mc md : ℕ) : Bool :=
  gsCheck n ma mb mc md && !(ma.testBit 0) && skewAux n ma (n - 1)

/-- What `skewAux` certifies, bit by bit. -/
theorem skewAux_spec {n m j : ℕ} (h : skewAux n m j = true) :
    ∀ v, 1 ≤ v → v ≤ j → m.testBit v ≠ m.testBit (n - v) := by
  induction j with
  | zero => intro v h1 h2; omega
  | succ j ih =>
    simp only [skewAux, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro v h1 h2
    rcases Nat.lt_or_ge v (j + 1) with hlt | hge
    · exact ih h.1 v h1 (by omega)
    · obtain rfl : v = j + 1 := by omega
      exact h.2

/-- The skew bits give the skew-type hypotheses of `skewGoethalsSeidel`.
 -/
theorem skewType_of_check {n m : ℕ} [NeZero n] (h0 : m.testBit 0 = false)
    (h : skewAux n m (n - 1) = true) :
    ofMask n m 0 = 1 ∧ ∀ x : ZMod n, x ≠ 0 → ofMask n m (-x) = -ofMask n m x := by
  refine ⟨by simp [ofMask, ZMod.val_zero, h0], fun x hx => ?_⟩
  have hv : x.val ≠ 0 := fun h' => hx ((ZMod.val_eq_zero x).mp h')
  have hlt := ZMod.val_lt x
  have hb := skewAux_spec h x.val (by omega) (by omega)
  simp only [ofMask, ZMod.neg_val, if_neg hx]
  cases h1 : m.testBit x.val <;> cases h2 : m.testBit (n - x.val) <;> simp_all

/-- Soundness of the skew checker: `skewCheck n a b c d = true` gives a skew Hadamard matrix
of order `4n`. -/
theorem skewCheck_sound (n ma mb mc md : ℕ) (h : skewCheck n ma mb mc md = true) :
    HasSkewOrder (4 * n) := by
  simp only [skewCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hg, hb0⟩, hsk⟩ := h
  have hb0' : ma.testBit 0 = false := by simpa using hb0
  have hg' := hg
  simp only [gsCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg'
  obtain ⟨⟨⟨⟨⟨hn, -⟩, -⟩, -⟩, -⟩, hl⟩ := hg'
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨h0, hs⟩ := skewType_of_check hb0' hsk
  exact skewGoethalsSeidel n _ _ _ _ (ofMask_pm n ma) (ofMask_pm n mb) (ofMask_pm n mc)
    (ofMask_pm n md) h0 hs (pafSum_of_lagsOK hl)

/-! ### Rehearsal, non-vacuity and negative controls (order 20)

Data (n = 5, bit x set iff entry x is -1): a = +++-- (24), b = ++++- (16), c = ++++- (16), d = ++-+- (20).

Agreement counts at lag 1: 3 + 3 + 3 + 1 = 10 = 2n; at lag 2: 1 + 3 + 3 + 3 = 10.

Negative controls: a certificate can be tested by flipping ONE bit below `n` in one mask and proving
`= false` by the
same `decide +kernel`. By `ofMask_inj` the flipped mask is a different sequence, so the control tests the
PAF loop, not the encoding. The flipped bit must be chosen so that the PAF really changes
(flipping entry 0 or 1 of d leaves the PAF unchanged).
Two more controls test the guards: a bit set at position n (same sequence, guard rejects) and n = 0.
-/

/-- The checker accepts the order-20 data. -/
example : gsCheck 5 24 16 16 20 = true := by decide +kernel

/-- Rehearsal certificate through the checker. `#print axioms hasOrder_20_viaChecker` should
show no `Lean.ofReduceBool`; only propext, Classical.choice, Quot.sound. -/
theorem hasOrder_20_viaChecker : HasOrder 20 :=
  gsCheck_sound 5 24 16 16 20 (by decide +kernel)

-- #print axioms hasOrder_20_viaChecker

/-- Negative control, PAF loop: d's entry 3 flipped (20 → 28, d = ++---); lag-1 sum becomes 4. -/
example : gsCheck 5 24 16 16 28 = false := by decide +kernel

/-- Negative control, mask guard: bit 5 set on a (same decoded sequence), so only the guard rejects. -/
example : gsCheck 5 (24 + 2 ^ 5) 16 16 20 = false := by decide +kernel

/-- Negative control, `n > 0` guard. -/
example : gsCheck 0 0 0 0 0 = false := by decide +kernel

/-- Skew checker accepts the order-20 data (a is of skew type). -/
example : skewCheck 5 24 16 16 20 = true := by decide +kernel

/-- Negative control, skew: b = ++++- as first sequence is not of skew type (bits 2 and 3 agree),
although the quadruple still passes `gsCheck`. -/
example : skewCheck 5 16 24 16 20 = false := by decide +kernel

end T3
end HC
