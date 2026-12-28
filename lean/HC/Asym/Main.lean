/-
Arithmetic and headline.
Headline: `HC.asymptoticBound_two_one_three : AsymptoticBound 2 1 3`, against the definition in
`HC/Exponent.lean`:



    `AsymptoticBound a b c := ∀ m t, Odd m → a * (Nat.log 2 m / b) + c ≤ t → HasOrder (2 ^ t * m)`.
In words: for every odd `m`, a Hadamard matrix of order `2^t m` exists once `t ≥ 2 ⌊log₂ m⌋ + 3`.

No `decide` on data and no `native_decide` is used.


Depends on: HC.Asym.Assemble (G), HC.Asym.Develop (H), HC.Exponent (`AsymptoticBound`; it imports
HC.Reductions: `hasOrder_one`, `HasOrder.two_pow_mul`).
-/
import HC.Asym.Assemble
import HC.Asym.Develop
import HC.Exponent

namespace HC

/-! ### Orders from Golay lists -/

/-- `2^d` is a Hadamard order. -/
theorem hasOrder_two_pow (d : ℕ) : HasOrder (2 ^ d) := by
  simpa using hasOrder_one.two_pow_mul d

/-- Structural theorem (simplified Du-Jiang Corollary 6, real case): if `N` is the sum of a
nonempty list of `k` positive Golay lengths, there is a Hadamard matrix of order `2^(2k+1) N`.


-/
theorem hasOrder_of_golay_list (ls : List ℕ) (hne : ls ≠ []) (h : ∀ l ∈ ls, 0 < l ∧ GolayLen l) :
    HasOrder (2 ^ (2 * ls.length + 1) * ls.sum) := by
  obtain ⟨l, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hl := (h l (by simp)).1
  have hNe : NeZero (l :: rest).sum := ⟨by rw [List.sum_cons]; omega⟩
  obtain ⟨ι, _, _, X, hc, hSP, hX⟩ := Asym.exists_perfect (N := (l :: rest).sum) l rest h rfl
  have hO := Asym.perfect_to_hasOrder hc (by positivity) (hasOrder_two_pow _) hSP hX
  have e : 4 * (l :: rest).sum * 2 ^ (2 * rest.length + 1) =
      2 ^ (2 * (l :: rest).length + 1) * (l :: rest).sum := by
    rw [List.length_cons]; ring
  rwa [e] at hO

namespace Asym

/-! ### K. Digit lemma -/

/-- `SumOf R r N`: `N` is the sum of a list of at most `r` elements of `R`. -/
def SumOf (R : ℕ → Prop) (r N : ℕ) : Prop :=
  ∃ ws : List ℕ, ws.length ≤ r ∧ ws.sum = N ∧ ∀ w ∈ ws, R w

/-- More terms allowed is weaker. -/
theorem SumOf.mono_r {R : ℕ → Prop} {r r' N : ℕ} (hr : r ≤ r') (h : SumOf R r N) : SumOf R r' N := by
  obtain ⟨ws, hl, hs, hR⟩ := h
  exact ⟨ws, hl.trans hr, hs, hR⟩

/-- Sums concatenate: `List.length_append`, `List.sum_append`. -/
theorem SumOf.add {R : ℕ → Prop} {r r' a c : ℕ} (ha : SumOf R r a) (hc : SumOf R r' c) :
    SumOf R (r + r') (a + c) := by
  obtain ⟨ws, hl, hs, hR⟩ := ha
  obtain ⟨ws', hl', hs', hR'⟩ := hc
  refine ⟨ws ++ ws', ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [List.sum_append, hs, hs']
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    exacts [hR w hw, hR' w hw]

/-- If `R` is closed under doubling, multiplying every term by `2^b` keeps a sum in `R`.
 -/
theorem SumOf.two_pow_mul {R : ℕ → Prop} (hR : ∀ x, R x → R (2 * x)) {r N : ℕ} (b : ℕ)
    (h : SumOf R r N) : SumOf R r (2 ^ b * N) := by
  obtain ⟨ws, hl, hs, hRw⟩ := h
  have hRb : ∀ x, R x → R (2 ^ b * x) := by
    intro x hx
    induction b with
    | zero => simpa using hx
    | succ b ih =>
      rw [pow_succ, mul_comm (2 ^ b) 2, mul_assoc]
      exact hR _ ih
  refine ⟨ws.map (2 ^ b * ·), by simpa using hl, ?_, ?_⟩
  · rw [List.sum_map_mul_left (f := fun x => x), List.map_id', hs]
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hRb x (hRw x hx)

/-- The log identity: `⌊log₂ (N / 2^b)⌋ = ⌊log₂ N⌋ - b` (natural subtraction; both sides are
`0` when `N < 2^b`).
-/
theorem log_two_div_two_pow (b N : ℕ) : Nat.log 2 (N / 2 ^ b) = Nat.log 2 N - b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.log_div_base, ih]
    omega


/-- Digit lemma: if `R` is closed under doubling and every `0 < d < 2^b` (with `b ≥ 1`) is a
sum of at most `r` elements of `R`, then every `N > 0` is a sum of at most `r (⌊log₂ N⌋ / b + 1)`
elements of `R`.



-/
theorem digit_lemma (R : ℕ → Prop) (hR : ∀ x, R x → R (2 * x)) (b r : ℕ) (hb : 0 < b)
    (hd : ∀ d, 0 < d → d < 2 ^ b → SumOf R r d) (N : ℕ) (hN : 0 < N) :
    SumOf R (r * (Nat.log 2 N / b + 1)) N := by
  revert hN
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN
  have hdecomp : N % 2 ^ b + 2 ^ b * (N / 2 ^ b) = N := Nat.mod_add_div N (2 ^ b)
  have hmod : N % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  by_cases hN' : N / 2 ^ b = 0
  · have hNd : N % 2 ^ b = N := by rw [hN', mul_zero, add_zero] at hdecomp; exact hdecomp
    exact (hd N hN (by omega)).mono_r (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hpos : 0 < N / 2 ^ b := Nat.pos_of_ne_zero hN'
    have hb2 : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    have hlt : N / 2 ^ b < N := Nat.div_lt_self hN hb2
    have ih' := ih _ hlt hpos
    have h2b : 2 ^ b ≤ N := by
      by_contra hc
      exact hN' (Nat.div_eq_of_lt (not_le.mp hc))
    have hbN : b ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2b
    have hdiv : (Nat.log 2 N - b) / b + 1 = Nat.log 2 N / b := by
      rw [← Nat.add_div_right _ hb, Nat.sub_add_cancel hbN]
    rw [log_two_div_two_pow, hdiv] at ih'
    have h2 := ih'.two_pow_mul hR b
    by_cases hd0 : N % 2 ^ b = 0
    · rw [hd0, zero_add] at hdecomp
      rw [hdecomp] at h2
      exact h2.mono_r (by apply Nat.mul_le_mul_left; omega)
    · have h3 := (hd _ (Nat.pos_of_ne_zero hd0) hmod).add h2
      rw [hdecomp] at h3
      have e : r + r * (Nat.log 2 N / b) = r * (Nat.log 2 N / b + 1) := by ring
      rw [e] at h3
      exact h3

end Asym

/-! ### Headline -/

/-- No oddness needed: for `m > 0`, order `2^t m` exists once `t ≥ 2 ⌊log₂ m⌋ + 3`.



-/
theorem hasOrder_of_two_log (m t : ℕ) (hm : 0 < m) (ht : 2 * Nat.log 2 m + 3 ≤ t) :
    HasOrder (2 ^ t * m) := by
  have hR : ∀ x, (∃ j, x = 2 ^ j) → (∃ j, 2 * x = 2 ^ j) := by
    rintro x ⟨j, rfl⟩
    exact ⟨j + 1, by rw [pow_succ]; ring⟩
  have hd : ∀ d, 0 < d → d < 2 ^ 1 → Asym.SumOf (fun x => ∃ j, x = 2 ^ j) 1 d := by
    intro d hd1 hd2
    have : d = 1 := by rw [pow_one] at hd2; omega
    subst this
    exact ⟨[1], by simp, by simp, fun w hw => ⟨0, by simp at hw; simp [hw]⟩⟩
  obtain ⟨ws, hlen, hsum, hws⟩ := Asym.digit_lemma _ hR 1 1 Nat.one_pos hd m hm
  have hne : ws ≠ [] := by
    rintro rfl
    simp at hsum
    omega
  have hgol : ∀ l ∈ ws, 0 < l ∧ GolayLen l := by
    intro l hl
    obtain ⟨j, rfl⟩ := hws l hl
    exact ⟨by positivity, golayLen_two_pow j⟩
  have h := hasOrder_of_golay_list ws hne hgol
  rw [hsum] at h
  have hk : 2 * ws.length + 1 ≤ t := by
    rw [one_mul, Nat.div_one] at hlen
    omega
  have h' := h.two_pow_mul (t - (2 * ws.length + 1))
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk] at h'

/-- Headline: `AsymptoticBound 2 1 3`. For every odd `m` and every
`t ≥ 2 ⌊log₂ m⌋ + 3` there is a Hadamard matrix of order `2^t m`.

-/
theorem asymptoticBound_two_one_three : AsymptoticBound 2 1 3 := by
  intro m t hm ht
  rw [Nat.div_one] at ht
  exact hasOrder_of_two_log m t hm.pos ht

/-! ### Non-vacuity -/


/-- Non-vacuity of the headline at `m = 1`: `Nat.log 2 1 = 0`, so `t = 3`, order 8. -/
example : HasOrder 8 := by
  simpa using asymptoticBound_two_one_three 1 3 odd_one (by simp)

/-- Non-vacuity of I3 at `m = 1`, order 8. -/
example : HasOrder 8 := by
  simpa using hasOrder_of_two_log 1 3 Nat.one_pos (by simp)

/-- Non-vacuity of I2 with the list `[1]` (`k = 1`, `N = 1`): order `2^3 · 1 = 8`.
-/

example : HasOrder 8 := by
  simpa using hasOrder_of_golay_list [1] (by simp) (by simpa using golayLen_two_pow 0)

/-- Non-vacuity of I2 with the list `[1, 2]` (`k = 2`, `N = 3`): order `2^5 · 3 = 96`. -/
example : HasOrder 96 := by
  have h1 : GolayLen 1 := by simpa using golayLen_two_pow 0
  have h2 : GolayLen 2 := by simpa using golayLen_two_pow 1
  have h : ∀ l ∈ [1, 2], 0 < l ∧ GolayLen l := by
    intro l hl
    simp at hl
    rcases hl with rfl | rfl
    · exact ⟨Nat.one_pos, h1⟩
    · exact ⟨Nat.two_pos, h2⟩
  simpa using hasOrder_of_golay_list [1, 2] (by simp) h

/-- Type trap: in the headline, `Nat.log 2 m / 1` is `Nat.log 2 m`. -/
example (m : ℕ) : Nat.log 2 m / 1 = Nat.log 2 m := Nat.div_one _

end HC
