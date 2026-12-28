/-
The general rule of the ladder: from "`r` terms per base-`2^b` digit" to `AsymptoticBound (2r) b (2r + c0)`.
This generalizes `HC.hasOrder_of_two_log` and `HC.asymptoticBound_two_one_three` (b = 1, r = 1, c0 = 1) of
`HC/Asym/Main.lean`.





Existing definitions used unchanged: `HC.HasOrder` (Statements), `HC.AsymptoticBound` (Exponent), `HC.Asym.SumOf` and
`HC.Asym.digit_lemma` (Asym.Main), `HC.HasOrder.two_pow_mul` (Reductions).

Depends on: HC.Asym.Main.
-/
import HC.Asym.Main

namespace HC

namespace Asym5

/-! ### Digit tables -/

/-- Row check of a digit table: the list `ws` has at most `r` entries, all taken in the list `L`, and its
sum is `d`. An `abbrev`, so that `decide` finds the `Decidable` instance. -/
abbrev RowOK (L : List ℕ) (r d : ℕ) (ws : List ℕ) : Prop :=
  ws.length ≤ r ∧ ws.sum = d ∧ ∀ w ∈ ws, w ∈ L

/-- A table whose rows `1 .. B-1` pass `RowOK` for a list `L` of elements of `R` shows that every
`0 < d < B` is a sum of at most `r` elements of `R`.
 -/
theorem sumOf_of_table {R : ℕ → Prop} {L : List ℕ} (hL : ∀ x ∈ L, R x) (tab : List (List ℕ)) {B r : ℕ}
    (h : ∀ d < B, 0 < d → RowOK L r d (tab.getD d [])) (d : ℕ) (hd0 : 0 < d) (hdB : d < B) :
    Asym.SumOf R r d := by
  obtain ⟨h1, h2, h3⟩ := h d hdB hd0
  exact ⟨_, h1, h2, fun w hw => hL w (h3 w hw)⟩

/-- Non-vacuity of C1: a table for base 4 with the lengths 1 and 2. Every digit below 4 has at most 2 terms. -/
example : Asym.SumOf (fun x => x = 1 ∨ x = 2) 2 3 :=
  sumOf_of_table (L := [1, 2]) (by simp) [[], [1], [2], [2, 1]] (B := 4) (by decide +kernel) 3 (by norm_num)
    (by norm_num)

/-- Negative control of C1: the same table does not pass with one term per digit (row 3 has two). -/
example : ¬ ∀ d < 4, 0 < d →
    RowOK [1, 2] 1 d (([[], [1], [2], [2, 1]] : List (List ℕ)).getD d []) := by decide +kernel

end Asym5

/-! ### Theorem B -/

/-- Theorem B, for every `m > 0`. Let `R` be a predicate on `ℕ` such that (`hS`) every nonempty list of `k`
elements of `R` with sum `N` gives a Hadamard matrix of order `2^(2k + c0) N`, (`hR`) `R` is closed under doubling, (`hd`)
every `0 < d < 2^b`, with `b ≥ 1`, is a sum of at most `r` elements of `R`. Then order `2^t m` exists once
`t ≥ 2r ⌊⌊log₂ m⌋ / b⌋ + 2r + c0`.


-/
theorem hasOrder_of_digits {R : ℕ → Prop} {c0 : ℕ}
    (hS : ∀ ws : List ℕ, ws ≠ [] → (∀ w ∈ ws, R w) → HasOrder (2 ^ (2 * ws.length + c0) * ws.sum))
    (hR : ∀ x, R x → R (2 * x)) {b r : ℕ} (hb : 0 < b)
    (hd : ∀ d, 0 < d → d < 2 ^ b → Asym.SumOf R r d) {m t : ℕ} (hm : 0 < m)
    (ht : 2 * r * (Nat.log 2 m / b) + (2 * r + c0) ≤ t) : HasOrder (2 ^ t * m) := by
  obtain ⟨ws, hlen, hsum, hws⟩ := Asym.digit_lemma R hR b r hb hd m hm
  have hne : ws ≠ [] := by
    rintro rfl
    simp at hsum
    omega
  have h := hS ws hne hws
  rw [hsum] at h
  have hk : 2 * ws.length + c0 ≤ t := by
    have e : 2 * (r * (Nat.log 2 m / b + 1)) + c0 =
        2 * r * (Nat.log 2 m / b) + (2 * r + c0) := by ring
    omega
  have h' := h.two_pow_mul (t - (2 * ws.length + c0))
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk] at h'

/-- Theorem B in the form of the ladder: `r` terms per base-`2^b` digit give `(2r, b, 2r + c0)`.
 -/
theorem asymptoticBound_of_digits {R : ℕ → Prop} {c0 : ℕ}
    (hS : ∀ ws : List ℕ, ws ≠ [] → (∀ w ∈ ws, R w) → HasOrder (2 ^ (2 * ws.length + c0) * ws.sum))
    (hR : ∀ x, R x → R (2 * x)) {b r : ℕ} (hb : 0 < b)
    (hd : ∀ d, 0 < d → d < 2 ^ b → Asym.SumOf R r d) : AsymptoticBound (2 * r) b (2 * r + c0) :=
  fun _ _ hm ht => hasOrder_of_digits hS hR hb hd hm.pos ht

end HC
