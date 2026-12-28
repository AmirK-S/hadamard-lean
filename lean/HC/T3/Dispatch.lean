/-
Prime check, odd dispatch, and the skew dispatch.

Mathlib's `Decidable (IsPrimePow n)` and `Nat.decidablePrime` are not used, since
they go through `Nat.minFac` (well-founded `minFacAux`). Instead:



* each odd q comes with an explicit route: a Paley witness `(p, k)` with `p ^ k = 4q - 1` (Paley I) or
  `p ^ k = 2q - 1` (Paley II), or "certificate" (4q is in the certificate list L);
* `p` prime is checked by `primeB`, trial division with structural recursion on a fuel argument;
* `p ^ k` is one kernel-accelerated `Nat.pow`.
The routes are data;
the kernel re-checks every one of them, so a wrong route only makes the build fail.

Depends on: HC/Paley.lean (`paleyI_primePow`, `paleyII_primePow`).
-/
import HC.Paley
import HC.T3.Reduction

namespace HC
namespace T3

/-! ### Prime check, structural -/

/-- `noDivUpTo p j`: no `d` with `2 ≤ d ≤ j` divides `p`. Structural recursion on `j`. -/
def noDivUpTo (p : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => noDivUpTo p d && (decide (d + 1 < 2) || p % (d + 1) != 0)

/-- Trial-division primality test: `2 ≤ p` and no divisor in `[2, p - 1]`. -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDivUpTo p (p - 1)

/-- What `noDivUpTo` certifies. -/
theorem noDivUpTo_spec {p j : ℕ} (h : noDivUpTo p j = true) :
    ∀ d, 2 ≤ d → d ≤ j → ¬ d ∣ p := by
  induction j with
  | zero => intro d h1 h2; omega
  | succ j ih =>
    simp only [noDivUpTo, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    intro d h1 h2 hd
    rcases Nat.lt_or_ge d (j + 1) with hlt | hge
    · exact ih h.1 d h1 (by omega) hd
    · obtain rfl : d = j + 1 := by omega
      rcases h.2 with h' | h'
      · omega
      · obtain ⟨c, rfl⟩ := hd
        exact h' (Nat.mul_mod_right _ _)

/-- Soundness of the prime test.
-/
theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  exact ⟨h.1, fun m h2 hlt => noDivUpTo_spec h.2 m h2 (by omega)⟩

/-! ### Routes and the odd dispatch -/

/-- How an order `4q` (q odd) is obtained. -/
inductive Route where
  /-- Paley I over GF(p^k), with `p ^ k = 4q - 1`. -/
  | paleyI (p k : ℕ)
  /-- Paley II over GF(p^k), with `p ^ k = 2q - 1`. -/
  | paleyII (p k : ℕ)
  /-- `4q` is in the certificate list. -/
  | cert

/-- Kernel check of one route for the odd number `q`, against the certificate list `L`.
`k != 0` matters: without it `Route.paleyII 2 0` would pass at `q = 1` (`2^0 = 2·1 - 1`). -/
def routeOK (L : List ℕ) (q : ℕ) : Route → Bool
  | .paleyI p k => primeB p && k != 0 && p ^ k == 4 * q - 1
  | .paleyII p k => primeB p && k != 0 && p ^ k == 2 * q - 1
  | .cert => L.contains (4 * q)

/-- Check routes for `q₀, q₀ + 2, q₀ + 4, …`, one per list entry. Structural on the list. -/
def coverAux (L : List ℕ) : ℕ → List Route → Bool
  | _, [] => true
  | q, r :: rs => routeOK L q r && coverAux L (q + 2) rs

/-- Cover check for the table up to `N`: the routes cover `q = 1, 3, …, 2·|R| - 1`, and the
next odd number `2·|R| + 1` already has `4q > N`. -/
def coverB (N : ℕ) (L : List ℕ) (R : List Route) : Bool :=
  decide (N < 4 * (2 * R.length + 1)) && coverAux L 1 R

/-- Paley I with a checked witness: `p` prime, `k ≠ 0`, `p ^ k = 4q - 1`, `q ≥ 1` give a skew
Hadamard matrix of order `4q`.
-/
theorem hasSkewOrder_of_paleyI_witness {p k q : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hq : 0 < q)
    (h : p ^ k = 4 * q - 1) : HasSkewOrder (4 * q) := by
  haveI := Fact.mk hp
  have h3 : p ^ k % 4 = 3 := by rw [h]; omega
  have := paleyI_primePow p k hk h3
  rwa [show p ^ k + 1 = 4 * q by omega] at this

/-- Paley II with a checked witness: `p` prime, `k ≠ 0`, `p ^ k = 2q - 1`, `q` odd give a
Hadamard matrix of order `4q`.
-/
theorem hasOrder_of_paleyII_witness {p k q : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hq : Odd q)
    (h : p ^ k = 2 * q - 1) : HasOrder (4 * q) := by
  haveI := Fact.mk hp
  obtain ⟨j, rfl⟩ := hq
  have h1 : p ^ k % 4 = 1 := by rw [h]; omega
  have := paleyII_primePow p k hk h1
  rwa [show 2 * (p ^ k + 1) = 4 * (2 * j + 1) by omega] at this

/-- One accepted route gives the order `4q`.

-/
theorem routeOK_sound {L : List ℕ} (hL : ∀ m ∈ L, HasOrder m) {q : ℕ} (hq : Odd q) {r : Route}
    (h : routeOK L q r = true) : HasOrder (4 * q) := by
  cases r with
  | paleyI p k =>
    simp only [routeOK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact (hasSkewOrder_of_paleyI_witness (primeB_sound h.1.1) h.1.2 hq.pos h.2).toHasOrder
  | paleyII p k =>
    simp only [routeOK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact hasOrder_of_paleyII_witness (primeB_sound h.1.1) h.1.2 hq h.2
  | cert =>
    simp only [routeOK] at h
    exact hL _ (by simpa using h)

/-- The route list starting at the odd number `q₀` covers `q₀ + 2i` for every `i < |R|`.
 -/
theorem coverAux_sound {L : List ℕ} (hL : ∀ m ∈ L, HasOrder m) :
    ∀ (R : List Route) (q₀ : ℕ), Odd q₀ → coverAux L q₀ R = true →
      ∀ i, i < R.length → HasOrder (4 * (q₀ + 2 * i)) := by
  intro R
  induction R with
  | nil => intro q₀ _ _ i hi; simp at hi
  | cons r rs ih =>
    intro q₀ hq₀ h i hi
    simp only [coverAux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using routeOK_sound hL hq₀ h.1
    | succ i =>
      have := ih (q₀ + 2) (hq₀.add_even even_two) h.2 i (by simpa using hi)
      rwa [show q₀ + 2 + 2 * i = q₀ + 2 * (i + 1) by ring] at this

/-- Odd dispatch: if the cover check passes and every order in `L` exists, then every order `4q`
with `q` odd and `4q ≤ N` exists. -/
theorem odd_dispatch (N : ℕ) (L : List ℕ) (R : List Route) (hL : ∀ m ∈ L, HasOrder m)
    (hcov : coverB N L R = true) : ∀ q : ℕ, Odd q → 4 * q ≤ N → HasOrder (4 * q) := by
  intro q hq hqN
  simp only [coverB, Bool.and_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨i, rfl⟩ := hq
  have := coverAux_sound hL R 1 odd_one hcov.2 i (by omega)
  rwa [show 1 + 2 * i = 2 * i + 1 by ring] at this

/-! ### Skew dispatch: Paley I or a skew certificate; Paley II is rejected (not skew). -/

/-- Skew route check. -/
def skewRouteOK (L : List ℕ) (q : ℕ) : Route → Bool
  | .paleyI p k => primeB p && k != 0 && p ^ k == 4 * q - 1
  | .paleyII _ _ => false
  | .cert => L.contains (4 * q)

/-- Skew analogue of `coverAux`. -/
def skewCoverAux (L : List ℕ) : ℕ → List Route → Bool
  | _, [] => true
  | q, r :: rs => skewRouteOK L q r && skewCoverAux L (q + 2) rs

/-- Skew analogue of `coverB`. -/
def skewCoverB (N : ℕ) (L : List ℕ) (R : List Route) : Bool :=
  decide (N < 4 * (2 * R.length + 1)) && skewCoverAux L 1 R

/-- One accepted skew route gives skew order `4q`. -/
theorem skewRouteOK_sound {L : List ℕ} (hL : ∀ m ∈ L, HasSkewOrder m) {q : ℕ} (hq : Odd q)
    {r : Route} (h : skewRouteOK L q r = true) : HasSkewOrder (4 * q) := by
  cases r with
  | paleyI p k =>
    simp only [skewRouteOK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact hasSkewOrder_of_paleyI_witness (primeB_sound h.1.1) h.1.2 hq.pos h.2
  | paleyII p k => simp [skewRouteOK] at h
  | cert =>
    simp only [skewRouteOK] at h
    exact hL _ (by simpa using h)

/-- Skew analogue of `coverAux_sound`. -/
theorem skewCoverAux_sound {L : List ℕ} (hL : ∀ m ∈ L, HasSkewOrder m) :
    ∀ (R : List Route) (q₀ : ℕ), Odd q₀ → skewCoverAux L q₀ R = true →
      ∀ i, i < R.length → HasSkewOrder (4 * (q₀ + 2 * i)) := by
  intro R
  induction R with
  | nil => intro q₀ _ _ i hi; simp at hi
  | cons r rs ih =>
    intro q₀ hq₀ h i hi
    simp only [skewCoverAux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using skewRouteOK_sound hL hq₀ h.1
    | succ i =>
      have := ih (q₀ + 2) (hq₀.add_even even_two) h.2 i (by simpa using hi)
      rwa [show q₀ + 2 + 2 * i = q₀ + 2 * (i + 1) by ring] at this

/-- Skew odd dispatch: if the skew cover check passes and every order in `L` has a skew
Hadamard matrix, every order `4q` with `q` odd and `4q ≤ N` has one. -/
theorem skew_odd_dispatch (N : ℕ) (L : List ℕ) (R : List Route) (hL : ∀ m ∈ L, HasSkewOrder m)
    (hcov : skewCoverB N L R = true) : ∀ q : ℕ, Odd q → 4 * q ≤ N → HasSkewOrder (4 * q) := by
  intro q hq hqN
  simp only [skewCoverB, Bool.and_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨i, rfl⟩ := hq
  have := skewCoverAux_sound hL R 1 odd_one hcov.2 i (by omega)
  rwa [show 1 + 2 * i = 2 * i + 1 by ring] at this

/-! ### Negative controls for the prime check and the dispatch (kernel, same evaluator as the table) -/

example : primeB 97 = true := by decide +kernel
example : primeB 91 = false := by decide +kernel   -- 91 = 7 · 13
example : primeB 1 = false := by decide +kernel
example : primeB 0 = false := by decide +kernel
/-- The `k != 0` guard bites: `2 ^ 0 = 2 · 1 - 1` would otherwise pass at `q = 1`. -/
example : routeOK [] 1 (.paleyII 2 0) = false := by decide +kernel
/-- Paley II is never accepted as a skew route, even with a valid witness (q = 7, 13 = 2·7 - 1). -/
example : skewRouteOK [] 7 (.paleyII 13 1) = false := by decide +kernel

end T3
end HC
