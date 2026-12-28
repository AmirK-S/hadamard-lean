/-
Layer D: the definition of "h passes", Theorem 4 (i)-(iv); the exact test is `testNS`.




Three-square theorem. Mathlib (pin of lean/lake-manifest.json) has Lagrange's four squares
(NumberTheory/SumFourSquares.lean) but, at the pinned version, no Legendre/Gauss three-square theorem. So the hard
direction is the explicit hypothesis `ThreeSquares` (a `def … : Prop`; Gauss, Disquisitiones,
arts. 291, 293). Every theorem that needs it takes `hT : ThreeSquares`; the library proves it in
`HC.ThreeSq.Glue`.
The easy direction is `not_sum_three_sq`.
-/
import HC.Obst2.Basic

open Finset

namespace HC
namespace Obst2

/-- `h` passes for `p`: there are integers `a₁..a₄`, each `≡ ±1 (mod 2h)`,
with `∑ aᵢ² = 4p`. (It is used for `h > 1` an odd divisor of `p - 1`; those conditions are
hypotheses of the theorems, not part of the definition.) -/
def Passes (p h : ℕ) : Prop :=
  ∃ a : Fin 4 → ℤ, (∀ i, a i ≡ 1 [ZMOD 2 * (h : ℤ)] ∨ a i ≡ -1 [ZMOD 2 * (h : ℤ)]) ∧
    ∑ i, a i ^ 2 = 4 * (p : ℤ)

/-- **Gauss–Legendre, hard direction.** Every natural number not of the form `4^a (8b + 7)` is a
sum of three squares. Hypothesis, not proved here (not in Mathlib). -/
def ThreeSquares : Prop :=
  ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

/-- `4^a (8b + 7)` is not a sum of three squares.
 -/
theorem not_sum_three_sq (a b : ℕ) : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    rintro ⟨x, y, z, h⟩
    have h8 : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by rw [h]; omega
    have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
      have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases x % 8 <;> simp
    have hy : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
      have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases y % 8 <;> simp
    have hz : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
      have : z % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]; interval_cases z % 8 <;> simp
    omega
  | succ a ih =>
    rintro ⟨x, y, z, h⟩
    have h4 : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (4 ^ a * (8 * b + 7)) := by rw [h]; ring
    have key : ∀ t : ℕ, (∃ s, t = 2 * s ∧ t ^ 2 = 4 * s ^ 2) ∨ t ^ 2 % 4 = 1 := by
      intro t
      rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
      · exact Or.inl ⟨s, rfl, by ring⟩
      · right
        have : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        omega
    rcases key x with ⟨x', -, hx⟩ | hx <;> rcases key y with ⟨y', -, hy⟩ | hy <;>
      rcases key z with ⟨z', -, hz⟩ | hz
    · exact ih ⟨x', y', z', by omega⟩
    all_goals omega

/-- `h ≥ 1`, `p = h m + 1`: `h` passes iff `m = ∑ kᵢ (h kᵢ + 1)` for some
integers `kᵢ` (row sums `aᵢ = 2h kᵢ + 1` up to sign). -/
theorem passes_iff_k {p h m : ℕ} (hh : 0 < h) (hm : p = h * m + 1) :
    Passes p h ↔ ∃ k : Fin 4 → ℤ, (m : ℤ) = ∑ i, k i * (h * k i + 1) := by
  have hhz : (0 : ℤ) < h := by exact_mod_cast hh
  have hpz : (p : ℤ) = h * m + 1 := by exact_mod_cast hm
  constructor
  · rintro ⟨a, ha, hsum⟩
    have hk : ∀ i, ∃ k : ℤ, a i ^ 2 = (2 * h * k + 1) ^ 2 := by
      intro i
      rcases ha i with h1 | h1
      · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1.symm
        exact ⟨k, by rw [show a i = 2 * h * k + 1 by linarith]⟩
      · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1.symm
        exact ⟨-k, by rw [show a i = 2 * h * k - 1 by linarith]; ring⟩
    choose k hk using hk
    refine ⟨k, ?_⟩
    simp only [Fin.sum_univ_four, hk] at hsum ⊢
    have h2 : (4 * h : ℤ) * m = 4 * h * (k 0 * (h * k 0 + 1) + k 1 * (h * k 1 + 1) +
        k 2 * (h * k 2 + 1) + k 3 * (h * k 3 + 1)) := by
      rw [hpz] at hsum; linear_combination -hsum
    exact mul_left_cancel₀ (by positivity) h2
  · rintro ⟨k, hk⟩
    refine ⟨fun i => 2 * h * k i + 1, fun i => Or.inl ?_, ?_⟩
    · exact Int.modEq_iff_dvd.mpr ⟨-k i, by ring⟩
    · simp only [Fin.sum_univ_four] at hk ⊢
      rw [hpz, hk]; ring

/-- `h ∣ h'` and `h'` passes imply `h` passes. -/
theorem passes_mono {p h h' : ℕ} (hdvd : h ∣ h') (hp : Passes p h') : Passes p h := by
  obtain ⟨a, ha, hsum⟩ := hp
  have hd : (2 * (h : ℤ)) ∣ 2 * (h' : ℤ) := mul_dvd_mul_left 2 (by exact_mod_cast hdvd)
  exact ⟨a, fun i => (ha i).imp (fun h1 => h1.of_dvd hd) (fun h1 => h1.of_dvd hd), hsum⟩

/-- `h ≥ 1`, `p = h m + 1`, `S = m - h N`:
`S² ≤ 4N ↔ (p + 1 - h² N)² ≤ 4p`. Any integer `N`. -/
theorem window_int {p h m : ℕ} (hh : 0 < h) (hm : p = h * m + 1) (N : ℤ) :
    ((m : ℤ) - h * N) ^ 2 ≤ 4 * N ↔ ((p : ℤ) + 1 - (h : ℤ) ^ 2 * N) ^ 2 ≤ 4 * p := by
  have hhz : (0 : ℤ) < (h : ℤ) ^ 2 := by positivity
  have hpz : (p : ℤ) = h * m + 1 := by exact_mod_cast hm
  have key : (h : ℤ) ^ 2 * (((m : ℤ) - h * N) ^ 2 - 4 * N) =
      ((p : ℤ) + 1 - (h : ℤ) ^ 2 * N) ^ 2 - 4 * p := by rw [hpz]; ring
  constructor
  · intro h1
    have := mul_nonpos_of_nonneg_of_nonpos hhz.le (sub_nonpos.mpr h1)
    linarith
  · intro h1
    by_contra h2
    have := mul_pos hhz (sub_pos.mpr (not_le.mp h2))
    linarith

/-- Paper form: `S² ≤ 4N ↔ (√p - 1)² ≤ h² N ≤ (√p + 1)²`.
-/
theorem window_real {p h m : ℕ} (hh : 0 < h) (hm : p = h * m + 1) (N : ℤ) :
    ((m : ℤ) - h * N) ^ 2 ≤ 4 * N ↔
      (Real.sqrt p - 1) ^ 2 ≤ (h : ℝ) ^ 2 * N ∧ (h : ℝ) ^ 2 * N ≤ (Real.sqrt p + 1) ^ 2 := by
  rw [window_int hh hm N]
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have hcast : ((p : ℤ) + 1 - (h : ℤ) ^ 2 * N) ^ 2 ≤ 4 * p ↔
      ((p : ℝ) + 1 - (h : ℝ) ^ 2 * N) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, hs, ← @Int.cast_le ℝ]
    push_cast
    norm_num
  rw [hcast, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt p), abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- The condition of Theorem 4(iii) on a pair `(N, S)`: `N ≥ 1`, `m = hN + S`, and either `S` odd with
`S² < 4N`, or `S` even with `S² ≤ 4N` and `N - S²/4` not of the form `4^a (8b + 7)`
(written without division: `4N - S² ≠ 4^(a+1) (8b + 7)`). -/
def NSCond (h m : ℕ) (N S : ℤ) : Prop :=
  1 ≤ N ∧ (m : ℤ) = h * N + S ∧
    ((Odd S ∧ S ^ 2 < 4 * N) ∨
      (Even S ∧ S ^ 2 ≤ 4 * N ∧ ¬ ∃ a b : ℕ, 4 * N - S ^ 2 = 4 ^ (a + 1) * (8 * (b : ℤ) + 7)))

/-- No three-square theorem needed. `p` an odd prime, `h > 1` odd, `p = hm + 1`:
if `h` passes there is `(N, S)` with `NSCond`.
-/
theorem passes_imp_NS {p h m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hh : Odd h) (hh1 : 1 < h)
    (hm : p = h * m + 1) (hpass : Passes p h) : ∃ N S : ℤ, NSCond h m N S := by
  have hh0 : 0 < h := by omega
  obtain ⟨k, hk⟩ := (passes_iff_k hh0 hm).mp hpass
  simp only [Fin.sum_univ_four] at hk
  refine ⟨k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2, k 0 + k 1 + k 2 + k 3, ?_, ?_, ?_⟩
  · by_contra hN
    have h0 := sq_nonneg (k 0)
    have h1 := sq_nonneg (k 1)
    have h2 := sq_nonneg (k 2)
    have h3 := sq_nonneg (k 3)
    have e0 : k 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    have e1 : k 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    have e2 : k 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    have e3 : k 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    rw [e0, e1, e2, e3] at hk
    have hm0 : m = 0 := by
      have : (m : ℤ) = 0 := by rw [hk]; ring
      exact_mod_cast this
    rw [hm0] at hm
    exact hp.one_lt.ne' (by simpa using hm)
  · rw [hk]; ring
  · have key : 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) - (k 0 + k 1 + k 2 + k 3) ^ 2 =
        (k 0 + k 1 - k 2 - k 3) ^ 2 + (k 0 - k 1 + k 2 - k 3) ^ 2 +
          (k 0 - k 1 - k 2 + k 3) ^ 2 := by ring
    rcases Int.even_or_odd (k 0 + k 1 + k 2 + k 3) with hS | hS
    · right
      refine ⟨hS, ?_, ?_⟩
      · nlinarith [sq_nonneg (k 0 + k 1 - k 2 - k 3), sq_nonneg (k 0 - k 1 + k 2 - k 3),
          sq_nonneg (k 0 - k 1 - k 2 + k 3)]
      · rintro ⟨a, b, hab⟩
        obtain ⟨s, hs⟩ := hS
        have ex : k 0 + k 1 - k 2 - k 3 = 2 * (s - k 2 - k 3) := by linarith
        have ey : k 0 - k 1 + k 2 - k 3 = 2 * (s - k 1 - k 3) := by linarith
        have ez : k 0 - k 1 - k 2 + k 3 = 2 * (s - k 1 - k 2) := by linarith
        rw [key, ex, ey, ez] at hab
        refine not_sum_three_sq a b ⟨(s - k 2 - k 3).natAbs, (s - k 1 - k 3).natAbs,
          (s - k 1 - k 2).natAbs, ?_⟩
        zify
        simp only [sq_abs]
        have : (4 : ℤ) ^ (a + 1) = 4 * 4 ^ a := by ring
        rw [this] at hab
        linarith
    · left
      refine ⟨hS, ?_⟩
      have hx : k 0 + k 1 - k 2 - k 3 ≠ 0 := by
        intro h0
        obtain ⟨s, hs⟩ := hS
        omega
      have := pow_pos (abs_pos.mpr hx) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (k 0 - k 1 + k 2 - k 3), sq_nonneg (k 0 - k 1 - k 2 + k 3)]

/-- Parity: `p = h m + 1` odd prime, `h` odd and `m = h N + S` force `N ≡ S (mod 2)`. -/
theorem even_sub_of_prime {p h m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hh : Odd h)
    (hm : p = h * m + 1) {N S : ℤ} (hmN : (m : ℤ) = h * N + S) : Even (N - S) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hme : Even m := by
    rcases Nat.even_or_odd m with h1 | h1
    · exact h1
    · exact absurd hpo (by rw [hm]; exact Nat.not_odd_iff_even.mpr ((hh.mul h1).add_one))
  obtain ⟨t, ht⟩ := hh
  obtain ⟨r, hr⟩ := hme
  refine ⟨(r : ℤ) - t * N - S, ?_⟩
  have ht' : (h : ℤ) = 2 * t + 1 := by exact_mod_cast ht
  have hr' : (m : ℤ) = r + r := by exact_mod_cast hr
  rw [ht', hr'] at hmN
  linear_combination -hmN

/-- If `x² + y² + z² ≡ 3 (mod 8)` then `x` is odd. -/
theorem odd_of_three_sq {x y z n : ℕ} (h : x ^ 2 + y ^ 2 + z ^ 2 = n) (hn : n % 8 = 3) :
    x % 2 = 1 := by
  have key : ∀ t : ℕ, (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
    intro t
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · left
      have : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      omega
    · right
      have : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
      omega
  rcases key x with hx | hx <;> rcases key y with hy | hy <;> rcases key z with hz | hz <;> omega

/-- Inverse of the 4×4 Hadamard change of variables. -/
theorem exists_k_of_NS {h m : ℕ} {N S x y z : ℤ} (hmN : (m : ℤ) = h * N + S)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 4 * N - S ^ 2) (h0 : (S + x + y + z) % 4 = 0)
    (h1 : (S + x - y - z) % 4 = 0) (h2 : (S - x + y - z) % 4 = 0)
    (h3 : (S - x - y + z) % 4 = 0) :
    ∃ k : Fin 4 → ℤ, (m : ℤ) = ∑ i, k i * (h * k i + 1) := by
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero h0
  obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h2
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero h3
  have eS : S = a + b + c + d := by linarith
  have ex : x = a + b - c - d := by linarith
  have ey : y = a - b + c - d := by linarith
  have ez : z = a - b - c + d := by linarith
  have eN : N = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [eS, ex, ey, ez] at hsq; linarith
  refine ⟨![a, b, c, d], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  rw [hmN, eN, eS]; ring

/-- Needs the three-square theorem: `NSCond` gives a passing `h`.

-/
theorem NS_imp_passes (hT : ThreeSquares) {p h m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hh : Odd h)
    (hh1 : 1 < h) (hm : p = h * m + 1) {N S : ℤ} (hNS : NSCond h m N S) : Passes p h := by
  have hh0 : 0 < h := by omega
  obtain ⟨hN1, hmN, hcase⟩ := hNS
  have hpar := even_sub_of_prime hp hp2 hh hm hmN
  rw [passes_iff_k hh0 hm]
  rcases hcase with ⟨hS, hlt⟩ | ⟨hS, hle, hne⟩
  · have hNodd : N % 2 = 1 := by
      obtain ⟨s, hs⟩ := hS
      obtain ⟨t, ht⟩ := hpar
      omega
    have hmod : (4 * N - S ^ 2) % 8 = 3 := by
      obtain ⟨s, hs⟩ := hS
      have h1 : S ^ 2 = 4 * (s * (s + 1)) + 1 := by rw [hs]; ring
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self s
      omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * N - S ^ 2 by linarith)
    have hn8 : n % 8 = 3 := by omega
    obtain ⟨x, y, z, hxyz⟩ := hT n (by
      rintro ⟨a, b, hab⟩
      rcases a with _ | a
      · rw [pow_zero, one_mul] at hab; omega
      · have : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
        omega)
    have hZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 4 * N - S ^ 2 := by
      rw [hn]; exact_mod_cast hxyz
    have hox := odd_of_three_sq hxyz hn8
    have hoy := odd_of_three_sq (x := y) (y := x) (z := z) (by rw [← hxyz]; ring) hn8
    have hoz := odd_of_three_sq (x := z) (y := x) (z := y) (by rw [← hxyz]; ring) hn8
    obtain ⟨s, hs⟩ := hS
    -- flip the sign of `x` if needed
    obtain ⟨w, hw2, hw4⟩ : ∃ w : ℤ, w ^ 2 = (x : ℤ) ^ 2 ∧ (S + w + y + z) % 4 = 0 := by
      by_cases h4 : (S + x + y + z) % 4 = 0
      · exact ⟨x, rfl, h4⟩
      · exact ⟨-x, by ring, by omega⟩
    refine exists_k_of_NS hmN (x := w) (y := y) (z := z) (by rw [hw2]; linarith) hw4 ?_ ?_ ?_ <;>
      omega
  · obtain ⟨s, hs⟩ := hS
    have hs2 : S ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N - s ^ 2 by linarith)
    obtain ⟨x, y, z, hxyz⟩ := hT n (by
      rintro ⟨a, b, hab⟩
      refine hne ⟨a, b, ?_⟩
      have hab' : (n : ℤ) = 4 ^ a * (8 * b + 7) := by exact_mod_cast hab
      rw [hs2, pow_succ]
      linear_combination 4 * hn + 4 * hab')
    have hZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = N - s ^ 2 := by
      rw [hn]; exact_mod_cast hxyz
    have hev : (s + x + y + z) % 2 = 0 := by
      have e : ∀ t : ℤ, ∃ u, t ^ 2 = t + 2 * u := by
        intro t
        obtain ⟨u, hu⟩ := Int.even_mul_succ_self t
        exact ⟨u - t, by linear_combination hu⟩
      obtain ⟨u1, h1⟩ := e s
      obtain ⟨u2, h2⟩ := e x
      obtain ⟨u3, h3⟩ := e y
      obtain ⟨u4, h4⟩ := e z
      obtain ⟨t, ht⟩ := hpar
      omega
    refine exists_k_of_NS hmN (x := 2 * x) (y := 2 * y) (z := 2 * z)
      (by rw [hs2]; linear_combination 4 * hZ) ?_ ?_ ?_ ?_ <;> omega

/-- The closed test. -/
theorem passes_iff_NS (hT : ThreeSquares) {p h m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hh : Odd h)
    (hh1 : 1 < h) (hm : p = h * m + 1) : Passes p h ↔ ∃ N S : ℤ, NSCond h m N S := by
  exact ⟨passes_imp_NS hp hp2 hh hh1 hm, fun ⟨_, _, hNS⟩ => NS_imp_passes hT hp hp2 hh hh1 hm hNS⟩

/-! ### Decidable checkers -/

/-- Candidate absolute row sums: `0 ≤ a ≤ p + 1` with `a² ≤ 4p` and `a ≡ ±1 (mod 2h)`.
(`a² ≤ 4p` implies `a ≤ p + 1`, since `4p ≤ (p + 1)²`.) -/
def cands (p h : ℕ) : List ℕ :=
  (List.range (p + 2)).filter fun a =>
    decide (a * a ≤ 4 * p) && (a % (2 * h) == 1 || (a + 1) % (2 * h) == 0)

/-- Brute-force test: four candidates with squares adding to `4p`. -/
def passesB (p h : ℕ) : Bool :=
  let A := cands p h
  A.any fun a => A.any fun b => A.any fun c => A.any fun d => a * a + b * b + c * c + d * d == 4 * p

theorem mem_cands {p h a : ℕ} :
    a ∈ cands p h ↔ a * a ≤ 4 * p ∧ (a % (2 * h) = 1 ∨ (a + 1) % (2 * h) = 0) := by
  simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · exact fun h1 => h1.2
  · refine fun h1 => ⟨?_, h1⟩
    by_contra h2
    have h3 : p + 2 ≤ a := by omega
    have := Nat.mul_le_mul h3 h3
    nlinarith [h1.1, sq_nonneg ((p : ℤ) - 1)]

theorem mod_iff_modEq {h : ℕ} (hh : 0 < h) (a : ℕ) :
    (a % (2 * h) = 1 ∨ (a + 1) % (2 * h) = 0) ↔
      ((a : ℤ) ≡ 1 [ZMOD 2 * (h : ℤ)] ∨ (a : ℤ) ≡ -1 [ZMOD 2 * (h : ℤ)]) := by
  refine or_congr ?_ ?_
  · have : (a : ℤ) ≡ 1 [ZMOD 2 * (h : ℤ)] ↔ a ≡ 1 [MOD 2 * h] := by
      rw [← Int.natCast_modEq_iff]; push_cast; rfl
    rw [this, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < 2 * h by omega)]
  · rw [← Nat.dvd_iff_mod_eq_zero, Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
    constructor
    · intro h1; exact_mod_cast h1
    · intro h1; exact_mod_cast h1

/-- Soundness and completeness of `passesB` (no three-square theorem).

-/
theorem passesB_iff {p h : ℕ} (hh : 0 < h) : passesB p h = true ↔ Passes p h := by
  have hpass : passesB p h = true ↔ ∃ a ∈ cands p h, ∃ b ∈ cands p h, ∃ c ∈ cands p h,
      ∃ d ∈ cands p h, a * a + b * b + c * c + d * d = 4 * p := by
    simp [passesB, List.any_eq_true]
  rw [hpass]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hsum⟩
    refine ⟨![(a : ℤ), b, c, d], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (mod_iff_modEq hh a).mp ((mem_cands.mp ha).2)
      · exact (mod_iff_modEq hh b).mp ((mem_cands.mp hb).2)
      · exact (mod_iff_modEq hh c).mp ((mem_cands.mp hc).2)
      · exact (mod_iff_modEq hh d).mp ((mem_cands.mp hd).2)
    · simp only [Fin.sum_univ_four, Matrix.cons_val]
      have : (a : ℤ) * a + b * b + c * c + d * d = 4 * p := by exact_mod_cast hsum
      linear_combination this
  · rintro ⟨a, ha, hsum⟩
    simp only [Fin.sum_univ_four] at hsum
    have habs : ∀ i, (((a i).natAbs * (a i).natAbs : ℕ) : ℤ) = a i ^ 2 := by
      intro i; rw [Int.natAbs_mul_self, sq]
    have hsumN : (a 0).natAbs * (a 0).natAbs + (a 1).natAbs * (a 1).natAbs +
        (a 2).natAbs * (a 2).natAbs + (a 3).natAbs * (a 3).natAbs = 4 * p := by
      have h1 := habs 0
      have h2 := habs 1
      have h3 := habs 2
      have h4 := habs 3
      have : (((a 0).natAbs * (a 0).natAbs + (a 1).natAbs * (a 1).natAbs +
        (a 2).natAbs * (a 2).natAbs + (a 3).natAbs * (a 3).natAbs : ℕ) : ℤ) = (4 * p : ℕ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, h1, h2, h3, h4, hsum]; push_cast; ring
      exact_mod_cast this
    have hmem : ∀ i, (a i).natAbs * (a i).natAbs ≤ 4 * p → (a i).natAbs ∈ cands p h := by
      intro i hle
      refine mem_cands.mpr ⟨hle, (mod_iff_modEq hh _).mpr ?_⟩
      rcases Int.natAbs_eq (a i) with e | e
      · rw [← e]; exact ha i
      · rw [show ((a i).natAbs : ℤ) = -a i by omega]
        rcases ha i with h1 | h1
        · exact Or.inr h1.neg
        · exact Or.inl (by simpa using h1.neg)
    exact ⟨_, hmem 0 (by omega), _, hmem 1 (by omega), _, hmem 2 (by omega), _,
      hmem 3 (by omega), hsumN⟩

/-- `n` is not of the form `4^a (8b + 7)`: strip factors of 4 (fuel `n`), then test `≠ 7 (mod 8)`. -/
def notExcAux : ℕ → ℕ → Bool
  | 0, n => n % 8 != 7
  | fuel + 1, n => if n != 0 && n % 4 == 0 then notExcAux fuel (n / 4) else n % 8 != 7

/-- See `notExcAux`. -/
def notExc (n : ℕ) : Bool := notExcAux n n

theorem notExcAux_iff (fuel : ℕ) : ∀ n ≤ fuel,
    (notExcAux fuel n = true ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) := by
  have base : ∀ n : ℕ, (n = 0 ∨ n % 4 ≠ 0) →
      ((n % 8 != 7) = true ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) := by
    intro n hn
    rw [bne_iff_ne, not_iff_not]
    constructor
    · intro h; exact ⟨0, n / 8, by rw [pow_zero, one_mul]; omega⟩
    · rintro ⟨a, b, hab⟩
      rcases a with _ | a
      · rw [pow_zero, one_mul] at hab; omega
      · exfalso
        have h1 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
        have h2 : 0 < 4 ^ a * (8 * b + 7) := by positivity
        omega
  induction fuel with
  | zero => intro n hn; exact base n (Or.inl (by omega))
  | succ f ih =>
    intro n hn
    unfold notExcAux
    split_ifs with hc
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rw [ih (n / 4) (by omega), not_iff_not]
      constructor
      · rintro ⟨a, b, hab⟩
        refine ⟨a + 1, b, ?_⟩
        have h1 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
        omega
      · rintro ⟨a, b, hab⟩
        rcases a with _ | a
        · rw [pow_zero, one_mul] at hab; omega
        · have h1 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by ring
          exact ⟨a, b, by omega⟩
    · refine base n ?_
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and] at hc
      by_cases h0 : n = 0
      · exact Or.inl h0
      · exact Or.inr (hc h0)

/-- `notExc` decides the exceptional form. -/
theorem notExc_iff (n : ℕ) : notExc n = true ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  exact notExcAux_iff n n le_rfl

/-- The test of Theorem 4(iii), as in Appendix A but scanning every `N ∈ [1, p]` instead of the window
(a superset: `NSCond` forces `N ≤ m ≤ p` when `h ≥ 3`). -/
def testNS (p h : ℕ) : Bool :=
  (List.range (p + 1)).any fun N =>
    let S : ℤ := (((p - 1) / h : ℕ) : ℤ) - (h : ℤ) * N
    decide (1 ≤ N) && decide (S ^ 2 ≤ 4 * (N : ℤ)) &&
      (if S % 2 = 1 then decide (S ^ 2 < 4 * (N : ℤ))
       else notExc ((4 * (N : ℤ) - S ^ 2).toNat / 4))

/-- One step of `testNS` decides `NSCond` at `(N, m - h N)`. -/
theorem testNS_body {h m N : ℕ} :
    ((decide (1 ≤ N) && decide (((m : ℤ) - (h : ℤ) * N) ^ 2 ≤ 4 * (N : ℤ)) &&
      (if ((m : ℤ) - (h : ℤ) * N) % 2 = 1 then decide (((m : ℤ) - (h : ℤ) * N) ^ 2 < 4 * (N : ℤ))
       else notExc ((4 * (N : ℤ) - ((m : ℤ) - (h : ℤ) * N) ^ 2).toNat / 4))) = true) ↔
      NSCond h m (N : ℤ) ((m : ℤ) - h * N) := by
  unfold NSCond
  generalize hS : (m : ℤ) - (h : ℤ) * N = S
  have hmS : (m : ℤ) = h * (N : ℤ) + S := by linarith
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hN : (1 : ℤ) ≤ (N : ℤ) ↔ 1 ≤ N := by exact_mod_cast Iff.rfl
  rw [hN]
  by_cases hodd : S % 2 = 1
  · have hO : Odd S := Int.odd_iff.mpr hodd
    have hE : ¬ Even S := Int.not_even_iff_odd.mpr hO
    rw [ite_eq_left hodd, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, hmS, Or.inl ⟨hO, h2⟩⟩
    · rintro ⟨h1, -, ⟨-, h2⟩ | ⟨h2, -⟩⟩
      · exact ⟨⟨h1, h2.le⟩, h2⟩
      · exact absurd h2 hE
  · have hE : Even S := Int.even_iff.mpr (by omega)
    have hO : ¬ Odd S := Int.not_odd_iff_even.mpr hE
    rw [ite_eq_right hodd, notExc_iff]
    have key : S ^ 2 ≤ 4 * (N : ℤ) →
        ((∃ a b : ℕ, (4 * (N : ℤ) - S ^ 2).toNat / 4 = 4 ^ a * (8 * b + 7)) ↔
          ∃ a b : ℕ, 4 * (N : ℤ) - S ^ 2 = 4 ^ (a + 1) * (8 * (b : ℤ) + 7)) := by
      intro hle
      obtain ⟨s, hs⟩ := hE
      have hs2 : S ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
      refine exists_congr fun a => exists_congr fun b => ?_
      have e1 : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) =
          4 * ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by push_cast; ring
      rw [e1, hs2]
      rw [hs2] at hle
      generalize 4 ^ a * (8 * b + 7) = c
      omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, hmS, Or.inr ⟨hE, h2, fun h4 => h3 ((key h2).mpr h4)⟩⟩
    · rintro ⟨h1, -, ⟨h2, -⟩ | ⟨-, h2, h3⟩⟩
      · exact absurd h2 hO
      · exact ⟨⟨h1, h2⟩, fun h4 => h3 ((key h2).mp h4)⟩

/-- `NSCond` with `h ≥ 3` forces `N ≤ m`. -/
theorem NSCond_le {h m : ℕ} (hh : Odd h) (hh1 : 1 < h) {N S : ℤ} (hNS : NSCond h m N S) :
    N ≤ m := by
  obtain ⟨hN1, hmN, hcase⟩ := hNS
  have hS2 : S ^ 2 ≤ 4 * N := by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1, -⟩
    · exact h1.le
    · exact h1
  have hh3 : (3 : ℤ) ≤ h := by
    obtain ⟨t, ht⟩ := hh
    omega
  have hSN : -(2 * N) ≤ S := by nlinarith
  have := mul_le_mul_of_nonneg_right hh3 (show 0 ≤ N by linarith)
  linarith

/-- With the three-square theorem, `testNS` decides `Passes` for `p` an odd
prime and `h > 1` an odd divisor of `p - 1`. -/
theorem testNS_iff (hT : ThreeSquares) {p h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hh : Odd h)
    (hh1 : 1 < h) (hdvd : h ∣ p - 1) : testNS p h = true ↔ Passes p h := by
  have hp1 := hp.one_lt
  have hh0 : 0 < h := by omega
  set m := (p - 1) / h with hmdef
  have hm : p = h * m + 1 := by
    have : h * m = p - 1 := Nat.mul_div_cancel' hdvd
    omega
  rw [passes_iff_NS hT hp hp2 hh hh1 hm]
  have hbody : testNS p h = true ↔ ∃ N < p + 1, NSCond h m (N : ℤ) ((m : ℤ) - h * N) := by
    simp only [testNS, List.any_eq_true, List.mem_range, ← hmdef]
    exact exists_congr fun N => and_congr_right fun _ => testNS_body
  rw [hbody]
  constructor
  · rintro ⟨N, -, hN⟩; exact ⟨_, _, hN⟩
  · rintro ⟨N, S, hNS⟩
    have hle := NSCond_le hh hh1 hNS
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N by linarith [hNS.1])
    have hS : S = (m : ℤ) - h * n := by linarith [hNS.2.1]
    refine ⟨n, ?_, by rw [← hS]; exact hNS⟩
    have h1 : n ≤ m := by exact_mod_cast hle
    have h2 : m ≤ h * m := Nat.le_mul_of_pos_left m hh0
    omega

/-! ### Non-vacuity and negative controls (`decide`) -/

/-- At the FO prime 29 (`28 = 4 · 7`): 7 does not pass (the only candidate is `a = 1`). -/
example : passesB 29 7 = false := by decide +kernel
example : testNS 29 7 = false := by decide +kernel

/-- Through the soundness lemma: `¬ Passes 29 7`. -/
example : ¬ Passes 29 7 := by
  rw [← passesB_iff (by norm_num)]; decide +kernel

/-- At the non-FO prime 71 (`70 = 2 · 5 · 7`): 7 fails, 5 passes with row sums `(11, -9, -9, 1)`,
`121 + 81 + 81 + 1 = 284 = 4 · 71`. The witness is checked directly, without any unproved lemma. -/
example : Passes 71 5 := ⟨![11, -9, -9, 1], by decide, by decide⟩
example : passesB 71 5 = true ∧ passesB 71 7 = false := by decide +kernel
example : testNS 71 5 = true ∧ testNS 71 7 = false := by decide +kernel

/-- At `p = 7`, `h = 3`: row sums `(5, 1, 1, 1)` (the Z_7 quadruple of Bound.lean). -/
example : Passes 7 3 := ⟨![5, 1, 1, 1], by decide, by decide⟩

/-- Negative control: one corrupted row sum (`1 ↦ 3`) breaks the identity. -/
example : ∑ i : Fin 4, ((![11, -9, -9, 3] : Fin 4 → ℤ) i) ^ 2 ≠ 4 * 71 := by decide

/-- Cross-check of the two checkers: `testNS = passesB` for every odd `p < 200` and odd `h > 1`
dividing `p - 1` (173 pairs). It is a check that
`testNS` can be wrong in a way `passesB` would catch, not a proof of `testNS_iff`.
 -/
example : ((List.range 200).all fun p => (List.range p).all fun h =>
    !(p % 2 == 1 && 1 < h && h % 2 == 1 && (p - 1) % h == 0) || (testNS p h == passesB p h)) = true := by
  decide +kernel

end Obst2
end HC
