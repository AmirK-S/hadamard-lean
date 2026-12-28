/-
Dirichlet and reciprocity. For `n ≡ 1, 2 (mod 4)` or `n ≡ 3 (mod 8)` there are integers `d, x, y` with `d ≥ 1`,
`d n - 1 ≥ 1` and `x² + d = y (d n - 1)`.




This is the only module that uses Dirichlet's theorem and the Jacobi symbol `J(a | b)` (`a : ℤ`, `b : ℕ`). No natural
subtraction: the links are written `p + 1 = d * n` and `2 * p + 1 = d * n`; `d * n - 1` appears only in ℤ.







Depends on: Mathlib only (independent of Form.lean and Reduce.lean).
-/
import Mathlib

open scoped NumberTheorySymbols

namespace HC.ThreeSq

/-! ### The two interfaces to Mathlib -/

/-- Dirichlet's theorem in division form: if `a < q` and `a`, `q` are coprime (Bezout form, over ℤ), some
prime is `q j + a` with `j` a natural number.

-/
theorem exists_prime_progression {q a : ℕ} (ha : a < q) (hc : IsCoprime (a : ℤ) (q : ℤ)) :
    ∃ p j : ℕ, p.Prime ∧ p = q * j + a := by
  have hq : q ≠ 0 := by omega
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 hq (Nat.isCoprime_iff_coprime.mp hc)
  have h1 : p % q = a := Nat.mod_eq_of_modEq hmod ha
  refine ⟨p, p / q, hp, ?_⟩
  have h2 := Nat.div_add_mod p q
  rw [h1] at h2
  exact h2.symm

/-- If `p` is prime and `J(-d | p) = 1`, then `p` divides `x² + d` for some integer `x`.


-/
theorem exists_sq_add_of_jacobi (p : ℕ) [Fact p.Prime] (d : ℤ) (h : J(-d | p) = 1) :
    ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + d := by
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨x, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hr ⊢
  linear_combination -hr

/-! ### The two symbols (Lemmas H1 and H2) -/

/-- Lemma H1: `p` odd, `e ≡ 1 (mod 4)` and `e ∣ p + 1` give `J(e | p) = 1` (`p`, `e` need not be prime).


-/
theorem jacobi_eq_one_of_dvd_succ {p e : ℕ} (hp : Odd p) (he : e % 4 = 1) (h : e ∣ p + 1) :
    J((e : ℤ) | p) = 1 := by
  have he_odd : Odd e := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one he)
  have h1 : J((e : ℤ) | p) = J((p : ℤ) | e) := jacobiSym.quadratic_reciprocity_one_mod_four he hp
  have h2 : (p : ℤ) % (e : ℤ) = (-1) % (e : ℤ) := by
    refine Int.modEq_iff_dvd.mpr ?_
    obtain ⟨c, hc⟩ := h
    have hc' : (p : ℤ) + 1 = e * c := by exact_mod_cast hc
    exact ⟨-c, by linear_combination -hc'⟩
  have h3 : J((p : ℤ) | e) = J(-1 | e) := jacobiSym.mod_left' h2
  have h4 : J(-1 | e) = ZMod.χ₄ e := jacobiSym.at_neg_one he_odd
  rw [h1, h3, h4, ZMod.χ₄_nat_one_mod_four he]



/-- Lemma H2: `d ≡ 1 (mod 8)` and `d ∣ 2p + 1` give `J(p | d) = 1`.


-/
theorem jacobi_eq_one_of_dvd_two_mul_succ {p d : ℕ} (hd : d % 8 = 1) (h : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have hd4 : d % 4 = 1 := by omega
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have h1 : (2 * (p : ℤ)) % (d : ℤ) = (-1) % (d : ℤ) := by
    refine Int.modEq_iff_dvd.mpr ?_
    obtain ⟨c, hc⟩ := h
    have hc' : 2 * (p : ℤ) + 1 = d * c := by exact_mod_cast hc
    exact ⟨-c, by linear_combination -hc'⟩
  have h2 : J(2 * (p : ℤ) | d) = 1 := by
    rw [jacobiSym.mod_left' h1, jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_one_mod_four hd4]
  have h3 : ZMod.χ₈ (d : ZMod 8) = 1 := by
    rw [ZMod.χ₈_nat_mod_eight, hd]; rfl
  rw [jacobiSym.mul_left 2 (p : ℤ) d, jacobiSym.at_two hd_odd, h3, one_mul] at h2
  exact h2

/-! ### The parity lift -/

/-- If `p` and `d` are odd and `p ∣ x₀² + d`, then `2p ∣ x² + d` for some integer `x`.


-/
theorem exists_two_mul_dvd {p : ℕ} (hp : Odd p) {d x₀ : ℤ} (hd : Odd d) (h : (p : ℤ) ∣ x₀ ^ 2 + d) :
    ∃ x : ℤ, 2 * (p : ℤ) ∣ x ^ 2 + d := by
  obtain ⟨c, hc⟩ := hp
  have hc' : (p : ℤ) = 2 * c + 1 := by exact_mod_cast hc
  refine ⟨x₀ + p * (x₀ + 1), ?_⟩
  have h1 : (p : ℤ) ∣ (x₀ + p * (x₀ + 1)) ^ 2 + d := by
    have e : (x₀ + p * (x₀ + 1)) ^ 2 + d
        = (x₀ ^ 2 + d) + p * ((x₀ + 1) * (2 * x₀ + p * (x₀ + 1))) := by ring
    rw [e]
    exact dvd_add h (dvd_mul_right _ _)
  have hx : Odd (x₀ + p * (x₀ + 1)) := ⟨x₀ + c * (x₀ + 1), by rw [hc']; ring⟩
  have h2 : (2 : ℤ) ∣ (x₀ + p * (x₀ + 1)) ^ 2 + d :=
    even_iff_two_dvd.mp ((hx.pow).add_odd hd)
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := ⟨-c, 1, by rw [hc']; ring⟩
  exact hcop.mul_dvd h2 h1

/-! ### The auxiliary prime in each class -/

/-- Class E, the prime: for `n ≡ 2 (mod 4)` there are a prime `p ≡ 1 (mod 4)` and `d ≡ 1 (mod 4)` with
`p + 1 = d n`.

-/
theorem exists_prime_E {n : ℕ} (hn : n % 4 = 2) :
    ∃ p d : ℕ, p.Prime ∧ p % 4 = 1 ∧ d % 4 = 1 ∧ p + 1 = d * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  obtain ⟨p, j, hp, hpj⟩ := exists_prime_progression (q := 4 * (4 * k + 2)) (a := 4 * k + 1)
    (by omega) ⟨4 * k + 1, -k, by push_cast; ring⟩
  have h1 : p = 4 * ((4 * k + 2) * j + k) + 1 := by rw [hpj]; ring
  exact ⟨p, 4 * j + 1, hp, by omega, by omega, by rw [hpj]; ring⟩

/-- Class O1, the prime: for `n ≡ 1 (mod 4)` there are a prime `p ≡ 1 (mod 8)` and `e ≡ 1 (mod 4)` with
`p + 1 = 2 e n`.

-/
theorem exists_prime_O1 {n : ℕ} (hn : n % 4 = 1) :
    ∃ p e : ℕ, p.Prime ∧ p % 8 = 1 ∧ e % 4 = 1 ∧ p + 1 = 2 * e * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  obtain ⟨p, j, hp, hpj⟩ := exists_prime_progression (q := 8 * (4 * k + 1)) (a := 8 * k + 1)
    (by omega) ⟨8 * k + 1, -(2 * k), by push_cast; ring⟩
  have h1 : p = 8 * ((4 * k + 1) * j + k) + 1 := by rw [hpj]; ring
  exact ⟨p, 4 * j + 1, hp, by omega, by omega, by rw [hpj]; ring⟩

/-- Class O3, the prime: for `n ≡ 3 (mod 8)` there are a prime `p ≡ 1 (mod 4)` and `d ≡ 1 (mod 8)` with
`2p + 1 = d n`.

-/
theorem exists_prime_O3 {n : ℕ} (hn : n % 8 = 3) :
    ∃ p d : ℕ, p.Prime ∧ p % 4 = 1 ∧ d % 8 = 1 ∧ 2 * p + 1 = d * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  obtain ⟨p, j, hp, hpj⟩ := exists_prime_progression (q := 4 * (8 * k + 3)) (a := 4 * k + 1)
    (by omega) ⟨8 * k + 1, -k, by push_cast; ring⟩
  have h1 : p = 4 * ((8 * k + 3) * j + k) + 1 := by rw [hpj]; ring
  exact ⟨p, 8 * j + 1, hp, by omega, by omega, by rw [hpj]; ring⟩

/-! ### Theorem C

In these statements `d` is an integer and `n` a natural number, so `d * n - 1` is `d * (n : ℤ) - 1`, in ℤ. -/

/-- Class E of Theorem C: `n ≡ 2 (mod 4)`.

-/
theorem exists_aux_E {n : ℕ} (hn : n % 4 = 2) :
    ∃ d x y : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ x ^ 2 + d = y * (d * n - 1) := by
  obtain ⟨p, d, hp, hp4, hd4, hpd⟩ := exists_prime_E hn
  have := Fact.mk hp
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have h1 : J(-(d : ℤ) | p) = 1 := by
    rw [jacobiSym.neg (d : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    exact jacobi_eq_one_of_dvd_succ hp_odd hd4 ⟨n, hpd⟩
  obtain ⟨x, y, hxy⟩ := exists_sq_add_of_jacobi p (d : ℤ) h1
  have hpd' : (p : ℤ) + 1 = d * n := by exact_mod_cast hpd
  have hpn : (d : ℤ) * n - 1 = p := by linarith
  refine ⟨d, x, y, by omega, ?_, ?_⟩
  · rw [hpn]; exact_mod_cast hp.pos
  · rw [hpn, hxy]; ring

/-- Class O1 of Theorem C: `n ≡ 1 (mod 4)`.


-/
theorem exists_aux_O1 {n : ℕ} (hn : n % 4 = 1) :
    ∃ d x y : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ x ^ 2 + d = y * (d * n - 1) := by
  obtain ⟨p, e, hp, hp8, he4, hpe⟩ := exists_prime_O1 hn
  have := Fact.mk hp
  have hp4 : p % 4 = 1 := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have h2 : ZMod.χ₈ (p : ZMod 8) = 1 := by
    rw [ZMod.χ₈_nat_mod_eight, hp8]; rfl
  have h1 : J(-(2 * (e : ℤ)) | p) = 1 := by
    rw [jacobiSym.neg (2 * (e : ℤ)) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.mul_left 2 (e : ℤ) p, jacobiSym.at_two hp_odd, h2, one_mul]
    exact jacobi_eq_one_of_dvd_succ hp_odd he4 ⟨2 * n, by rw [hpe]; ring⟩
  obtain ⟨x, y, hxy⟩ := exists_sq_add_of_jacobi p (2 * (e : ℤ)) h1
  have hpe' : (p : ℤ) + 1 = 2 * e * n := by exact_mod_cast hpe
  have hpn : 2 * (e : ℤ) * n - 1 = p := by linarith
  refine ⟨2 * (e : ℤ), x, y, by omega, ?_, ?_⟩
  · rw [hpn]; exact_mod_cast hp.pos
  · rw [hpn, hxy]; ring

/-- Class O3 of Theorem C: `n ≡ 3 (mod 8)`.


-/
theorem exists_aux_O3 {n : ℕ} (hn : n % 8 = 3) :
    ∃ d x y : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ x ^ 2 + d = y * (d * n - 1) := by
  obtain ⟨p, d, hp, hp4, hd8, hpd⟩ := exists_prime_O3 hn
  have := Fact.mk hp
  have hd4 : d % 4 = 1 := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have h2 : J((d : ℤ) | p) = J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hp_odd
  have h1 : J(-(d : ℤ) | p) = 1 := by
    rw [jacobiSym.neg (d : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul, h2]
    exact jacobi_eq_one_of_dvd_two_mul_succ hd8 ⟨n, hpd⟩
  obtain ⟨x₀, hx₀⟩ := exists_sq_add_of_jacobi p (d : ℤ) h1
  obtain ⟨x, y, hxy⟩ := exists_two_mul_dvd hp_odd hd_odd.natCast hx₀
  have hpd' : 2 * (p : ℤ) + 1 = d * n := by exact_mod_cast hpd
  have hpn : (d : ℤ) * n - 1 = 2 * p := by linarith
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine ⟨d, x, y, by omega, ?_, ?_⟩
  · rw [hpn]; linarith
  · rw [hpn, hxy]; ring

/-- Theorem C: for `n ≡ 1 (mod 4)`, `n ≡ 2 (mod 4)` or `n ≡ 3 (mod 8)` there are integers `d ≥ 1`, `x`, `y`
with `d n - 1 ≥ 1` and `x² + d = y (d n - 1)`.
 -/
theorem exists_aux {n : ℕ} (hn : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) :
    ∃ d x y : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ x ^ 2 + d = y * (d * n - 1) := by
  rcases hn with h | h | h
  · exact exists_aux_O1 h
  · exact exists_aux_E h
  · exact exists_aux_O3 h

/-! ### Checks

The two examples marked "through" use a theorem of this file. That Theorem C fails for `n = 7` is shown in Main.lean. -/

-- through: the hypotheses can be met (`q = 8`, `a = 1`).
example : ∃ p j : ℕ, p.Prime ∧ p = 8 * j + 1 := exists_prime_progression (by norm_num) ⟨1, 0, by norm_num⟩

-- negative control: coprimality cannot be dropped (`6 j + 4` is never prime).
example : ¬ ∃ p j : ℕ, p.Prime ∧ p = 6 * j + 4 := by
  rintro ⟨p, j, hp, h⟩
  rcases hp.eq_two_or_odd with h2 | h2 <;> omega

-- negative control: `J(-1 | 3) = -1`, and 3 never divides `x² + 1`.
example : J(-1 | 3) = -1 := by norm_num


example : ¬ ∃ x : ℤ, (3 : ℤ) ∣ x ^ 2 + 1 := by
  rintro ⟨x, h⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = 3 * k ∨ x = 3 * k + 1 ∨ x = 3 * k + 2 := ⟨x / 3, by omega⟩
  rcases hk with hk | hk | hk
  · have h1 : x ^ 2 = 3 * (3 * k ^ 2) := by rw [hk]; ring
    omega
  · have h1 : x ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    omega
  · have h1 : x ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by rw [hk]; ring
    omega

-- `e = 5`, `p = 9` (`p` not prime), through; and the direct value.
example : J(((5 : ℕ) : ℤ) | 9) = 1 := jacobi_eq_one_of_dvd_succ ⟨4, by norm_num⟩ (by norm_num) (by norm_num)

example : J(5 | 9) = 1 := by norm_num

-- A sample that can fail. The bottom 9 above is a square, so
-- `J(a | 9) = 1` for every `a` prime to 3 and that value tests little. Here `e = 5`, `p = 39 = 3 · 13` (odd, not prime, not
-- a square, `5 ∣ 39 + 1`), and `J(5 | 3) = J(5 | 13) = -1`: the symbol is 1 although 5 is not a square modulo 39.
example : 5 ∣ 39 + 1 ∧ J(5 | 39) = 1 := ⟨by norm_num, by norm_num⟩

-- negative control: `e = 3`, `p = 5` has `e ∣ p + 1` but `e % 4 = 3`.
example : 3 ∣ 5 + 1 ∧ J(3 | 5) = -1 := ⟨by norm_num, by norm_num⟩

-- `d = 9`, `p = 13`; negative control: `d = 5`, `p = 7` has `d ∣ 2p + 1` but `d % 8 = 5`.
example : 9 ∣ 2 * 13 + 1 ∧ J(13 | 9) = 1 := ⟨by norm_num, by norm_num⟩

-- A sample that can fail (same reason: the bottom 9 is a square). `d = 65 = 5 · 13`
-- (`65 % 8 = 1`, not a square), `p = 32`, and `J(32 | 5) = J(32 | 13) = -1`.
example : 65 ∣ 2 * 32 + 1 ∧ J(32 | 65) = 1 := ⟨by norm_num, by norm_num⟩

example : 5 ∣ 2 * 7 + 1 ∧ J(7 | 5) = -1 := ⟨by norm_num, by norm_num⟩

-- negative control: `p` odd cannot be dropped (`p = 2`, `d = 1`, `x₀ = 1`).
example : ((2 : ℕ) : ℤ) ∣ 1 ^ 2 + 1 ∧ ¬ ∃ x : ℤ, 2 * ((2 : ℕ) : ℤ) ∣ x ^ 2 + 1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, c, h⟩
  push_cast at h
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' x
  · have h1 : x ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    omega
  · have h1 : x ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
    omega

-- the conclusions at `n = 2, 1, 3`, with the primes 17, 17, 13.
example : Nat.Prime 17 ∧ 17 % 4 = 1 ∧ 9 % 4 = 1 ∧ 17 + 1 = 9 * 2 := by norm_num

example : Nat.Prime 17 ∧ 17 % 8 = 1 ∧ 9 % 4 = 1 ∧ 17 + 1 = 2 * 9 * 1 := by norm_num

example : Nat.Prime 13 ∧ 13 % 4 = 1 ∧ 9 % 8 = 1 ∧ 2 * 13 + 1 = 9 * 3 := by norm_num

-- D11: the conclusion at `n = 1, 2, 3`, with explicit witnesses.
example : ∃ d x y : ℤ, 0 < d ∧ 0 < d * ((1 : ℕ) : ℤ) - 1 ∧ x ^ 2 + d = y * (d * ((1 : ℕ) : ℤ) - 1) :=
  ⟨18, 4, 2, by norm_num, by norm_num, by norm_num⟩

example : ∃ d x y : ℤ, 0 < d ∧ 0 < d * ((2 : ℕ) : ℤ) - 1 ∧ x ^ 2 + d = y * (d * ((2 : ℕ) : ℤ) - 1) :=
  ⟨9, 5, 2, by norm_num, by norm_num, by norm_num⟩

example : ∃ d x y : ℤ, 0 < d ∧ 0 < d * ((3 : ℕ) : ℤ) - 1 ∧ x ^ 2 + d = y * (d * ((3 : ℕ) : ℤ) - 1) :=
  ⟨9, 15, 9, by norm_num, by norm_num, by norm_num⟩

end HC.ThreeSq
