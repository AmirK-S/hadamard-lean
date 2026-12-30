/-
PUBLIC STATEMENTS. The main statements in plain words: the tables, classical constructions and facts, three bounds on
exponents, a multiplier bound and the skew 404 search. The other results listed in README.md are not restated here.
Most results below are stated with plain definitions written in this file (a table of integers, sums, `1` and `-1`).
The main results are proved in one or two lines from the theorem of the library that carries the real proof.
To trust a statement you read the definitions of sections 0, 3 and 7 and you check the build. You do not
have to read the other files, nor Mathlib's general definition `Matrix.IsHadamard`: section 0 proves that
the plain definitions say the same thing.

What is NOT claimed.
* The Hadamard conjecture is open. `HadamardConjecture` and `SkewHadamardConjecture` are definitions.
* No skew Hadamard matrix of order 404 is known to us, and nothing here says that none exists.
* No new matrix is given. Every matrix behind the tables comes from a cited source or construction
  (CREDITS.md; above 1000, also the headers of the certificate files imported by HC/T3/Table2000.lean). Some
  sources are recent and not refereed: see section 2.
* No novelty and no record. These are known or elementary statements, restated.

Separate AI agents, which did not see the comments or the proofs, also read most of these statements. They did
not read `hadamard_up_to_2000`, `hadamardConjecture_iff`, `skewHadamardConjecture_iff`, `searchHit404_iff_quad`, or
the bound of `skew_hadamard_up_to_352`. The points the readers raised are in the comments below.

How to check, from the folder lean/:
  lake build HC.Public                     (compiles this file and all it uses)
  lake env leanchecker HC.Public           (replays this module in the kernel)

Section 8 makes the build fail if one of the 33 theorems listed there uses an axiom other than `propext`,
`Classical.choice`, `Quot.sound`. The other 5 only link definitions. Some proofs in the library evaluate
finite checks in the kernel (`decide +kernel`). None uses `native_decide`.

Reading notes. `Fin n` is the set `{0, ..., n - 1}`. `ZMod n` is the integers modulo `n`, and `[NeZero n]`
says `n ≠ 0`. `Nat.log 2 m` is the integer part of the base 2 logarithm of `m` (`0` for `m = 0`),
`Nat.sqrt` the integer part of the square root, `/` on natural numbers the quotient of the division.
-/
import HC.Paley
import HC.Asym.Main
import HC.Asym5.Main
import HC.Sub.Main
import HC.T3.Table2
import HC.T3.SkewTable400
import HC.T3.Table2000
import HC.Obst2.Bound
import HC.ThreeSq.Main
import HC.Skew404Empty
import HC.Skew404Sym

open Finset

namespace HC
namespace Public

/-! ## 0. Plain definitions, and why they agree with the library's -/

/-- **Hadamard matrix of order `n`**, as in a textbook: a table `H i j` with `n` rows and `n` columns,
every entry `1` or `-1`, and any two different rows orthogonal. (The definition allows the orders 0, 1
and 2: the empty table, the table `[1]`, and a table with 2 rows.) -/
def IsHadamardMatrix {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

/-- **Skew Hadamard matrix**: a Hadamard matrix with `1` on the diagonal and `H j i = - H i j` off it.
(So it is `H` minus the identity that is antisymmetric, not `H`.) -/
def IsSkewHadamardMatrix {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  IsHadamardMatrix H ∧ (∀ i, H i i = 1) ∧ ∀ i j, i ≠ j → H j i = -H i j

/-- There is a Hadamard matrix of order `n`. -/
def HadamardOrder (n : ℕ) : Prop := ∃ H : Fin n → Fin n → ℤ, IsHadamardMatrix H

/-- There is a skew Hadamard matrix of order `n`. -/
def SkewHadamardOrder (n : ℕ) : Prop := ∃ H : Fin n → Fin n → ℤ, IsSkewHadamardMatrix H

/-- **The Hadamard conjecture** (open): a Hadamard matrix of order `4k` exists for every `k ≥ 1`. -/
def HadamardConjecture : Prop := ∀ k : ℕ, 0 < k → HadamardOrder (4 * k)

/-- **The skew Hadamard conjecture** (open): the same for skew Hadamard matrices. -/
def SkewHadamardConjecture : Prop := ∀ k : ℕ, 0 < k → SkewHadamardOrder (4 * k)

/-- **Periodic autocorrelation** of a sequence `f` of length `n` at shift `s`: `∑ₓ f(x) f(x + s)`,
indices modulo `n`. -/
def autocorr {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (s : ZMod n) : ℤ := ∑ x, f x * f (x + s)

/-- The plain definition is Mathlib's `Matrix.IsHadamard` for integer matrices indexed by `Fin n`. -/
theorem isHadamardMatrix_iff {n : ℕ} (H : Fin n → Fin n → ℤ) :
    IsHadamardMatrix H ↔ (Matrix.of H).IsHadamard := by
  constructor
  · rintro ⟨hpm, horth⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun i => i.elim0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      refine isHadamard_of_pm _ hpm ?_
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · have h1 : ∀ k, H i k * H i k = 1 := fun k => by
          rcases hpm i k with h | h <;> rw [h] <;> norm_num
        simp [Matrix.mul_apply, h1]
      · simp [Matrix.mul_apply, horth i j hij, hij]
  · intro hH
    refine ⟨fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), fun i j hij => ?_⟩
    simpa [Matrix.mul_apply, hij] using congr($hH.mul_conjTranspose i j)

/-- The plain skew condition is the library's `H + Hᵀ = 2 I`. -/
theorem skew_iff {n : ℕ} (H : Fin n → Fin n → ℤ) :
    ((∀ i, H i i = 1) ∧ ∀ i j, i ≠ j → H j i = -H i j) ↔
      Matrix.of H + (Matrix.of H).transpose = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  constructor
  · rintro ⟨hd, ho⟩
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hd i]
    · simp [ho i j hij, hij]
  · intro h
    have key : ∀ i j, H i j + H j i = if i = j then 2 else 0 := fun i j => by
      simpa [Matrix.one_apply] using congrFun (congrFun h i) j
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := key i i
      simp at this
      omega
    · have := key i j
      simp [hij] at this
      omega

/-- `HadamardOrder` is the library's `HasOrder`. -/
theorem hadamardOrder_iff (n : ℕ) : HadamardOrder n ↔ HasOrder n :=
  ⟨fun ⟨H, h⟩ => ⟨Matrix.of H, (isHadamardMatrix_iff H).mp h⟩,
   fun ⟨H, h⟩ => ⟨fun i j => H i j, (isHadamardMatrix_iff _).mpr h⟩⟩

/-- `SkewHadamardOrder` is the library's `HasSkewOrder`. -/
theorem skewHadamardOrder_iff (n : ℕ) : SkewHadamardOrder n ↔ HasSkewOrder n :=
  ⟨fun ⟨H, h, hs⟩ => ⟨Matrix.of H, (isHadamardMatrix_iff H).mp h, (skew_iff H).mp hs⟩,
   fun ⟨H, h, hs⟩ => ⟨fun i j => H i j, (isHadamardMatrix_iff _).mpr h, (skew_iff _).mpr hs⟩⟩

/-- The conjecture in plain words is the library's `HC.Conjecture`. Both are open statements. -/
theorem hadamardConjecture_iff : HadamardConjecture ↔ Conjecture := by
  simp only [HadamardConjecture, Conjecture, hadamardOrder_iff]

/-- The same for the skew conjecture. -/
theorem skewHadamardConjecture_iff : SkewHadamardConjecture ↔ SkewConjecture := by
  simp only [SkewHadamardConjecture, SkewConjecture, skewHadamardOrder_iff]

/-- `autocorr` is the library's `paf`. -/
theorem autocorr_eq_paf {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (s : ZMod n) : autocorr f s = paf f s := rfl

/-! ## 1. The conjecture, and what it is equivalent to -/

/-- Orders multiply (Sylvester's product). -/
theorem order_mul {a b : ℕ} (ha : HadamardOrder a) (hb : HadamardOrder b) : HadamardOrder (a * b) :=
  (hadamardOrder_iff _).mpr (((hadamardOrder_iff a).mp ha).mul ((hadamardOrder_iff b).mp hb))

/-- A Hadamard matrix of order `n > 2` has `4 ∣ n` (Mathlib's `Matrix.IsHadamard.four_dvd_card`). So, leaving
aside the orders 1 and 2, which exist, the conjecture asks for every order that this theorem does not exclude. -/
theorem four_dvd_of_order {n : ℕ} (h : HadamardOrder n) (hn : 2 < n) : 4 ∣ n := by
  obtain ⟨H, hH⟩ := (hadamardOrder_iff n).mp h
  simpa using hH.four_dvd_card (by simpa using hn)

/-- The conjecture holds as soon as it holds for `4q` with `q` odd. -/
theorem conjecture_iff_odd : HadamardConjecture ↔ ∀ q : ℕ, Odd q → HadamardOrder (4 * q) := by
  simp only [HadamardConjecture, hadamardOrder_iff]
  exact HC.conjecture_iff_odd

/-- The conjecture says: for every odd `q` and every `t ≥ 2` there is a Hadamard matrix of order `2^t q`.
This is only another way to write it: every `4k` is `2^t q` with `q` odd and `t ≥ 2`. Section 4 proves
the statement with `t` bounded from below by slowly growing functions of `q` in place of `2`. -/
theorem conjecture_iff_exponent_two :
    HadamardConjecture ↔ ∀ q t : ℕ, Odd q → 2 ≤ t → HadamardOrder (2 ^ t * q) := by
  simp only [HadamardConjecture, hadamardOrder_iff]
  exact HC.conjecture_iff_boundedExponent

/-! ## 2. Tables

Some of these orders were settled only recently, by others. The plain table contains 668, 716 and 892,
taken from a preprint of 19 November 2026 that is not peer reviewed. The kernel checks a proof for every
order, so the four theorems do not rest on a source being refereed. Names and sources:
CREDITS.md. The skew table goes up to 400 and contains the one up to 352. Order 356 in it uses four sequences of
V. Russo and T. Vincent (2026, github.com/vxvware/goethals-seidel-challenge, CC BY 4.0). Their result is not refereed.

The table up to 2000 contains the table up to 1000. For 1132, 1244, 1388, 1436, 1676, 1772, 1916, 1948 and 1964
its data come from the same preprint. Every order in it was known before this file. Sources above 1000: the
headers of HC/T3/Table2000.lean and of the certificate files that it imports. -/

/-- **Every order up to 1000.** For every `k ≥ 1` with `4k ≤ 1000` there is a Hadamard matrix of order
`4k`. -/
theorem hadamard_up_to_1000 (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 1000) : HadamardOrder (4 * k) :=
  (hadamardOrder_iff _).mpr (T3.table_1000 k hk h)

/-- **Every order up to 2000.** For every `k ≥ 1` with `4k ≤ 2000` there is a Hadamard matrix of order
`4k`. -/
theorem hadamard_up_to_2000 (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 2000) : HadamardOrder (4 * k) :=
  (hadamardOrder_iff _).mpr (T3.table_2000 k hk h)

/-- **Every skew order up to 352.** For every `k ≥ 1` with `4k ≤ 352` there is a skew Hadamard matrix of
order `4k`. Skew order 404 is open as far as we know (section 7). -/
theorem skew_hadamard_up_to_352 (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 352) : SkewHadamardOrder (4 * k) :=
  (skewHadamardOrder_iff _).mpr (T3.skew_table_352 k hk h)

/-- **Every skew order up to 400.** For every `k ≥ 1` with `4k ≤ 400` there is a skew Hadamard matrix of
order `4k`. -/
theorem skew_hadamard_up_to_400 (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 400) : SkewHadamardOrder (4 * k) :=
  (skewHadamardOrder_iff _).mpr (T3.skew_table_400 k hk h)

/-! ## 3. Constructions -/

/-- **Goethals-Seidel.** Four `±1` sequences of length `n` whose autocorrelations add up to `0` at every
non-zero shift give a Hadamard matrix of order `4n`. -/
theorem goethals_seidel (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (h : ∀ s : ZMod n, s ≠ 0 → autocorr a s + autocorr b s + autocorr c s + autocorr d s = 0) :
    HadamardOrder (4 * n) :=
  (hadamardOrder_iff _).mpr (goethalsSeidel n a b c d ha hb hc hd h)

/-- The hypotheses of the skew form of Goethals-Seidel: four `±1` sequences of length `n`, the first of
skew type (`a 0 = 1` and `a (-x) = - a x` for `x ≠ 0`), autocorrelations adding up to `0` at every
non-zero shift. Nothing is asked of `b`, `c`, `d` beyond `±1` and the sums. Only odd `n` can occur
(`skewQuad_odd`). -/
def SkewQuad (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ) : Prop :=
  (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧ (∀ x, c x = 1 ∨ c x = -1) ∧
    (∀ x, d x = 1 ∨ d x = -1) ∧ a 0 = 1 ∧ (∀ x, x ≠ 0 → a (-x) = -a x) ∧
    ∀ s : ZMod n, s ≠ 0 → autocorr a s + autocorr b s + autocorr c s + autocorr d s = 0

/-- `SkewQuad` is the library's `Skew404.SkewGSQuad`. -/
theorem skewQuad_iff {n : ℕ} [NeZero n] {a b c d : ZMod n → ℤ} :
    SkewQuad n a b c d ↔ Skew404.SkewGSQuad n a b c d :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun h => ⟨h.ha, h.hb, h.hc, h.hd, h.a_zero, h.a_skew, h.paf_sum⟩⟩

/-- **Goethals-Seidel, skew form.** If moreover the first sequence is of skew type, the matrix of order
`4n` is skew Hadamard. -/
theorem skew_goethals_seidel (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ) (h : SkewQuad n a b c d) :
    SkewHadamardOrder (4 * n) :=
  (skewHadamardOrder_iff _).mpr (skewQuad_iff.mp h).hasSkewOrder

/-- **Odd length** (a remark: it follows from the condition on `a` alone). For even `n` no sequence is of
skew type, so there is no `SkewQuad` and the theorem above says nothing. -/
theorem skewQuad_odd {n : ℕ} [NeZero n] {a b c d : ZMod n → ℤ} (h : SkewQuad n a b c d) : Odd n :=
  (skewQuad_iff.mp h).odd

/-- **Paley I.** If `q = p^k` is a prime power with `q ≡ 3 (mod 4)`, there is a skew Hadamard matrix of
order `q + 1`. -/
theorem paley_one (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hq : p ^ k % 4 = 3) :
    SkewHadamardOrder (p ^ k + 1) :=
  haveI : Fact p.Prime := ⟨hp⟩
  (skewHadamardOrder_iff _).mpr (paleyI_primePow p k hk hq)

/-- **Paley II.** If `q = p^k` is a prime power with `q ≡ 1 (mod 4)`, there is a Hadamard matrix of order
`2 (q + 1)`. -/
theorem paley_two (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hq : p ^ k % 4 = 1) :
    HadamardOrder (2 * (p ^ k + 1)) :=
  haveI : Fact p.Prime := ⟨hp⟩
  (hadamardOrder_iff _).mpr (paleyII_primePow p k hk hq)

/-! ## 4. Order `2^t m` for every `m`: three bounds on `t`

The conjecture is `t = 2` for odd `m` (section 1). Each theorem holds for every `m ≥ 1`, odd or not.
No record is claimed: stronger bounds than all three are claimed in the literature. The
logarithms and the division are rounded down. -/

/-- **First bound.** A Hadamard matrix of order `2^t m` exists as soon as `t ≥ 2 log₂ m + 3`. -/
theorem order_two_pow_mul_of_two_log (m t : ℕ) (hm : 0 < m) (ht : 2 * Nat.log 2 m + 3 ≤ t) :
    HadamardOrder (2 ^ t * m) :=
  (hadamardOrder_iff _).mpr (hasOrder_of_two_log m t hm ht)

/-- **Second bound.** The same as soon as `t ≥ 6 ⌊log₂ m / 5⌋ + 7`, that is about `1.2 log₂ m`. It is
not better than the first bound for `m < 4`. -/
theorem order_two_pow_mul_of_log_five (m t : ℕ) (hm : 0 < m) (ht : 6 * (Nat.log 2 m / 5) + 7 ≤ t) :
    HadamardOrder (2 ^ t * m) :=
  (hadamardOrder_iff _).mpr (hasOrder_of_log5 m t hm ht)

/-- **Third bound, in the end below any multiple of `log₂ m`** (a theorem of J. Kline, not refereed by a
journal when we read it). The same as soon as `t ≥ 2^(4 s + 8)`, where `s` is
the integer part of `√(log₂ log₂ m)`. Mind the two levels: the bound on `t` is itself a power of 2, and it
is at least 256 for every `m`. -/
theorem order_two_pow_mul_subpower (m t : ℕ) (hm : 0 < m)
    (ht : 2 ^ (4 * Nat.sqrt (Nat.log 2 (Nat.log 2 m)) + 8) ≤ t) : HadamardOrder (2 ^ t * m) :=
  (hadamardOrder_iff _).mpr (hasOrder_of_klineBound m t hm ht)

/-! ## 5. Sums of three squares -/

/-- **Legendre, Gauss.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8b + 7)`. (The obstruction theorems of the library use it; Mathlib, at the revision used here, does not have it.) -/
theorem three_squares (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) :=
  ThreeSq.sum_three_squares_iff n

/-! ## 6. An obstruction for sequences with a symmetry -/

/-- **Multiplier bound.** Let `p` be an odd prime and `U` a group of `h` multipliers modulo `p`. If four
`±1` sequences of length `p` are each unchanged by `x ↦ u x` for every `u` in `U`, and their
autocorrelations add up to `0` at every non-zero shift, then `p ≥ h² - h + 1`. (`[Fact p.Prime]` says that
`p` is prime.) The four sequences must be unchanged by the same group, exactly: a symmetry up to a shift
or up to sign is not covered. A necessary condition, not a construction. Public before this library: see CREDITS.md. -/
theorem multiplier_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (U : Subgroup (ZMod p)ˣ)
    (f : Fin 4 → ZMod p → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hinv : ∀ i, ∀ u ∈ U, ∀ x, f i ((u : ZMod p) * x) = f i x)
    (h : ∀ s : ZMod p, s ≠ 0 → ∑ i, autocorr (f i) s = 0) :
    (Nat.card U : ℤ) ^ 2 - Nat.card U + 1 ≤ p :=
  Obst2.hc_bound_zmod hp2 U ⟨hpm, h⟩ hinv

/-! ## 7. The open case: skew order 404

A skew Hadamard matrix of order 404 would follow from a `SkewQuad 101 a b c d` (section 3). None is known
to us. The theorems below say what such a quadruple must look like, and what a computer search for one does
and does not prove. They may all be statements about an empty set. -/

/-- **Row sums.** In a `SkewQuad` of length 101 the sums of the three free sequences are 3, 13, 15 up to
order and sign. -/
theorem skew404_row_sums {a b c d : ZMod 101 → ℤ} (h : SkewQuad 101 a b c d) :
    ((∑ x, b x).natAbs, (∑ x, c x).natAbs, (∑ x, d x).natAbs) ∈
      [(3, 13, 15), (3, 15, 13), (13, 3, 15), (13, 15, 3), (15, 3, 13), (15, 13, 3)] :=
  Skew404.skew404_rowSums (skewQuad_iff.mp h)

/-- **No second sequence of skew type.** None of the three free sequences satisfies `f (-x) = - f x` for
all `x ≠ 0`. -/
theorem skew404_no_second_skew {a b c d : ZMod 101 → ℤ} (h : SkewQuad 101 a b c d) :
    ¬ (∀ x, x ≠ 0 → b (-x) = -b x) ∧ ¬ (∀ x, x ≠ 0 → c (-x) = -c x) ∧
      ¬ (∀ x, x ≠ 0 → d (-x) = -d x) :=
  Skew404.no_two_skew_404 (skewQuad_iff.mp h)

/-- **No free sequence with a symmetry of order 5.** Let `u` be a multiplier modulo 101 with `u ≠ 1` and
`u^5 = 1` (that is, of order 5), and `t` any shift. In a `SkewQuad` of length 101 none of the three free
sequences is unchanged by `x ↦ u x + t`. With `t = 0`: none is unchanged by the multiplier `u`. This is
about each free sequence alone. Nothing is asked of `a`, which may well be unchanged by `u`. -/
theorem skew404_no_symmetry_of_order_five {a b c d : ZMod 101 → ℤ} (h : SkewQuad 101 a b c d)
    (u : (ZMod 101)ˣ) (hu1 : u ≠ 1) (hu5 : u ^ 5 = 1) (t : ZMod 101) :
    ¬ (∀ x, b (u * x + t) = b x) ∧ ¬ (∀ x, c (u * x + t) = c x) ∧ ¬ (∀ x, d (u * x + t) = d x) :=
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  (skewQuad_iff.mp h).no_affine_fixed u (orderOf_eq_prime hu5 hu1) t

/-- **What the search looks for**: `a` of skew type, row sums exactly 3, 13, 15 in this order, and the
autocorrelations adding up to `0` at the 49 shifts `1, ..., 49`. Shift 50 is not asked: it follows from the
row sums (`searchHit404_iff_quad`). The shifts 51 to 100 are the opposites of 1 to 50. -/
def SearchHit404 (a b c d : ZMod 101 → ℤ) : Prop :=
  (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧ (∀ x, c x = 1 ∨ c x = -1) ∧
    (∀ x, d x = 1 ∨ d x = -1) ∧ a 0 = 1 ∧ (∀ x, x ≠ 0 → a (-x) = -a x) ∧
    ∑ x, b x = 3 ∧ ∑ x, c x = 13 ∧ ∑ x, d x = 15 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 49 →
      autocorr a (k : ZMod 101) + autocorr b (k : ZMod 101) + autocorr c (k : ZMod 101)
        + autocorr d (k : ZMod 101) = 0

/-- `SearchHit404` is the library's `Skew404.SearchHit`. -/
theorem searchHit404_iff {a b c d : ZMod 101 → ℤ} :
    SearchHit404 a b c d ↔ Skew404.SearchHit a b c d :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
   fun h => ⟨h.ha, h.hb, h.hc, h.hd, h.a_zero, h.a_skew, h.sum_b, h.sum_c, h.sum_d, h.lags⟩⟩

/-- **A hit is a `SkewQuad` with row sums 3, 13, 15, and nothing less.** Shift 50 is not forgotten. -/
theorem searchHit404_iff_quad {a b c d : ZMod 101 → ℤ} :
    SearchHit404 a b c d ↔
      SkewQuad 101 a b c d ∧ ∑ x, b x = 3 ∧ ∑ x, c x = 13 ∧ ∑ x, d x = 15 := by
  rw [searchHit404_iff, skewQuad_iff]
  exact Skew404.searchHit_iff_quad

/-- **The search problem is exact.** A first sequence `a` can be completed to a `SkewQuad` of length 101
if and only if it can be completed to a `SearchHit404`. So fixing the row sums and leaving out shift 50
loses nothing. The sequences `b`, `c`, `d` are not the same on the two sides: they may be reordered and
negated. -/
theorem skew404_search_exact (a : ZMod 101 → ℤ) :
    (∃ b c d, SkewQuad 101 a b c d) ↔ ∃ b c d, SearchHit404 a b c d := by
  simp only [skewQuad_iff, searchHit404_iff]
  exact Skew404.skew404_search_iff a

/-- **A hit would settle order 404.** (No hit is known.) -/
theorem skew404_of_hit {a b c d : ZMod 101 → ℤ} (h : SearchHit404 a b c d) : SkewHadamardOrder 404 :=
  (skewHadamardOrder_iff _).mpr (Skew404.hasSkewOrder_404_of_search (searchHit404_iff.mp h))

/-- **A hit never comes alone** (if a hit exists: none is known). One hit gives at least `101³ = 1030301`
different hits with the same `a`: shift each free sequence. (A `Finset` has no repeated element, so `S.card`
counts different triples.) How to read this and the next two statements: they are lower bounds, not exact
numbers. The statement does not say which triples are in `S`; in the library they are the images of the given
hit (`Skew404.image`, `Skew404.imageR`, with `image_hit`, `image_injective`, `imageR_hit`,
`imageR_injective`). So they are one solution seen in many ways, not many different matrices up to
equivalence. -/
theorem skew404_hits_by_shifts {a b c d : ZMod 101 → ℤ} (h : SearchHit404 a b c d) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 101 ^ 3 ∧ ∀ T ∈ S, SearchHit404 a T.1 T.2.1 T.2.2 := by
  simp only [searchHit404_iff]
  exact (searchHit404_iff.mp h).exists_shifts

/-- **With a multiplier.** If moreover `a` is unchanged by a multiplier `u ≠ 1` with `u^5 = 1`, one hit
gives at least `5 · 101³ = 5151505` different hits with the same `a`. -/
theorem skew404_hits_with_multiplier {a b c d : ZMod 101 → ℤ} (h : SearchHit404 a b c d)
    (u : (ZMod 101)ˣ) (hu1 : u ≠ 1) (hu5 : u ^ 5 = 1) (hinv : ∀ x, a (u * x) = a x) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 5 * 101 ^ 3 ∧ ∀ T ∈ S, SearchHit404 a T.1 T.2.1 T.2.2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  simp only [searchHit404_iff]
  exact (searchHit404_iff.mp h).exists_many u (orderOf_eq_prime hu5 hu1) hinv

/-- **With the reversals.** A sequence `f` is symmetric up to a shift if `f (t - x) = f x` for some `t` and
every `x`. If moreover none of `b`, `c`, `d` is symmetric up to a shift (an assumption on the hit, not a
proved fact: the row sums 3, 13, 15 do not exclude a symmetric sequence), reading free sequences backwards
gives more: at least `8 · 5 · 101³ = 41212040` different hits with the same `a`. (Without the multiplier:
`8 · 101³`, library theorem `Skew404.SearchHit.exists_shifts_rev`.) These are the images under shifts,
reversals and powers of `u`. That a hit has no other image is not claimed. We expect, but have not proved,
that each symmetric sequence halves the count. -/
theorem skew404_hits_with_reversals {a b c d : ZMod 101 → ℤ} (h : SearchHit404 a b c d)
    (u : (ZMod 101)ˣ) (hu1 : u ≠ 1) (hu5 : u ^ 5 = 1) (hinv : ∀ x, a (u * x) = a x)
    (hb : ∀ t, ¬ ∀ x, b (-x + t) = b x) (hc : ∀ t, ¬ ∀ x, c (-x + t) = c x)
    (hd : ∀ t, ¬ ∀ x, d (-x + t) = d x) :
    ∃ S : Finset ((ZMod 101 → ℤ) × (ZMod 101 → ℤ) × (ZMod 101 → ℤ)),
      S.card = 40 * 101 ^ 3 ∧ ∀ T ∈ S, SearchHit404 a T.1 T.2.1 T.2.2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  simp only [searchHit404_iff]
  exact (searchHit404_iff.mp h).exists_many_rev u (orderOf_eq_prime hu5 hu1) hinv hb hc hd

/-- **What a search with no hit proves.** Fix `a`. Let `WB`, `WC`, `WD` be three conditions ("windows") and
`PB`, `PC`, `PD` three sets of sequences ("pools"). Suppose each pool is COMPLETE: it contains every `±1`
sequence with the prescribed row sum that satisfies its window. If no triple from the pools cancels with
`a` at the shifts 1 to 49, then `a` has no hit with its free sequences in the windows.

Completeness is a hypothesis. A pool made of random samples is not complete, and then a search with no hit
proves nothing.
The conclusion only covers what the windows keep. -/
theorem skew404_empty_search (a : ZMod 101 → ℤ) (WB WC WD : (ZMod 101 → ℤ) → Prop)
    (PB PC PD : Set (ZMod 101 → ℤ))
    (hB : ∀ f : ZMod 101 → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∑ x, f x = 3 → WB f → f ∈ PB)
    (hC : ∀ f : ZMod 101 → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∑ x, f x = 13 → WC f → f ∈ PC)
    (hD : ∀ f : ZMod 101 → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∑ x, f x = 15 → WD f → f ∈ PD)
    (hempty : ∀ b ∈ PB, ∀ c ∈ PC, ∀ d ∈ PD, ¬ ∀ k : ℕ, 1 ≤ k → k ≤ 49 →
      autocorr a (k : ZMod 101) + autocorr b (k : ZMod 101) + autocorr c (k : ZMod 101)
        + autocorr d (k : ZMod 101) = 0) :
    ¬ ∃ b c d, SearchHit404 a b c d ∧ WB b ∧ WC c ∧ WD d := by
  simp only [searchHit404_iff]
  exact Skew404.no_searchHit_of_empty_join hB hC hD hempty

/-- The sequence `++++++-----` of length 11. It is of skew type. -/
def a11 : ZMod 11 → ℤ := fun x => if x.val ≤ 5 then 1 else -1

/-- **The same method at length 11, where the pools can be complete.** The first sequence `++++++-----`
cannot be completed to a `SkewQuad` of length 11. This is about one first sequence, not about order 44:
a skew Hadamard matrix of order 44 exists (`skew_hadamard_up_to_352`). -/
theorem no_completion_11 : ¬ ∃ b c d, SkewQuad 11 a11 b c d := by
  have h : a11 = Cert.ofMask 11 1984 := by
    funext x
    revert x
    decide +kernel
  simp only [skewQuad_iff, h]
  exact Skew404.Small.no_quad_11

/-! ## 8. Checks

The definitions can be met and can fail. The 33 theorems listed below use no axiom beyond the three
standard ones: `#guard_msgs` makes the build fail if a printed list changes. -/

/-- The definition is met: order 2. -/
example : HadamardOrder 2 := (hadamardOrder_iff 2).mpr hasOrder_two

/-- The definition can fail: there is no Hadamard matrix of order 6. -/
example : ¬ HadamardOrder 6 := fun h => by
  have := four_dvd_of_order h (by norm_num)
  omega

/-- A matrix that the table gives and no formula above does: order 668. -/
example : HadamardOrder 668 := hadamard_up_to_1000 167 (by norm_num) (by norm_num)

/-- The last skew order of each skew table. -/
example : SkewHadamardOrder 352 := skew_hadamard_up_to_352 88 (by norm_num) (by norm_num)
example : SkewHadamardOrder 400 := skew_hadamard_up_to_400 100 (by norm_num) (by norm_num)

/-- The skew order that the second skew table adds data for: 356. -/
example : SkewHadamardOrder 356 := skew_hadamard_up_to_400 89 (by norm_num) (by norm_num)

/-- The third bound at `m = 1`: `Nat.log 2 1 = 0`, so the bound is `2^8 = 256`. -/
example : 2 ^ (4 * Nat.sqrt (Nat.log 2 (Nat.log 2 1)) + 8) = 256 := by simp

/-- info: 'HC.Public.isHadamardMatrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isHadamardMatrix_iff

/-- info: 'HC.Public.hadamardOrder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hadamardOrder_iff

/-- info: 'HC.Public.skewHadamardOrder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skewHadamardOrder_iff

/-- info: 'HC.Public.order_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms order_mul

/-- info: 'HC.Public.four_dvd_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms four_dvd_of_order

/-- info: 'HC.Public.hadamardConjecture_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hadamardConjecture_iff

/-- info: 'HC.Public.conjecture_iff_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conjecture_iff_odd

/--
info: 'HC.Public.conjecture_iff_exponent_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms conjecture_iff_exponent_two

/-- info: 'HC.Public.hadamard_up_to_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hadamard_up_to_1000

/-- info: 'HC.Public.hadamard_up_to_2000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hadamard_up_to_2000

/-- info: 'HC.Public.skew_hadamard_up_to_352' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew_hadamard_up_to_352

/-- info: 'HC.Public.skew_hadamard_up_to_400' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew_hadamard_up_to_400

/-- info: 'HC.Public.goethals_seidel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goethals_seidel

/-- info: 'HC.Public.skew_goethals_seidel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew_goethals_seidel

/-- info: 'HC.Public.paley_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paley_one

/-- info: 'HC.Public.paley_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paley_two

/--
info: 'HC.Public.order_two_pow_mul_of_two_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms order_two_pow_mul_of_two_log

/--
info: 'HC.Public.order_two_pow_mul_of_log_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms order_two_pow_mul_of_log_five

/--
info: 'HC.Public.order_two_pow_mul_subpower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms order_two_pow_mul_subpower

/-- info: 'HC.Public.three_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_squares

/-- info: 'HC.Public.multiplier_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multiplier_bound

/-- info: 'HC.Public.skew404_row_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_row_sums

/-- info: 'HC.Public.skew404_no_second_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_no_second_skew

/--
info: 'HC.Public.skew404_no_symmetry_of_order_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms skew404_no_symmetry_of_order_five

/-- info: 'HC.Public.skew404_hits_by_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_hits_by_shifts

/--
info: 'HC.Public.skew404_hits_with_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms skew404_hits_with_multiplier

/--
info: 'HC.Public.skew404_hits_with_reversals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms skew404_hits_with_reversals

/-- info: 'HC.Public.skewQuad_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skewQuad_odd

/-- info: 'HC.Public.searchHit404_iff_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms searchHit404_iff_quad

/-- info: 'HC.Public.skew404_search_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_search_exact

/-- info: 'HC.Public.skew404_of_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_of_hit

/-- info: 'HC.Public.skew404_empty_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew404_empty_search

/-- info: 'HC.Public.no_completion_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_completion_11

end Public
end HC
