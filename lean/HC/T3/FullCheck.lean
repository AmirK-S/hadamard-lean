/-
Universal kernel certificate checker for an explicit ±1 matrix of order `N` (any construction).


Encoding. `rows : List ℕ`, one mask per row: bit `k` of `rows[i]` is set iff entry `(i, k)` is `-1`
(the convention of HC/T3/Checker.lean). Masks are "packed" (`N` bits each).

What the kernel does (`decide +kernel`, no `native_decide`):
1. `spreadRows`: each packed row becomes a "spread" row, entry `k` at bit `s * k` (`s = width N`).
   This step is NOT trusted and nothing is proved about it: the matrix whose existence we prove is the one
   read from the spread rows (`matOf`), so a wrong spread could only make the check fail.
2. `guardOK`: `N ≥ 1`, `N = 1` or `N` even, `⌈N/2⌉ < 2^s - 1`, exactly `N` spread rows, no stray bit in a
   packed row, and every spread row `R` has `R &&& mask = R` (its bits sit at multiples of `s` below `s * N`).
3. `chunkOK` (pair loop): for two rows `X`, `Y` the number of differing entries is the digit sum of
   `X ^^^ Y` in base `2^s`, which is congruent to `X ^^^ Y` modulo `2^s - 1`; the loop checks
   `(X ^^^ Y) % (2^s - 1) = N / 2`. Three big-number operations per pair.
   Kernel cost per pair is kept low by (a) raw `Nat.xor`, `Nat.mod`, `Nat.beq`, (b) a memoised Church
   list (`CL`): walking it is β-reduction and one structure projection, (c) literals forced once (`force`).
Skew: `H` is skew iff `H` and `H - 2I` both have Gram matrix `N I` and the diagonal of `H` is `+1`
(`skew_of_two_grams`), so the skew checker runs the pair loop a second time on the rows with the diagonal
entry flipped.
Large orders: `guardOK` and the pieces `chunkOK N rows a n` can be checked in separate theorems (the kernel
frees its caches between declarations) and glued by `chunkOK_join`, `fullCheck_intro`.

The loops use raw `Nat.xor`, `Nat.mod`, `Nat.beq` and the recursors `List.rec`, `Bool.rec`. They stay
computable: Mathlib compiles these recursors (Mathlib/Util/CompileInductive). Measured at order 1000, same
process and data: the same loop written with `List.all`, `^^^`, `%`, `==` is about 4 times slower in the
kernel, and without the Church list about 1.3 times slower. Recursors against pattern matching: no
measurable difference.
-/
import HC.SkewGoethalsSeidel

open Matrix

namespace HC
namespace T3

/-! ### 1. Digits in base `2^s` -/

/-- Digit `k` of `R` in base `2^s`. -/
def dig (s R k : ℕ) : ℕ := R / 2 ^ (s * k) % 2 ^ s

theorem dig_xor (s X Y k : ℕ) : dig s (X ^^^ Y) k = dig s X k ^^^ dig s Y k := by
  simp only [dig, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem dig_and (s X Y k : ℕ) : dig s (X &&& Y) k = dig s X k &&& dig s Y k := by
  simp only [dig, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- Digit `k` of the one-hot number `2^(s*i)`. -/
theorem dig_pow {s : ℕ} (hs : 1 ≤ s) (i k : ℕ) : dig s (2 ^ (s * i)) k = if k = i then 1 else 0 := by
  unfold dig
  have h1 : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  rcases Nat.lt_trichotomy k i with h | h | h
  · rw [ite_eq_right (by omega)]
    have e : s * i = s * k + s * (i - k - 1) + s := by
      have : i = k + (i - k - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    rw [e, pow_add, pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mul_mod_left]
  · subst h
    rw [ite_eq_left rfl, Nat.div_self (Nat.two_pow_pos _), Nat.mod_eq_of_lt h1]
  · rw [ite_eq_right (by omega)]
    have : 2 ^ (s * i) < 2 ^ (s * k) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_left h (by omega))
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]

/-- The mask with `N` digits equal to `1`. -/
def mask (s N : ℕ) : ℕ := (2 ^ (s * N) - 1) / (2 ^ s - 1)

theorem two_le_pow {s : ℕ} (hs : 1 ≤ s) : 2 ≤ 2 ^ s := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs

theorem mask_eq_sum {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    mask s N = ∑ j ∈ Finset.range N, (2 ^ s) ^ j := by
  rw [Nat.geomSum_eq (two_le_pow hs), mask, pow_mul]

theorem geom_dig {b : ℕ} (hb : 2 ≤ b) :
    ∀ N k : ℕ, k < N → (∑ j ∈ Finset.range N, b ^ j) / b ^ k % b = 1 := by
  have hbpos : 0 < b := by omega
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge k N with h | h
    · have e : b ^ N = b ^ k * (b * b ^ (N - k - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hbpos k), Nat.add_mul_mod_self_left]
      exact ih k h
    · have hk' : k = N := by omega
      subst hk'
      have hlt : ∑ j ∈ Finset.range k, b ^ j < b ^ k :=
        Nat.geomSum_lt hb (fun j hj => Finset.mem_range.mp hj)
      rw [Nat.add_div_right _ (pow_pos hbpos k), Nat.div_eq_of_lt hlt]
      exact Nat.mod_eq_of_lt (by omega)

theorem mask_dig {s N k : ℕ} (hs : 1 ≤ s) (hk : k < N) : dig s (mask s N) k = 1 := by
  rw [dig, mask_eq_sum hs, pow_mul]
  exact geom_dig (two_le_pow hs) N k hk

theorem mask_lt {s : ℕ} (hs : 1 ≤ s) (N : ℕ) : mask s N < 2 ^ (s * N) := by
  rw [mask_eq_sum hs, pow_mul]
  exact Nat.geomSum_lt (two_le_pow hs) (fun j hj => Finset.mem_range.mp hj)

/-- A valid spread row: below `2^(s*N)`, every digit `0` or `1`. -/
def Valid (s N R : ℕ) : Prop := R < 2 ^ (s * N) ∧ ∀ k, k < N → dig s R k ≤ 1

theorem valid_of_and_mask {s N R : ℕ} (hs : 1 ≤ s) (h : R &&& mask s N = R) : Valid s N R := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := Nat.and_le_right (n := R) (m := mask s N)
    rw [h] at this
    exact lt_of_le_of_lt this (mask_lt hs N)
  · have := dig_and s R (mask s N) k
    rw [h, mask_dig hs hk] at this
    rw [this]
    exact Nat.and_le_right

theorem xor_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  have := Nat.xor_lt_two_pow (n := 1) (x := a) (y := b) (by omega) (by omega)
  omega

/-- Flipping digit `i` of a valid row gives a valid row. -/
theorem valid_flip {s N R i : ℕ} (hs : 1 ≤ s) (hi : i < N) (hR : Valid s N R) :
    Valid s N (R ^^^ 2 ^ (s * i)) := by
  refine ⟨Nat.xor_lt_two_pow hR.1 ?_, fun k hk => ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_left hi (by omega))
  · rw [dig_xor, dig_pow hs]
    refine xor_le_one (hR.2 k hk) ?_
    split <;> omega

/-! ### 2. The digit sum modulo `2^s - 1`, and the dot product -/

/-- A number below `2^(s*n)` is congruent to the sum of its `n` digits modulo `2^s - 1`. -/
theorem digit_sum_modEq (s : ℕ) : ∀ n D : ℕ, D < 2 ^ (s * n) →
    D ≡ ∑ k ∈ Finset.range n, dig s D k [MOD 2 ^ s - 1] := by
  have hb : 0 < 2 ^ s := Nat.two_pow_pos _
  have h1 : 2 ^ s ≡ 1 [MOD 2 ^ s - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _)).symm
  intro n
  induction n with
  | zero =>
    intro D hD
    have : D = 0 := by simpa using hD
    subst this
    simp [Nat.ModEq]
  | succ n ih =>
    intro D hD
    have hq : D / 2 ^ s < 2 ^ (s * n) := by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc D < 2 ^ (s * (n + 1)) := hD
        _ = 2 ^ (s * n) * 2 ^ s := by rw [← pow_add, Nat.mul_succ]
    have e1 : ∀ k, dig s D (k + 1) = dig s (D / 2 ^ s) k := by
      intro k
      simp only [dig]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      congr 3
      ring
    have e0 : dig s D 0 = D % 2 ^ s := by simp [dig]
    rw [Finset.sum_range_succ']
    simp only [e1, e0]
    calc D = 2 ^ s * (D / 2 ^ s) + D % 2 ^ s := (Nat.div_add_mod D (2 ^ s)).symm
      _ ≡ 1 * (∑ k ∈ Finset.range n, dig s (D / 2 ^ s) k) + D % 2 ^ s [MOD 2 ^ s - 1] :=
          (h1.mul (ih _ hq)).add_right _
      _ = _ := by rw [one_mul]

/-- The relation the kernel checks on two spread rows (raw `Nat` functions, as the kernel sees them). -/
def PairOK (m h X Y : ℕ) : Prop := Nat.mod (Nat.xor X Y) m = h

theorem PairOK.symm {m h X Y : ℕ} (p : PairOK m h X Y) : PairOK m h Y X := by
  unfold PairOK at p ⊢
  have : Nat.xor Y X = Nat.xor X Y := Nat.xor_comm Y X
  rw [this]
  exact p

/-- If the check passes on two valid rows, they differ in exactly `h` entries. -/
theorem count_eq {s N h X Y : ℕ} (hX : Valid s N X) (hY : Valid s N Y)
    (hm : N < h + (2 ^ s - 1)) (hc : PairOK (2 ^ s - 1) h X Y) :
    ∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k) = h := by
  have hc' : (X ^^^ Y) % (2 ^ s - 1) = h := hc
  have hD : X ^^^ Y < 2 ^ (s * N) := Nat.xor_lt_two_pow hX.1 hY.1
  have hmod := digit_sum_modEq s N (X ^^^ Y) hD
  simp only [dig_xor] at hmod
  have hle : ∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k) ≤ N := by
    calc ∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k)
        ≤ ∑ _k ∈ Finset.range N, 1 :=
          Finset.sum_le_sum (fun k hk =>
            xor_le_one (hX.2 k (Finset.mem_range.mp hk)) (hY.2 k (Finset.mem_range.mp hk)))
      _ = N := by simp
  have hS : (∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k)) % (2 ^ s - 1) = h := by
    rw [← hc']
    exact hmod.symm
  have hdm := Nat.div_add_mod (∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k)) (2 ^ s - 1)
  rw [hS] at hdm
  rcases Nat.eq_zero_or_pos ((∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k)) / (2 ^ s - 1))
    with hq | hq
  · rw [hq] at hdm
    omega
  · have := Nat.le_mul_of_pos_right (2 ^ s - 1) hq
    omega

/-- Sign of a digit: `0 ↦ 1`, anything else `↦ -1`. -/
def sgn (d : ℕ) : ℤ := if d = 0 then 1 else -1

theorem sgn_mul_sgn {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    sgn a * sgn b = 1 - 2 * ((a ^^^ b : ℕ) : ℤ) := by
  interval_cases a <;> interval_cases b <;> simp [sgn]

theorem sgn_mul_self (a : ℕ) : sgn a * sgn a = 1 := by
  unfold sgn
  split <;> simp

/-- Dot product of two valid rows, from the number of differing entries. -/
theorem dot_eq {s N h X Y : ℕ} (hX : Valid s N X) (hY : Valid s N Y)
    (hcount : ∑ k ∈ Finset.range N, (dig s X k ^^^ dig s Y k) = h) :
    ∑ k ∈ Finset.range N, sgn (dig s X k) * sgn (dig s Y k) = (N : ℤ) - 2 * (h : ℤ) := by
  rw [Finset.sum_congr rfl (fun k hk =>
    sgn_mul_sgn (hX.2 k (Finset.mem_range.mp hk)) (hY.2 k (Finset.mem_range.mp hk)))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hcount]
  simp

/-! ### 3. The matrix of a list of spread rows -/

/-- The `±1` matrix read from a list of spread rows: entry `(i, k)` is `-1` iff digit `k` of row `i`
is not `0`. -/
def matOf (s N : ℕ) (L : List ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i k => sgn (dig s (L.getD i 0) k)

theorem matOf_pm (s N : ℕ) (L : List ℕ) (i k : Fin N) :
    matOf s N L i k = 1 ∨ matOf s N L i k = -1 := by
  unfold matOf sgn
  split <;> simp

/-- Pairwise checks on valid rows give `M Mᵀ = N I`. -/
theorem gram_matOf {s N : ℕ} {L : List ℕ} (hlen : L.length = N)
    (hpar : N = 1 ∨ N % 2 = 0) (hm : N < N / 2 + (2 ^ s - 1))
    (hvalid : ∀ R ∈ L, Valid s N R)
    (hpair : L.Pairwise (PairOK (2 ^ s - 1) (N / 2))) :
    matOf s N L * (matOf s N L)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, matOf]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => sgn (dig s (L.getD i 0) k) * sgn (dig s (L.getD j 0) k)) N]
  by_cases hij : i = j
  · subst hij
    simp [sgn_mul_self]
  · rw [ite_eq_right hij]
    have hi : (i : ℕ) < L.length := by rw [hlen]; exact i.2
    have hj : (j : ℕ) < L.length := by rw [hlen]; exact j.2
    have gi : L.getD i 0 = L[(i : ℕ)] := List.getD_eq_getElem _ _ hi
    have gj : L.getD j 0 = L[(j : ℕ)] := List.getD_eq_getElem _ _ hj
    have vi : Valid s N (L.getD i 0) := by rw [gi]; exact hvalid _ (List.getElem_mem hi)
    have vj : Valid s N (L.getD j 0) := by rw [gj]; exact hvalid _ (List.getElem_mem hj)
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have hp : PairOK (2 ^ s - 1) (N / 2) (L.getD i 0) (L.getD j 0) := by
      rw [gi, gj]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact List.pairwise_iff_getElem.mp hpair i j hi hj h
      · exact (List.pairwise_iff_getElem.mp hpair j i hj hi h).symm
    have hN2 : 2 ≤ N := by have := i.2; have := j.2; omega
    rw [dot_eq vi vj (count_eq vi vj hm hp)]
    rw [smul_zero]
    omega

/-- `HasOrder N` from the Gram identity. -/
theorem hasOrder_of_gram {s N : ℕ} {L : List ℕ} (hN : 1 ≤ N)
    (hg : matOf s N L * (matOf s N L)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)) :
    (matOf s N L).IsHadamard := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact isHadamard_of_pm _ (matOf_pm s N L) (by rw [Fintype.card_fin]; exact hg)

/-- Skew criterion: if `M` and `M - 2I` both have Gram matrix `N I`, then `M + Mᵀ = 2I`. -/
theorem skew_of_two_grams {N : ℕ} (M M' : Matrix (Fin N) (Fin N) ℤ)
    (h1 : M * Mᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))
    (h2 : M' * M'ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))
    (hrel : ∀ i k, M' i k = M i k - (if i = k then 2 else 0)) :
    M + Mᵀ = (2 : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e1 e2
  have key : ∀ k, M' i k * M' j k = M i k * M j k - (if i = k then 2 * M j k else 0)
      - (if j = k then 2 * M i k else 0) + (if i = k then (if j = k then 4 else 0) else 0) := by
    intro k
    rw [hrel i k, hrel j k]
    split_ifs <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at e2
  rw [e1] at e2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp at e2 ⊢
    linarith
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [ite_eq_right hij, ite_eq_right hji] at e2 ⊢
    linarith

/-- Entries of the matrix of the rows with the diagonal digit flipped. -/
theorem matOf_flip {s N : ℕ} {L L' : List ℕ} (hs : 1 ≤ s)
    (hflip : ∀ i, i < N → L'.getD i 0 = L.getD i 0 ^^^ 2 ^ (s * i))
    (hdiag : ∀ i, i < N → dig s (L.getD i 0) i = 0) (i k : Fin N) :
    matOf s N L' i k = matOf s N L i k - (if i = k then 2 else 0) := by
  unfold matOf
  rw [hflip i i.2, dig_xor, dig_pow hs]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, ite_eq_left rfl, hdiag i i.2]
    simp [sgn]
  · have : ¬ (k : ℕ) = (i : ℕ) := fun h => hik (Fin.ext h.symm)
    rw [ite_eq_right this, ite_eq_right hik]
    simp

/-! ### 4. The loops the kernel runs -/

/-- `r` if `c`, else `false`: one unfolding and one `Bool.rec` step in the kernel. -/
def andK (c r : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false r c

theorem andK_iff {c r : Bool} : andK c r = true ↔ c = true ∧ r = true := by
  cases c <;> simp [andK]

/-- `k v`, with `v` evaluated first: the case split forces its major premise `v + 1` to a literal and
hands the literal `v` to `k`. (`Nat.casesOn`, not `Nat.rec`: compiled code must not recurse on `v`.) -/
def force {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) (Nat.add v 1) (k 0) (fun n => k n)

theorem force_eq {α : Type} (v : ℕ) (k : ℕ → α) : force v k = k v := rfl

theorem nbeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- Every element of `l` passes `p` (`List.all` in recursor form). -/
def allK (p : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun R _ ih => andK (p R) ih) l

theorem allK_iff {p : ℕ → Bool} {l : List ℕ} : allK p l = true ↔ ∀ R ∈ l, p R = true := by
  induction l with
  | nil => simp [allK]
  | cons R rs ih =>
    show andK (p R) (allK p rs) = true ↔ _
    rw [andK_iff, ih]
    simp

/-- `l` has exactly `n` elements. (Not `List.length`: the kernel would evaluate `length l` by a recursion
as deep as the list; this walk is a loop.) -/
def lenIs : ℕ → List ℕ → Bool
  | 0, [] => true
  | n + 1, _ :: l => lenIs n l
  | _, _ => false

theorem lenIs_iff : ∀ {n : ℕ} {l : List ℕ}, lenIs n l = true ↔ l.length = n
  | 0, [] => by simp [lenIs]
  | 0, _ :: _ => by simp [lenIs]
  | _ + 1, [] => by simp [lenIs]
  | n + 1, _ :: l => by simp [lenIs, lenIs_iff (n := n) (l := l)]

/-- A list as its own right fold ("Church list"). The kernel caches the weak head normal form of each
cell, so walking the list again costs β-reductions and one projection per cell. -/
structure CL where
  run : (ℕ → Bool → Bool) → Bool

def toCL (l : List ℕ) : CL :=
  List.rec (motive := fun _ => CL) ⟨fun _ => true⟩ (fun Y _ ih => ⟨fun k => k Y (ih.run k)⟩) l

theorem toCL_run (l : List ℕ) (k : ℕ → Bool → Bool) : (toCL l).run k = l.foldr k true := by
  induction l with
  | nil => rfl
  | cons Y ys ih =>
    show k Y ((toCL ys).run k) = k Y (ys.foldr k true)
    rw [ih]

/-- Row `X` against every row of `l`. -/
def rowOK (m h X : ℕ) (l : List ℕ) : Bool :=
  (toCL l).run fun Y r =>
    Bool.rec (motive := fun _ => Bool) false r (Nat.beq (Nat.mod (Nat.xor X Y) m) h)

theorem rowOK_iff {m h X : ℕ} {l : List ℕ} :
    rowOK m h X l = true ↔ ∀ Y ∈ l, PairOK m h X Y := by
  unfold rowOK
  rw [toCL_run]
  induction l with
  | nil => simp
  | cons Y ys ih =>
    rw [List.foldr_cons]
    show andK (Nat.beq (Nat.mod (Nat.xor X Y) m) h) _ = true ↔ _
    rw [andK_iff, ih, nbeq_iff]
    simp [PairOK]

/-- The first `n` rows of `l`, each against all the rows after it. -/
def pairsOK (m h : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, X :: xs => andK (rowOK m h X xs) (pairsOK m h n xs)

theorem pairsOK_pairwise {m h : ℕ} : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n →
    pairsOK m h n l = true → l.Pairwise (PairOK m h) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact List.Pairwise.nil
  | succ n ih =>
    intro l hl hp
    cases l with
    | nil => exact List.Pairwise.nil
    | cons X xs =>
      have h' : andK (rowOK m h X xs) (pairsOK m h n xs) = true := hp
      rw [andK_iff, rowOK_iff] at h'
      exact List.pairwise_cons.mpr ⟨h'.1, ih xs (by simpa using hl) h'.2⟩

theorem pairsOK_append {m h : ℕ} : ∀ (n k : ℕ) (l : List ℕ), pairsOK m h n l = true →
    pairsOK m h k (l.drop n) = true → pairsOK m h (n + k) l = true := by
  intro n
  induction n with
  | zero => intro k l _ h2; simpa using h2
  | succ n ih =>
    intro k l h1 h2
    cases l with
    | nil =>
      have : n + 1 + k = (n + k) + 1 := by omega
      rw [this]
      rfl
    | cons X xs =>
      have h1' : andK (rowOK m h X xs) (pairsOK m h n xs) = true := h1
      rw [andK_iff] at h1'
      have : n + 1 + k = (n + k) + 1 := by omega
      rw [this]
      show andK (rowOK m h X xs) (pairsOK m h (n + k) xs) = true
      rw [andK_iff]
      exact ⟨h1'.1, ih k xs h1'.2 (by simpa using h2)⟩

/-! ### 5. Spreading the packed rows (not trusted: nothing is proved about it)

`spread` moves bit `k` of a packed row to bit `s * k`, in a few "multiply, then mask" stages.
One stage turns windows of `r * m` bits spaced `r * m * s` apart into windows of `m` bits spaced `m * s`
apart (`r = s - 1`): multiplying by `stageK` makes `r` shifted copies that do not overlap, the mask
`stageM` keeps the right piece of each. -/

/-- Multiplier of the stage with window size `m`: `c` copies, `m * (t - 1)` bits apart. -/
def stageK (t c m : ℕ) : ℕ := (2 ^ (c * m * (t - 1)) - 1) / (2 ^ (m * (t - 1)) - 1)

/-- Mask of the stage with window size `m`: `m` ones every `m * t` bits, `⌈N / m⌉` times. -/
def stageM (t N m : ℕ) : ℕ :=
  (2 ^ m - 1) * ((2 ^ (((N + m - 1) / m) * m * t) - 1) / (2 ^ (m * t) - 1))

/-- The stages, largest window first (fuel, current window size, accumulator). -/
def stages (t N r : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | f + 1, m, acc =>
    bif Nat.ble N (r * m) then
      (stageK t (min r ((N + m - 1) / m)) m, stageM t N m) :: acc
    else
      stages t N r f (r * m) ((stageK t (min r ((N + m - 1) / m)) m, stageM t N m) :: acc)

/-- One packed row through all the stages. -/
def spread (st : List (ℕ × ℕ)) (X : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun p _ ih x => ih (Nat.land (Nat.mul x p.1) p.2)) st X

/-- All the rows, each spread row forced to a literal. -/
def spreadAll (st : List (ℕ × ℕ)) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun X _ ih => force (spread st X) fun S => S :: ih) l

/-! ### 6. The checkers -/

/-- Field width: the smallest `s ≥ 3` with `⌈N / 2⌉ < 2^s - 1`. (The proofs use only `1 ≤ width N`; the
inequality is checked by `guardOK`, and `3 ≤ width N` is what the spread needs.) -/
def width (N : ℕ) : ℕ := max 3 (Nat.log2 ((N + 1) / 2 + 1) + 1)

theorem one_le_width (N : ℕ) : 1 ≤ width N := le_trans (by norm_num) (le_max_left _ _)

/-- The spread rows of a certificate. -/
def spreadRows (N : ℕ) (rows : List ℕ) : List ℕ :=
  spreadAll (stages (width N) N (width N - 1) N 1 []) rows

/-- Everything except the pair loop. -/
def guardOK (N : ℕ) (rows : List ℕ) : Bool :=
  Nat.ble 1 N && (Nat.beq N 1 || Nat.beq (N % 2) 0) &&
  Nat.ble (N + 1) (N / 2 + (2 ^ width N - 1)) &&
  lenIs N (spreadRows N rows) &&
  allK (fun X => Nat.beq (Nat.shiftRight X N) 0) rows &&
  force (mask (width N) N) fun M => allK (fun R => Nat.beq (Nat.land R M) R) (spreadRows N rows)

/-- The pair loop on rows `a, …, a + n - 1`, each against all the rows after it. -/
def chunkOK (N : ℕ) (rows : List ℕ) (a n : ℕ) : Bool :=
  force (2 ^ width N - 1) fun m => force (N / 2) fun h =>
    pairsOK m h n ((spreadRows N rows).drop a)

/-- **The checker.** `rows[i]` has bit `k` set iff entry `(i, k)` of the matrix is `-1`. -/
def fullCheck (N : ℕ) (rows : List ℕ) : Bool :=
  guardOK N rows && chunkOK N rows 0 N

theorem guardOK_spec {N : ℕ} {rows : List ℕ} (h : guardOK N rows = true) :
    1 ≤ N ∧ (N = 1 ∨ N % 2 = 0) ∧ N < N / 2 + (2 ^ width N - 1) ∧
      (spreadRows N rows).length = N ∧ ∀ R ∈ spreadRows N rows, Valid (width N) N R := by
  simp only [guardOK, force_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq_iff, Nat.ble_eq, lenIs_iff,
    allK_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun R hR => valid_of_and_mask (one_le_width N) (h6 R hR)⟩

theorem chunkOK_spec {N : ℕ} {rows : List ℕ} {a n : ℕ} (h : chunkOK N rows a n = true) :
    pairsOK (2 ^ width N - 1) (N / 2) n ((spreadRows N rows).drop a) = true := h

/-- Gluing two consecutive pieces of the pair loop. -/
theorem chunkOK_join {N : ℕ} {rows : List ℕ} {a n b k nk : ℕ}
    (h1 : chunkOK N rows a n = true) (h2 : chunkOK N rows b k = true)
    (hb : b = a + n) (hk : nk = n + k) : chunkOK N rows a nk = true := by
  subst hb hk
  have h2' := chunkOK_spec h2
  rw [← List.drop_drop] at h2'
  exact pairsOK_append n k _ (chunkOK_spec h1) h2'

theorem fullCheck_intro {N : ℕ} {rows : List ℕ} (hg : guardOK N rows = true)
    (hc : chunkOK N rows 0 N = true) : fullCheck N rows = true := by
  simp [fullCheck, hg, hc]

/-- What a successful check gives: the facts of the guard and the Gram identity. -/
theorem fullCheck_gram {N : ℕ} {rows : List ℕ} (h : fullCheck N rows = true) :
    1 ≤ N ∧ (N = 1 ∨ N % 2 = 0) ∧ N < N / 2 + (2 ^ width N - 1) ∧
      (spreadRows N rows).length = N ∧ (∀ R ∈ spreadRows N rows, Valid (width N) N R) ∧
      matOf (width N) N (spreadRows N rows) * (matOf (width N) N (spreadRows N rows))ᵀ =
        (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  simp only [fullCheck, Bool.and_eq_true] at h
  obtain ⟨h1, hpar, hm, hlen, hvalid⟩ := guardOK_spec h.1
  have hp := pairsOK_pairwise N _ (by simp [hlen]) (chunkOK_spec h.2)
  rw [List.drop_zero] at hp
  exact ⟨h1, hpar, hm, hlen, hvalid, gram_matOf hlen hpar hm hvalid hp⟩

/-- **Soundness.** A successful check gives a Hadamard matrix of order `N`. -/
theorem fullCheck_sound (N : ℕ) (rows : List ℕ) (h : fullCheck N rows = true) : HasOrder N := by
  obtain ⟨h1, -, -, -, -, hg⟩ := fullCheck_gram h
  exact ⟨_, hasOrder_of_gram h1 hg⟩

/-! ### 7. The skew checker -/

/-- Row `i` with digit `i` flipped (`E` is the one-hot number of the current row). -/
def flipDiag (b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | E, R :: rs => force (Nat.xor R E) fun R' => R' :: flipDiag b (Nat.mul E b) rs

/-- Digit `i` of row `i` is `0` (the diagonal entry is `+1`). -/
def diagOK (b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | E, R :: rs => andK (Nat.beq (Nat.land R E) 0) (diagOK b (Nat.mul E b) rs)

theorem flipDiag_getD (b : ℕ) : ∀ (l : List ℕ) (E i : ℕ), i < l.length →
    (flipDiag b E l).getD i 0 = l.getD i 0 ^^^ (E * b ^ i) := by
  intro l
  induction l with
  | nil => intro E i hi; simp at hi
  | cons R rs ih =>
    intro E i hi
    have e : flipDiag b E (R :: rs) = (R ^^^ E) :: flipDiag b (E * b) rs := rfl
    rw [e]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [ih (E * b) i (by simpa using hi), pow_succ]
      congr 1
      ring

theorem flipDiag_length (b : ℕ) : ∀ (l : List ℕ) (E : ℕ), (flipDiag b E l).length = l.length := by
  intro l
  induction l with
  | nil => intro E; rfl
  | cons R rs ih =>
    intro E
    have e : flipDiag b E (R :: rs) = (R ^^^ E) :: flipDiag b (E * b) rs := rfl
    rw [e, List.length_cons, List.length_cons, ih]

theorem diagOK_spec (b : ℕ) : ∀ (l : List ℕ) (E : ℕ), diagOK b E l = true →
    ∀ i, i < l.length → l.getD i 0 &&& (E * b ^ i) = 0 := by
  intro l
  induction l with
  | nil => intro E _ i hi; simp at hi
  | cons R rs ih =>
    intro E h i hi
    have h' : andK (Nat.beq (Nat.land R E) 0) (diagOK b (E * b) rs) = true := h
    rw [andK_iff, nbeq_iff] at h'
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      simp only [List.getD_cons_succ]
      have := ih (E * b) h'.2 i (by simpa using hi)
      have e : E * b ^ (i + 1) = E * b * b ^ i := by ring
      rw [e]
      exact this

/-- The spread rows with the diagonal entry flipped. -/
def skewRows (N : ℕ) (rows : List ℕ) : List ℕ :=
  force (2 ^ width N) fun b => flipDiag b 1 (spreadRows N rows)

/-- The diagonal of the matrix is `+1`. -/
def skewGuardOK (N : ℕ) (rows : List ℕ) : Bool :=
  force (2 ^ width N) fun b => diagOK b 1 (spreadRows N rows)

/-- The pair loop on the flipped rows `a, …, a + n - 1`. -/
def skewChunkOK (N : ℕ) (rows : List ℕ) (a n : ℕ) : Bool :=
  force (2 ^ width N - 1) fun m => force (N / 2) fun h =>
    pairsOK m h n ((skewRows N rows).drop a)

/-- **The skew checker.** Same encoding as `fullCheck`. -/
def fullSkewCheck (N : ℕ) (rows : List ℕ) : Bool :=
  fullCheck N rows && skewGuardOK N rows && skewChunkOK N rows 0 N

theorem skewChunkOK_spec {N : ℕ} {rows : List ℕ} {a n : ℕ} (h : skewChunkOK N rows a n = true) :
    pairsOK (2 ^ width N - 1) (N / 2) n ((skewRows N rows).drop a) = true := h

/-- Gluing two consecutive pieces of the skew pair loop. -/
theorem skewChunkOK_join {N : ℕ} {rows : List ℕ} {a n b k nk : ℕ}
    (h1 : skewChunkOK N rows a n = true) (h2 : skewChunkOK N rows b k = true)
    (hb : b = a + n) (hk : nk = n + k) : skewChunkOK N rows a nk = true := by
  subst hb hk
  have h2' := skewChunkOK_spec h2
  rw [← List.drop_drop] at h2'
  exact pairsOK_append n k _ (skewChunkOK_spec h1) h2'

theorem fullSkewCheck_intro {N : ℕ} {rows : List ℕ} (hf : fullCheck N rows = true)
    (hg : skewGuardOK N rows = true) (hc : skewChunkOK N rows 0 N = true) :
    fullSkewCheck N rows = true := by
  simp [fullSkewCheck, hf, hg, hc]

/-- **Soundness, skew.** A successful check gives a skew Hadamard matrix of order `N`. -/
theorem fullSkewCheck_sound (N : ℕ) (rows : List ℕ) (h : fullSkewCheck N rows = true) :
    HasSkewOrder N := by
  simp only [fullSkewCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hf, hd⟩, hc⟩ := h
  obtain ⟨h1, hpar, hm, hlen, hvalid, hg⟩ := fullCheck_gram hf
  have hs := one_le_width N
  have hpw : ∀ i : ℕ, (2 ^ width N) ^ i = 2 ^ (width N * i) := fun i => (pow_mul 2 (width N) i).symm
  -- the flipped rows
  have hflip : ∀ i, i < N → (skewRows N rows).getD i 0 =
      (spreadRows N rows).getD i 0 ^^^ 2 ^ (width N * i) := by
    intro i hi
    have := flipDiag_getD (2 ^ width N) (spreadRows N rows) 1 i (by rw [hlen]; exact hi)
    rw [one_mul, hpw] at this
    exact this
  have hlen' : (skewRows N rows).length = N := by
    have := flipDiag_length (2 ^ width N) (spreadRows N rows) 1
    rw [hlen] at this
    exact this
  -- the diagonal digits are 0
  have hdiag : ∀ i, i < N → dig (width N) ((spreadRows N rows).getD i 0) i = 0 := by
    intro i hi
    have hi' : i < (spreadRows N rows).length := by rw [hlen]; exact hi
    have h0 := diagOK_spec (2 ^ width N) (spreadRows N rows) 1 hd i hi'
    rw [one_mul, hpw] at h0
    have hv : Valid (width N) N ((spreadRows N rows).getD i 0) := by
      rw [List.getD_eq_getElem _ _ hi']
      exact hvalid _ (List.getElem_mem hi')
    have hda := dig_and (width N) ((spreadRows N rows).getD i 0) (2 ^ (width N * i)) i
    rw [h0, dig_pow hs, ite_eq_left rfl, Nat.and_one_is_mod] at hda
    have hle := hv.2 i hi
    have hz : dig (width N) 0 i = 0 := by simp [dig]
    rw [hz] at hda
    omega
  -- the flipped rows are valid
  have hvalid' : ∀ R ∈ skewRows N rows, Valid (width N) N R := by
    intro R hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
    have hiN : i < N := by rw [← hlen']; exact hi
    have hi' : i < (spreadRows N rows).length := by rw [hlen]; exact hiN
    rw [← List.getD_eq_getElem _ 0 hi, hflip i hiN]
    refine valid_flip hs hiN ?_
    rw [List.getD_eq_getElem _ _ hi']
    exact hvalid _ (List.getElem_mem hi')
  have hp' := pairsOK_pairwise N _ (by simp [hlen']) (skewChunkOK_spec hc)
  rw [List.drop_zero] at hp'
  have hg' := gram_matOf hlen' hpar hm hvalid' hp'
  exact ⟨_, hasOrder_of_gram h1 hg,
    skew_of_two_grams _ _ hg hg' (matOf_flip hs hflip hdiag)⟩

/-! ### 8. Examples and negative controls

Orders 4, 12, 20 are the Paley matrices for `q = 3, 11, 19` (skew).


-/

/-- Orders 1 and 2, and the Sylvester matrix of order 4. -/
example : fullCheck 1 [0] = true := by decide +kernel
example : fullCheck 2 [0, 2] = true := by decide +kernel
example : fullCheck 4 [0, 10, 12, 6] = true := by decide +kernel

/-- Order 12. -/
example : fullCheck 12 [0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = true := by
  decide +kernel

/-- Order 20. -/
example : fullCheck 20 [0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821,
    275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877] = true := by
  decide +kernel

/-- Order 12 again, in pieces as the large certificates do: guard, rows 0 to 4, rows 5 to 11. -/
example : fullCheck 12 [0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = true :=
  fullCheck_intro (by decide +kernel)
    (chunkOK_join (n := 5) (b := 5) (k := 7) (by decide +kernel) (by decide +kernel) rfl rfl)

/-- The skew checker accepts orders 4, 12 and 20. -/
example : fullSkewCheck 4 [0, 9, 3, 5] = true := by decide +kernel
example : fullSkewCheck 12 [0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = true := by
  decide +kernel
example : fullSkewCheck 20 [0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821,
    275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877] = true := by
  decide +kernel

/-- Negative control, pair loop: entry (3, 7) of the order-12 matrix flipped (3621 becomes 3749). -/
example : fullCheck 12 [0, 2953, 1811, 3749, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = false := by
  decide +kernel

/-- Negative control, row count: three rows for order 4 (the pair loop alone accepts them). -/
example : fullCheck 4 [0, 10, 12] = false := by decide +kernel

/-- Negative control, stray bit: bit 4 set in row 0 of the order-4 matrix. The spread drops the bit, so the
decoded matrix is the same and only the guard on the packed rows rejects. -/
example : fullCheck 4 [16, 10, 12, 6] = false := by decide +kernel

/-- Negative control, parity: five rows that differ pairwise in `2 = 5 / 2` entries (the pair loop alone
accepts them; the dot products are `1`). -/
example : fullCheck 5 [0, 3, 5, 9, 17] = false := by decide +kernel

/-- Negative control, order 0. -/
example : fullCheck 0 [] = false := by decide +kernel

/-- Negative control, skew, diagonal: row 0 of the order-12 matrix negated. Still Hadamard, and the second
pair loop still passes; only the diagonal guard rejects. -/
example : fullCheck 12 [4095, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = true := by
  decide +kernel
example : fullSkewCheck 12 [4095, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477] = false := by
  decide +kernel

/-- Negative control, skew, second pair loop: a Hadamard matrix of order 4 with diagonal `+1` that is not
skew (entries (0, 3) and (3, 0) are both `+1`). -/
example : fullCheck 4 [0, 5, 3, 6] = true := by decide +kernel
example : fullSkewCheck 4 [0, 5, 3, 6] = false := by decide +kernel

/-- Negative control, skew: the Sylvester matrix of order 4 (symmetric). -/
example : fullSkewCheck 4 [0, 10, 12, 6] = false := by decide +kernel

end T3
end HC
