/-
Full binary packets of width 4, as explicit data checked by the kernel.

A full packet of width 4 and length `l` is a 4 x 4 matrix `V(T)` of polynomials with `l` coefficients each, all of
them `+1` or `-1`, such that `V(T) V(1/T)^T = 4 l I`. In this library this is `Sub.KLen 2 l` (file
`HC/Sub/Witness.lean`): for every `N >= 1` with `l <= N` there is such a matrix over `ℤ[ZMod N]`, supported on
`{0, ..., l - 1}`. It is not the sparse packet `Packet.PLen` of `KolpakovDefs.lean`.

Source. The existence of such objects at lengths 3, 5, 7, 11 and 13 is published: Gu, Zhou, Adhikary, Feng, Fan,
"Asymptotically optimal Golay-ZCZ sequence sets with flexible length", arXiv:2112.08678v1, Table III, p. 22
(computer search). The particular arrays below come from a small computer search of our own; they are not copied from
that table. This file holds data; nothing is called new, at any length, including length 9.

The theorems `klen_width4_*` are existence statements: they say that a full packet of that length exists, and do not
name an array. The arrays are named in `full3` to `full11` (`full3`, `full4`, `full5`, `full6`, `full7`, `full9`,
`full11`), which state the finite condition `Full` for `data3` to `data11`.

The Hadamard matrices obtained at the end have orders 12 to 44. All of these orders have long been known; the point of
the file is the packets, not the orders.
-/
import HC.Attack.Packet.Kolpakov

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Packet
namespace Width4

open Asym HC.Sub

/-! ### The finite condition -/

/-- The finite condition on integer coefficient matrices `V 0, ..., V (l - 1)` (written as plain functions, so that
it can be decided): every entry is `±1`, and for every
shift the sum of the row correlations is `4 l` on the diagonal at shift `0` and `0` otherwise. The shift is written
`e = s + (l - 1) - t`, so that `e` runs over `0, ..., 2 l - 2` and `e = l - 1` is shift `0`. -/
def Full (l : ℕ) (V : ℕ → Fin 4 → Fin 4 → ℤ) : Prop :=
  (∀ s ∈ Finset.range l, ∀ i j : Fin 4, V s i j = 1 ∨ V s i j = -1) ∧
    ∀ e ∈ Finset.range (2 * l - 1), ∀ i j : Fin 4,
      (∑ s ∈ Finset.range l, ∑ t ∈ Finset.range l,
          if s + (l - 1) - t = e then ∑ k : Fin 4, V s i k * V t j k else 0)
        = if e = l - 1 ∧ i = j then ((4 * l : ℕ) : ℤ) else 0

instance (l : ℕ) (V : ℕ → Fin 4 → Fin 4 → ℤ) : Decidable (Full l V) := by  -- decidability only
  unfold Full; infer_instance

/-- The Gram identity of the polynomial matrix, from the finite condition. -/
theorem Full.gram {l : ℕ} {V : ℕ → Fin 4 → Fin 4 → ℤ} (h : Full l V) (hl : 0 < l) (N : ℕ) :
    poly N l (fun s => Matrix.of (V s)) * dag (poly N l fun s => Matrix.of (V s))
      = ((4 * l : ℕ) : A N) • (1 : Matrix (Fin 4) (Fin 4) (A N)) := by
  ext i j : 1
  set P : Matrix (Fin 4) (Fin 4) (A N) := poly N l fun s => Matrix.of (V s) with hP
  have hPa : ∀ a b : Fin 4, P a b = ∑ s ∈ Finset.range l, mono (s : ZMod N) * ((V s a b : ℤ) : A N) :=
    fun a b => poly_apply _ a b
  set g : ℕ → A N := fun e => mono ((e : ZMod N) - ((l - 1 : ℕ) : ZMod N)) with hg
  set c : ℕ → ℕ → ℤ := fun s t => ∑ k : Fin 4, V s i k * V t j k with hc
  have h1 : (P * dag P) i j
      = ∑ s ∈ Finset.range l, ∑ t ∈ Finset.range l, g (s + (l - 1) - t) * (c s t : A N) := by
    have inner : ∀ k : Fin 4, P i k * dag P k j
        = ∑ s ∈ Finset.range l, ∑ t ∈ Finset.range l,
            g (s + (l - 1) - t) * ((V s i k * V t j k : ℤ) : A N) := by
      intro k
      rw [dag_apply, hPa, hPa, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      have e1 : g (s + (l - 1) - t) = mono (s : ZMod N) * mono (-(t : ZMod N)) := by
        simp only [hg]
        rw [← mono_add, Nat.cast_sub (by omega : t ≤ s + (l - 1)), Nat.cast_add]
        congr 1
        ring
      rw [map_mul, inv_mono, inv_intCast, e1, Int.cast_mul]
      ring
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => inner k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← Int.cast_sum]
  have h2 : (∑ s ∈ Finset.range l, ∑ t ∈ Finset.range l, g (s + (l - 1) - t) * (c s t : A N))
      = ∑ e ∈ Finset.range (2 * l - 1), g e *
          ((∑ s ∈ Finset.range l, ∑ t ∈ Finset.range l,
              if s + (l - 1) - t = e then c s t else 0 : ℤ) : A N) := by
    simp only [Int.cast_sum, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hs := Finset.mem_range.1 hs
    rw [Finset.sum_eq_single (s + (l - 1) - t)]
    · rw [ite_eq_left rfl]
    · intro e _ hne
      rw [ite_eq_right (Ne.symm hne), Int.cast_zero, mul_zero]
    · exact fun hn => absurd (Finset.mem_range.2 (by omega)) hn
  rw [h1, h2, Finset.sum_eq_single (l - 1)]
  · rw [h.2 (l - 1) (Finset.mem_range.2 (by omega)) i j]
    have g0 : g (l - 1) = 1 := by simp only [hg, sub_self, mono_zero]
    rw [g0, one_mul, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · rw [ite_eq_left ⟨rfl, hij⟩, ite_eq_left hij, Int.cast_natCast, smul_eq_mul, mul_one]
    · rw [ite_eq_right fun h => hij h.2, ite_eq_right hij, Int.cast_zero, smul_zero]
  · intro e he hne
    rw [h.2 e he i j, ite_eq_right fun h => hne h.1, Int.cast_zero, mul_zero]
  · exact fun hn => absurd (Finset.mem_range.2 (by omega)) hn

/-- The finite condition gives a member of the family `Sub.KLen` at width exponent `2`. -/
theorem Full.klen {l : ℕ} {V : ℕ → Fin 4 → Fin 4 → ℤ} (h : Full l V) (hl : 0 < l) : KLen 2 l := by
  intro N _ hN
  refine ⟨Fin 4, inferInstance, inferInstance, poly N l (fun s => Matrix.of (V s)), Fintype.card_fin 4,
    fun p q => sig_poly hN fun s hs => h.1 s (Finset.mem_range.2 hs) p q, ?_⟩
  rw [Fintype.card_fin]
  exact h.gram hl N

/-! ### The data -/

/-- The coefficient matrices of an array written as rows of lists. A missing entry is read as `0`, which the
condition `Full` rejects. -/
def coeffs (P : List (List (List ℤ))) (s : ℕ) (i k : Fin 4) : ℤ :=
  ((P.getD i.val []).getD k.val []).getD s 0

/-- Length 3, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data3 : List (List (List ℤ)) :=
  [ [[1, 1, 1],
    [1, -1, 1],
    [1, 1, -1],
    [1, 1, -1]],
    [[1, -1, -1],
    [1, -1, -1],
    [1, 1, 1],
    [1, -1, 1]],
    [[1, -1, 1],
    [-1, -1, -1],
    [-1, -1, 1],
    [1, 1, -1]],
    [[1, -1, -1],
    [-1, 1, 1],
    [-1, 1, -1],
    [1, 1, 1]]]

/-- Length 4, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data4 : List (List (List ℤ)) :=
  [ [[1, 1, 1, 1],
    [1, -1, -1, 1],
    [1, -1, 1, -1],
    [1, 1, -1, -1]],
    [[1, -1, 1, -1],
    [1, 1, -1, -1],
    [1, 1, 1, 1],
    [1, -1, -1, 1]],
    [[1, -1, -1, 1],
    [-1, -1, -1, -1],
    [-1, -1, 1, 1],
    [1, -1, 1, -1]],
    [[1, 1, -1, -1],
    [-1, 1, -1, 1],
    [-1, 1, 1, -1],
    [1, 1, 1, 1]]]

/-- Length 5, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data5 : List (List (List ℤ)) :=
  [ [[1, -1, 1, 1, 1],
    [1, -1, 1, 1, 1],
    [1, -1, 1, 1, -1],
    [1, 1, 1, -1, -1]],
    [[1, -1, 1, 1, 1],
    [-1, 1, -1, -1, -1],
    [-1, -1, 1, 1, 1],
    [1, -1, -1, 1, -1]],
    [[1, -1, -1, 1, -1],
    [1, 1, -1, -1, -1],
    [1, 1, 1, -1, 1],
    [1, 1, 1, -1, 1]],
    [[1, 1, 1, -1, -1],
    [-1, 1, -1, -1, 1],
    [-1, -1, -1, 1, -1],
    [1, 1, 1, -1, 1]]]

/-- Length 6, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data6 : List (List (List ℤ)) :=
  [ [[1, -1, 1, 1, 1, 1],
    [1, -1, -1, 1, 1, 1],
    [1, 1, 1, -1, 1, -1],
    [1, 1, -1, -1, 1, -1]],
    [[1, 1, -1, -1, 1, -1],
    [-1, -1, -1, 1, -1, 1],
    [1, -1, -1, 1, 1, 1],
    [-1, 1, -1, -1, -1, -1]],
    [[1, -1, 1, -1, -1, -1],
    [1, -1, 1, 1, -1, -1],
    [1, 1, 1, 1, -1, 1],
    [1, 1, 1, -1, -1, 1]],
    [[1, 1, 1, -1, -1, 1],
    [-1, -1, -1, -1, 1, -1],
    [1, -1, 1, 1, -1, -1],
    [-1, 1, -1, 1, 1, 1]]]

/-- Length 7, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data7 : List (List (List ℤ)) :=
  [ [[1, -1, 1, 1, 1, 1, 1],
    [1, -1, -1, 1, -1, 1, 1],
    [1, 1, -1, -1, -1, 1, -1],
    [1, 1, -1, -1, -1, 1, -1]],
    [[1, -1, 1, 1, 1, -1, -1],
    [-1, 1, -1, -1, -1, 1, 1],
    [1, -1, 1, 1, 1, 1, 1],
    [-1, 1, 1, -1, 1, -1, -1]],
    [[1, -1, 1, 1, 1, -1, -1],
    [1, -1, 1, 1, 1, -1, -1],
    [1, 1, -1, 1, -1, -1, 1],
    [1, 1, 1, 1, 1, -1, 1]],
    [[1, 1, -1, 1, -1, -1, 1],
    [-1, -1, -1, -1, -1, 1, -1],
    [1, 1, -1, -1, -1, 1, -1],
    [-1, -1, 1, 1, 1, -1, 1]]]

/-- Length 9, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data9 : List (List (List ℤ)) :=
  [ [[1, -1, -1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, -1, -1, 1, -1, 1, 1],
    [1, -1, 1, -1, -1, 1, 1, -1, -1],
    [1, 1, -1, 1, -1, 1, -1, -1, -1]],
    [[1, -1, 1, -1, 1, 1, 1, -1, -1],
    [1, 1, -1, 1, 1, 1, -1, -1, -1],
    [1, -1, -1, 1, -1, 1, 1, 1, 1],
    [1, 1, 1, -1, 1, 1, -1, 1, 1]],
    [[1, -1, -1, -1, 1, -1, -1, 1, -1],
    [1, 1, 1, 1, 1, -1, 1, 1, -1],
    [1, -1, 1, 1, 1, -1, -1, -1, 1],
    [1, 1, -1, -1, -1, -1, 1, -1, 1]],
    [[1, -1, 1, 1, -1, -1, -1, -1, 1],
    [1, 1, -1, -1, 1, -1, 1, -1, 1],
    [1, -1, -1, -1, -1, -1, -1, 1, -1],
    [1, 1, 1, 1, -1, -1, 1, 1, -1]]]

/-- Length 11, one row of the matrix per line, one list per polynomial, constant coefficient first. -/
def data11 : List (List (List ℤ)) :=
  [ [[1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1],
    [1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1],
    [1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1],
    [1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1]],
    [[1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
    [-1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1],
    [1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1]],
    [[1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
    [1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
    [1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1]],
    [[1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1],
    [-1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1],
    [1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1],
    [-1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1]]]

/-! ### The kernel computations -/

/-- The array of length 3 satisfies the finite condition (kernel computation). -/
theorem full3 : Full 3 (coeffs data3) := by decide

/-- The array of length 4 satisfies the finite condition (kernel computation). -/
theorem full4 : Full 4 (coeffs data4) := by decide

/-- The array of length 5 satisfies the finite condition (kernel computation). -/
theorem full5 : Full 5 (coeffs data5) := by decide

/-- The array of length 6 satisfies the finite condition (kernel computation). -/
theorem full6 : Full 6 (coeffs data6) := by decide

/-- The array of length 7 satisfies the finite condition (kernel computation). -/
theorem full7 : Full 7 (coeffs data7) := by decide

/-- The array of length 9 satisfies the finite condition (kernel computation). -/
theorem full9 : Full 9 (coeffs data9) := by decide

/-- The array of length 11 satisfies the finite condition (kernel computation). -/
theorem full11 : Full 11 (coeffs data11) := by decide

/-! ### Full packets of width 4 -/

/-- There is a full packet of width 4 and length 3. -/
theorem klen_width4_3 : KLen 2 3 := full3.klen (by norm_num)

/-- There is a full packet of width 4 and length 4. -/
theorem klen_width4_4 : KLen 2 4 := full4.klen (by norm_num)

/-- There is a full packet of width 4 and length 5. -/
theorem klen_width4_5 : KLen 2 5 := full5.klen (by norm_num)

/-- There is a full packet of width 4 and length 6. -/
theorem klen_width4_6 : KLen 2 6 := full6.klen (by norm_num)

/-- There is a full packet of width 4 and length 7. -/
theorem klen_width4_7 : KLen 2 7 := full7.klen (by norm_num)

/-- There is a full packet of width 4 and length 9. -/
theorem klen_width4_9 : KLen 2 9 := full9.klen (by norm_num)

/-- There is a full packet of width 4 and length 11. -/
theorem klen_width4_11 : KLen 2 11 := full11.klen (by norm_num)

/-! ### The Hadamard matrices (all these orders were long known) -/

theorem hasOrder_12 : HasOrder 12 := hasOrder_of_klen klen_width4_3 (by norm_num)

theorem hasOrder_16 : HasOrder 16 := hasOrder_of_klen klen_width4_4 (by norm_num)

theorem hasOrder_20 : HasOrder 20 := hasOrder_of_klen klen_width4_5 (by norm_num)

theorem hasOrder_24 : HasOrder 24 := hasOrder_of_klen klen_width4_6 (by norm_num)

theorem hasOrder_28 : HasOrder 28 := hasOrder_of_klen klen_width4_7 (by norm_num)

theorem hasOrder_36 : HasOrder 36 := hasOrder_of_klen klen_width4_9 (by norm_num)

theorem hasOrder_44 : HasOrder 44 := hasOrder_of_klen klen_width4_11 (by norm_num)

end Width4
end Packet
end HC
