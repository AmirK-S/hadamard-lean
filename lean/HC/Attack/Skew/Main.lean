/-
From witnesses to stages, and the headline bound (`Cover.packet`, `hasSkewOrder_of_list`,
`HC.hasSkewOrder_of_sqrt_log`).
Source of the idea: H. Verma, arXiv:2612.27940 (stages) and J. Kline (packets).

-/
import HC.Attack.Skew.Defs
import HC.Attack.Skew.Base
import HC.Attack.Skew.Stage
import HC.Attack.Skew.Count
import HC.T3.Doubling

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open Matrix

namespace HC
namespace Skew

open Asym (A Sig inv dag arc mono)

/-! ### Positions -/

/-- The positions `1, ..., m + l` are `1, ..., m` and the arc `[0, l)` shifted by `m + 1`. -/
theorem pos_add (v m l : ℕ) :
    pos v (m + l) = pos v m ∪ (arc l).image (((m + 1 : ℕ) : ZMod v) + ·) := by
  ext g
  simp only [pos, arc, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i ≤ m
    · exact Or.inl ⟨i, ⟨hi.1, h⟩, rfl⟩
    · refine Or.inr ⟨i - (m + 1), by omega, ?_⟩
      rw [← Nat.cast_add]
      congr 1
      omega
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨m + 1 + i, by omega, Nat.cast_add _ _⟩

/-- No wrap-around: the two parts of `pos_add` are disjoint when `m + l < v`. -/
theorem disjoint_pos_shift {v m l : ℕ} (h : m + l < v) :
    Disjoint (pos v m) ((arc l).image (((m + 1 : ℕ) : ZMod v) + ·)) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  simp only [pos, arc, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
    exists_exists_and_eq_and] at hg1 hg2
  obtain ⟨i, hi, rfl⟩ := hg1
  obtain ⟨j, hj, hij⟩ := hg2
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hij
  omega

/-! ### Lemma R -/

/-- **Lemma R, one piece.** A sign element on the arc `[0, l)` is placed on the next `l` positions. -/
theorem Stage.piece {B : Base} {v d m l : ℕ} {s x : A v} (h : Stage B v d (pos v m) s)
    (hx : Sig (arc l) x) (hml : m + l < v) :
    Stage B v (d + 1) (pos v (m + l)) (s + x * inv x) := by
  have h1 := h.step (hx.mono_mul ((m + 1 : ℕ) : ZMod v)) (disjoint_pos_shift hml)
  have h2 : mono ((m + 1 : ℕ) : ZMod v) * x * inv (mono ((m + 1 : ℕ) : ZMod v) * x) = x * inv x := by
    rw [map_mul]
    linear_combination (x * inv x) * Asym.mono_mul_inv_mono ((m + 1 : ℕ) : ZMod v)
  rwa [h2, ← pos_add] at h1

/-- **Lemma R, several pieces** of the same length, one after the other. -/
theorem Stage.pieces {B : Base} {v d m l : ℕ} {s : A v} (h : Stage B v d (pos v m) s) :
    ∀ (k : ℕ) (x : Fin k → A v), (∀ j, Sig (arc l) (x j)) → m + k * l < v →
      Stage B v (d + k) (pos v (m + k * l)) (s + ∑ j, x j * inv (x j)) := by
  intro k
  induction k with
  | zero => intro x _ _; simpa using h
  | succ k ih =>
    intro x hx hk
    have e : m + (k + 1) * l = m + k * l + l := by ring
    rw [e] at hk ⊢
    have h1 := (ih (fun j => x j.castSucc) (fun j => hx _) (by omega)).piece (hx (Fin.last k)) hk
    rwa [add_assoc s, ← Fin.sum_univ_castSucc (fun j => x j * inv (x j))] at h1

/-- The first `m` of the `a` positions are covered, with `d` factors `16`. -/
def Cover (a d m : ℕ) : Prop :=
  Stage base (2 * a + 1) d (pos (2 * a + 1) m) ((m : ℕ) : A (2 * a + 1))

theorem cover_zero (a : ℕ) : Cover a 0 0 := by
  unfold Cover
  rw [pos_zero, Nat.cast_zero]
  exact stage_zero base (2 * a + 1)

/-- **Lemma R, one packet.** The first row of a witness of width `2 ^ e` and length `l` covers `2 ^ e * l`
more positions with `2 ^ e` more factors `16`. -/
theorem Cover.packet {a d m e l : ℕ} (h : Cover a d m) (hK : Sub.KLen e l) (hm : m + 2 ^ e * l ≤ a) :
    Cover a (d + 2 ^ e) (m + 2 ^ e * l) := by
  have hl : l ≤ 2 ^ e * l := Nat.le_mul_of_pos_left l (by positivity)
  obtain ⟨X, hS, hG⟩ := hK.exists_on (Fin (2 ^ e)) (Fintype.card_fin _) (2 * a + 1) (by omega)
  have hpos : 0 < 2 ^ e := by positivity
  have h1 := Stage.pieces h (2 ^ e) (fun j => X ⟨0, hpos⟩ j) (fun j => hS _ j) (by omega)
  have h2 : ∑ j, X ⟨0, hpos⟩ j * inv (X ⟨0, hpos⟩ j) = ((2 ^ e * l : ℕ) : A (2 * a + 1)) := by
    have h3 := congrFun (congrFun hG ⟨0, hpos⟩) ⟨0, hpos⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fintype.card_fin] at h3
    exact h3
  rw [h2, ← Nat.cast_add] at h1
  exact h1

/-! ### Theorem L -/

/-- A list of packets, one after the other. -/
theorem Cover.list {a : ℕ} : ∀ (L : List (ℕ × ℕ)) {d m : ℕ}, Cover a d m →
    (∀ p ∈ L, Sub.KLen p.1 p.2) → m + (L.map fun p => 2 ^ p.1 * p.2).sum ≤ a →
    Cover a (d + (L.map fun p => 2 ^ p.1).sum) (m + (L.map fun p => 2 ^ p.1 * p.2).sum) := by
  intro L
  induction L with
  | nil => intro d m h _ _; simpa using h
  | cons p L ih =>
    intro d m h hL hm
    simp only [List.map_cons, List.sum_cons, ← add_assoc] at hm ⊢
    exact ih (h.packet (hL p List.mem_cons_self) (by omega))
      (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hm

/-- **Theorem L.** If `a = ∑ 2 ^ e_j * l_j` with a witness of width `2 ^ e_j` and length `l_j` for each `j`,
there is a skew Hadamard matrix of order `2 ^ t * (2 a + 1)` for every `t ≥ 4 ∑ 2 ^ e_j`. -/
theorem hasSkewOrder_of_list {a t : ℕ} (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, Sub.KLen p.1 p.2)
    (ha : (L.map fun p => 2 ^ p.1 * p.2).sum = a) (ht : 4 * (L.map fun p => 2 ^ p.1).sum ≤ t) :
    HasSkewOrder (2 ^ t * (2 * a + 1)) := by
  have h := Cover.list L (cover_zero a) hL (by omega)
  rw [zero_add, zero_add, ha] at h
  have h1 := (Stage.hasSkewOrder h).two_pow_mul (t - 4 * (L.map fun p => 2 ^ p.1).sum)
  rwa [← mul_assoc, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel ht] at h1

/-- **Theorem L, width 8.** `n` packets of width `8` and `ρ` single positions. -/
theorem hasSkewOrder_of_eight {a n ρ t : ℕ} (u : Fin n → ℕ) (hu : ∀ j, Sub.KLen 3 (u j))
    (ha : 8 * ∑ j, u j + ρ = a) (ht : 4 * (8 * n + ρ) ≤ t) : HasSkewOrder (2 ^ t * (2 * a + 1)) := by
  refine hasSkewOrder_of_list (List.ofFn (fun j => (3, u j)) ++ List.replicate ρ (0, 1)) ?_ ?_ ?_
  · intro p hp
    rw [List.mem_append, List.mem_ofFn, List.mem_replicate] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨-, rfl⟩
    · exact hu j
    · exact Sub.klen_zero_one
  · rw [← ha, Finset.mul_sum]
    simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  · refine le_trans (le_of_eq ?_) ht
    simp [List.map_ofFn, Function.comp_def, mul_comm]

/-- Non-vacuity: order `16 * 3`, one position. -/
example : HasSkewOrder (16 ^ 1 * 3) :=
  hasSkewOrder_of_list (a := 1) (t := 4) [(0, 1)] (by simpa using Sub.klen_zero_one) (by simp) (by simp)

end Skew

/-! ### The theorem -/

/-- **Theorem.** For odd `q` there is a skew Hadamard matrix of order `2 ^ t * q` for every
`t ≥ 160 * √(log₂ q / 2) + 1052` (integer parts). -/
theorem hasSkewOrder_of_sqrt_log (q t : ℕ) (hq : Odd q)
    (ht : 160 * Nat.sqrt (Nat.log 2 q / 2) + 1052 ≤ t) : HasSkewOrder (2 ^ t * q) := by
  obtain ⟨a, rfl⟩ := hq
  obtain ⟨n, hn, u, hu, hs⟩ := Skew.sumOf_klen_three_le (a / 8)
  have h1 : Nat.sqrt (Nat.log 2 (a / 8) / 2) ≤ Nat.sqrt (Nat.log 2 (2 * a + 1) / 2) :=
    Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.log_mono_right (by omega)))
  exact Skew.hasSkewOrder_of_eight (ρ := a % 8) u hu (by omega) (by omega)

/-- Non-vacuity of the headline: `q = 3`, where `log₂ 3 / 2 = 0`. -/
example : HasSkewOrder (2 ^ 1052 * 3) :=
  hasSkewOrder_of_sqrt_log 3 1052 (by decide) (by
    have h : Nat.log 2 3 = 1 := by norm_num [Nat.log_eq_iff]
    rw [h]; norm_num)

end HC

/-- info: 'HC.Skew.hasSkewOrder_of_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Skew.hasSkewOrder_of_list

/-- info: 'HC.hasSkewOrder_of_sqrt_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.hasSkewOrder_of_sqrt_log
