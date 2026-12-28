import Mathlib

/-!
Theorem 7(a), sieve input, part 1 of 3: the local count (used by SieveBound.lean).

`rho d` is the number of residues `v` modulo `d` with `d ∣ v (v - 1)`. It is multiplicative on coprime
arguments (Chinese remainder theorem), `rho p = 2` for a prime `p`, and the number of `n ∈ [1, y]` with
`d ∣ n (n - 1)` is `rho d / d * y` up to an error of at most `3 d`.
-/

open Finset

namespace HC
namespace Obst2
namespace Sieve

/-- Number of residues `v` modulo `d` with `d ∣ v (v - 1)` (`v - 1` is Nat subtraction; at `v = 0` the
product is `0`, which is right: `0 · (0 - 1) = 0`). -/
def rho (d : ℕ) : ℕ := ((Finset.range d).filter fun v => d ∣ v * (v - 1)).card

theorem cast_mul_pred (d n : ℕ) :
    ((n * (n - 1) : ℕ) : ZMod d) = (n : ZMod d) * ((n : ZMod d) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

theorem dvd_mul_pred_iff (d n : ℕ) :
    d ∣ n * (n - 1) ↔ (n : ZMod d) * ((n : ZMod d) - 1) = 0 := by
  rw [← cast_mul_pred, ZMod.natCast_eq_zero_iff]

theorem dvd_mul_pred_mod (d n : ℕ) : d ∣ n * (n - 1) ↔ d ∣ (n % d) * (n % d - 1) := by
  rw [dvd_mul_pred_iff, dvd_mul_pred_iff, ZMod.natCast_mod]

theorem rho_eq_card (d : ℕ) [NeZero d] :
    rho d = (Finset.univ.filter fun x : ZMod d => x * (x - 1) = 0).card := by
  unfold rho
  refine Finset.card_bij (fun v _ => (v : ZMod d)) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, (dvd_mul_pred_iff d v).mp hv.2⟩
  · intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, (dvd_mul_pred_iff d x.val).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (mem_filter.mp hx).2

/-- Chinese remainder theorem for `rho`. -/
theorem rho_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    rho (m * n) = rho m * rho n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [rho_eq_card, rho_eq_card, rho_eq_card, ← Finset.card_product]
  refine Finset.card_bij (fun x _ => ZMod.chineseRemainder h x) ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    have h1 := congrArg (ZMod.chineseRemainder h) hx'
    rw [map_mul, map_sub, map_one, map_zero] at h1
    rw [mem_product, mem_filter, mem_filter]
    exact ⟨⟨mem_univ _, congrArg Prod.fst h1⟩, ⟨mem_univ _, congrArg Prod.snd h1⟩⟩
  · intro a _ b _ hab
    exact (ZMod.chineseRemainder h).injective hab
  · intro y hy
    rw [mem_product, mem_filter, mem_filter] at hy
    refine ⟨(ZMod.chineseRemainder h).symm y, ?_, RingEquiv.apply_symm_apply _ _⟩
    rw [mem_filter]
    refine ⟨mem_univ _, (ZMod.chineseRemainder h).injective ?_⟩
    rw [map_mul, map_sub, map_one, map_zero, RingEquiv.apply_symm_apply]
    exact Prod.ext hy.1.2 hy.2.2

theorem rho_prime {p : ℕ} (hp : p.Prime) : rho p = 2 := by
  unfold rho
  have h : (Finset.range p).filter (fun v => p ∣ v * (v - 1)) = {0, 1} := by
    ext v
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hd⟩
      rcases hp.dvd_mul.mp hd with h | h
      · left
        exact Nat.eq_zero_of_dvd_of_lt h hv
      · have h1 : v - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h (by omega)
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · exact ⟨hp.one_lt, by simp⟩
  rw [h]
  exact Finset.card_pair (by norm_num)

theorem rho_le (d : ℕ) : rho d ≤ d := by
  unfold rho
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem rho_pos {d : ℕ} (hd : 0 < d) : 0 < rho d := by
  unfold rho
  exact Finset.card_pos.mpr ⟨0, by simp [hd]⟩

theorem rho_one : rho 1 = 1 := le_antisymm (rho_le 1) (rho_pos one_pos)

/-- Count over `[0, y]`, by residue classes. -/
theorem count_range (d y : ℕ) (hd : 0 < d) :
    rho d * ((y + 1) / d) ≤ ((Finset.range (y + 1)).filter fun n => d ∣ n * (n - 1)).card ∧
      ((Finset.range (y + 1)).filter fun n => d ∣ n * (n - 1)).card ≤
        rho d * ((y + 1) / d + 1) := by
  have key : ((Finset.range (y + 1)).filter fun n => d ∣ n * (n - 1)).card =
      ∑ v ∈ (Finset.range d).filter (fun v => d ∣ v * (v - 1)),
        ((y + 1) / d + if v % d < (y + 1) % d then 1 else 0) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => n % d)
      (t := (Finset.range d).filter fun v => d ∣ v * (v - 1))]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Nat.count_modEq_card (y + 1) hd v, Nat.count_eq_card_filter_range]
      congr 1
      ext n
      have hv' := mem_filter.mp hv
      have hvd : v < d := mem_range.mp hv'.1
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨hn, -⟩, hnv⟩
        refine ⟨hn, ?_⟩
        rw [Nat.ModEq, hnv, Nat.mod_eq_of_lt hvd]
      · rintro ⟨hn, hnv⟩
        have hnv' : n % d = v := by rw [Nat.ModEq, Nat.mod_eq_of_lt hvd] at hnv; exact hnv
        refine ⟨⟨hn, ?_⟩, hnv'⟩
        rw [dvd_mul_pred_mod, hnv']
        exact hv'.2
    · intro n hn
      have hn' := mem_filter.mp (Finset.mem_coe.mp hn)
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), (dvd_mul_pred_mod d n).mp hn'.2⟩)
  rw [key]
  unfold rho
  constructor
  · rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => by omega
  · rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> omega

/-- The number of `n ∈ [1, y]` with `d ∣ n (n - 1)` is `rho d / d * y` up to `3 d`. -/
theorem abs_count_sub_le (d y : ℕ) (hd : 0 < d) :
    |((((Finset.Icc 1 y).filter fun n => d ∣ n * (n - 1)).card : ℕ) : ℝ) - (rho d : ℝ) / d * y| ≤
      3 * d := by
  obtain ⟨h1, h2⟩ := count_range d y hd
  have hsplit : ((Finset.range (y + 1)).filter fun n => d ∣ n * (n - 1)).card =
      ((Finset.Icc 1 y).filter fun n => d ∣ n * (n - 1)).card + 1 := by
    have h0 : (Finset.range (y + 1)).filter (fun n => d ∣ n * (n - 1)) =
        insert 0 ((Finset.Icc 1 y).filter fun n => d ∣ n * (n - 1)) := by
      ext n
      simp only [mem_filter, mem_range, mem_insert, mem_Icc]
      constructor
      · rintro ⟨hn, hdvd⟩
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · left; rfl
        · right; exact ⟨⟨hpos, by omega⟩, hdvd⟩
      · rintro (rfl | ⟨⟨_, hn⟩, hdvd⟩)
        · exact ⟨by omega, by simp⟩
        · exact ⟨by omega, hdvd⟩
    rw [h0, Finset.card_insert_of_notMem]
    simp
  set A : ℕ := ((Finset.Icc 1 y).filter fun n => d ∣ n * (n - 1)).card with hA
  rw [hsplit] at h1 h2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr1 : (rho d : ℝ) ≤ d := by exact_mod_cast rho_le d
  have hr0 : (0 : ℝ) ≤ rho d := Nat.cast_nonneg _
  -- real bounds on the integer quotient
  have hq1 : (((y + 1) / d : ℕ) : ℝ) ≤ ((y : ℝ) + 1) / d := by
    have := Nat.cast_div_le (α := ℝ) (m := y + 1) (n := d)
    push_cast at this
    exact this
  have hq2 : ((y : ℝ) + 1) / d - 1 ≤ (((y + 1) / d : ℕ) : ℝ) := by
    have h3 : y + 1 < d * ((y + 1) / d + 1) := Nat.lt_mul_div_succ (y + 1) hd
    have h4 : ((y : ℝ) + 1) < d * ((((y + 1) / d : ℕ) : ℝ) + 1) := by exact_mod_cast h3
    rw [sub_le_iff_le_add, div_le_iff₀ hd0]
    linarith
  have h1' : (rho d : ℝ) * (((y + 1) / d : ℕ) : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (A : ℝ) + 1 ≤ (rho d : ℝ) * ((((y + 1) / d : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  have e1 : (rho d : ℝ) / d * y = (rho d : ℝ) * (((y : ℝ) + 1) / d) - (rho d : ℝ) / d := by
    field_simp
    ring
  have hfrac : (rho d : ℝ) / d ≤ 1 := by
    rw [div_le_one hd0]
    exact hr1
  have hfrac0 : (0 : ℝ) ≤ (rho d : ℝ) / d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hq2 hr0
    nlinarith
  · have := mul_le_mul_of_nonneg_left hq1 hr0
    nlinarith

end Sieve
end Obst2
end HC
