/-
Layout on `ZMod (4N)`. Pair number `i`, with offset `o` and length `l`, uses the four integer intervals




  `[o, o+l)`, `[4N-o-l, 4N-o)`, `[2N+o, 2N+o+l)`, `[2N-o-l, 2N-o)`,
which lie in the quarters `[0,N)`, `[3N,4N)`, `[2N,3N)`, `[N,2N)` and tile `ZMod (4N)` when the
offsets run through a partition of `[0, N)`.

Natural subtraction: `4 * N - o - l` and `2 * N - o - l` are only used under `o + l ≤ N`, where they are exact.


Depends on: HC.Asym.Place, HC.Asym.Golay.
-/
import HC.Asym.Place

namespace HC
namespace Asym

noncomputable
section

/-- For `b ≤ n`, `g` lies in the image of the natural interval `[a, b)` iff
`a ≤ g.val < b`.
-/
theorem mem_image_Ico_iff {n : ℕ} [NeZero n] {a b : ℕ} (hb : b ≤ n) (g : ZMod n) :
    g ∈ (Finset.Ico a b).image (fun i : ℕ => (i : ZMod n)) ↔ a ≤ g.val ∧ g.val < b := by
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hi1, hi2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g.val, ⟨h1, h2⟩, ZMod.natCast_zmod_val g⟩

/-- `J N o l`: the image in `ZMod (4N)` of the natural interval `[o, o + l)`. -/
def J (N o l : ℕ) : Finset (ZMod (4 * N)) :=
  (Finset.Ico o (o + l)).image (fun i : ℕ => (i : ZMod (4 * N)))

/-- `Q N o l`: the four arcs used by one pair with offset `o` and length `l`. -/
def Q (N o l : ℕ) : Finset (ZMod (4 * N)) :=
  J N o l ∪ J N (4 * N - o - l) l ∪ J N (2 * N + o) l ∪ J N (2 * N - o - l) l

/-- `W N m = Q N 0 m`: the part of `ZMod (4N)` used by pairs of total length `m`. -/
def W (N m : ℕ) : Finset (ZMod (4 * N)) := Q N 0 m

variable {N : ℕ} [NeZero N]

/-! ### Helpers: membership in `J`, `Q` and the values of `rho g`, `h + g` -/

/-- Helper: membership in `J` by value. -/
theorem mem_J {o l : ℕ} (h : o + l ≤ 4 * N) (g : ZMod (4 * N)) :
    g ∈ J N o l ↔ o ≤ g.val ∧ g.val < o + l :=
  mem_image_Ico_iff h g

/-- Helper: membership in `Q` by value. -/
theorem mem_Q {o l : ℕ} (ho : o + l ≤ N) (g : ZMod (4 * N)) :
    g ∈ Q N o l ↔ (o ≤ g.val ∧ g.val < o + l) ∨ (4 * N - o - l ≤ g.val ∧ g.val < 4 * N - o - l + l) ∨
      (2 * N + o ≤ g.val ∧ g.val < 2 * N + o + l) ∨
      (2 * N - o - l ≤ g.val ∧ g.val < 2 * N - o - l + l) := by
  rw [Q, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    mem_J (o := o) (l := l) (by omega), mem_J (o := 4 * N - o - l) (l := l) (by omega),
    mem_J (o := 2 * N + o) (l := l) (by omega), mem_J (o := 2 * N - o - l) (l := l) (by omega)]
  tauto

/-- Helper: the value of `rho g = -1 - g`. -/
theorem val_rho (g : ZMod (4 * N)) : (rho g).val = 4 * N - 1 - g.val := by
  have hg := ZMod.val_lt g
  have h : rho g = ((4 * N - 1 - g.val : ℕ) : ZMod (4 * N)) := by
    rw [Nat.cast_sub (by omega : g.val ≤ 4 * N - 1), Nat.cast_sub (by omega : 1 ≤ 4 * N),
      ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one]
    unfold rho
    ring
  rw [h, ZMod.val_natCast_of_lt (by omega)]

/-- Helper: the value of `h + x`, `h = 2N`. -/
theorem val_half_add (x : ZMod (4 * N)) :
    (half N + x).val = if 2 * N + x.val < 4 * N then 2 * N + x.val else x.val - 2 * N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hx := ZMod.val_lt x
  rw [ZMod.val_add, half, ZMod.val_natCast_of_lt (by omega)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Images of intervals (four leaves) -/


/-- `o + arc l = J o l` when `o + l ≤ N`.
-/
theorem arc_image_add_eq_J {o l : ℕ} (ho : o + l ≤ N) :
    (arc l).image ((o : ZMod (4 * N)) + ·) = J N o l := by
  ext g
  rw [mem_J (o := o) (l := l) (by omega)]
  simp only [arc, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨g.val - o, by omega, ?_⟩
    rw [← Nat.cast_add, Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]

/-- `rho [o, o+l) = [4N-o-l, 4N-o)`.
-/
theorem J_image_rho {o l : ℕ} (ho : o + l ≤ N) :
    (J N o l).image rho = J N (4 * N - o - l) l := by
  ext g
  rw [mem_J (o := 4 * N - o - l) (l := l) (by omega), Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_J (o := o) (l := l) (by omega)] at hx
    have := ZMod.val_lt x
    rw [val_rho]
    omega
  · intro hg
    refine ⟨rho g, ?_, rho_rho g⟩
    have := ZMod.val_lt g
    rw [mem_J (o := o) (l := l) (by omega), val_rho]
    omega

/-- `h + [o, o+l) = [2N+o, 2N+o+l)`. -/
theorem J_image_half {o l : ℕ} (ho : o + l ≤ N) :
    (J N o l).image (half N + ·) = J N (2 * N + o) l := by
  ext g
  rw [mem_J (o := 2 * N + o) (l := l) (by omega), Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_J (o := o) (l := l) (by omega)] at hx
    rw [val_half_add]
    split_ifs <;> omega
  · intro hg
    refine ⟨half N + g, ?_, ?_⟩
    · rw [mem_J (o := o) (l := l) (by omega), val_half_add]
      split_ifs <;> omega
    · rw [← add_assoc, half_add_half, zero_add]

/-- `h + [4N-o-l, 4N-o) = [2N-o-l, 2N-o)` (since `6N = 2N` in `ZMod (4N)`).
 -/
theorem J_image_half_rho {o l : ℕ} (ho : o + l ≤ N) :
    (J N (4 * N - o - l) l).image (half N + ·) = J N (2 * N - o - l) l := by
  ext g
  rw [mem_J (o := 2 * N - o - l) (l := l) (by omega), Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_J (o := 4 * N - o - l) (l := l) (by omega)] at hx
    rw [val_half_add]
    split_ifs <;> omega
  · intro hg
    refine ⟨half N + g, ?_, ?_⟩
    · rw [mem_J (o := 4 * N - o - l) (l := l) (by omega), val_half_add]
      split_ifs <;> omega
    · rw [← add_assoc, half_add_half, zero_add]

/-! ### Disjointness (two leaves) -/

/-- Pairs with consecutive offsets use disjoint parts: if `o + l ≤ o'` and `o' + l' ≤ N`,
then `Q o l` and `Q o' l'` are disjoint. -/
theorem disjoint_Q {o l o' l' : ℕ} (h1 : o + l ≤ o') (h2 : o' + l' ≤ N) :
    Disjoint (Q N o l) (Q N o' l') := by
  rw [Finset.disjoint_left]
  intro g hg hg'
  rw [mem_Q (o := o) (l := l) (by omega)] at hg
  rw [mem_Q (o := o') (l := l') h2] at hg'
  have := ZMod.val_lt g
  omega

/-- The four parts of `Q o l` are pairwise disjoint (stated as the three facts
uses: arc 1 vs arc 2, arc 3 vs arc 4, arcs 1-2 vs arcs 3-4). -/
theorem Q_parts_disjoint {o l : ℕ} (ho : o + l ≤ N) :
    Disjoint (J N o l) (J N (4 * N - o - l) l) ∧
    Disjoint (J N (2 * N + o) l) (J N (2 * N - o - l) l) ∧
    Disjoint (J N o l ∪ J N (4 * N - o - l) l) (J N (2 * N + o) l ∪ J N (2 * N - o - l) l) := by
  have h1 := mem_J (N := N) (o := o) (l := l) (by omega)
  have h2 := mem_J (N := N) (o := 4 * N - o - l) (l := l) (by omega)
  have h3 := mem_J (N := N) (o := 2 * N + o) (l := l) (by omega)
  have h4 := mem_J (N := N) (o := 2 * N - o - l) (l := l) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Finset.disjoint_left]
    intro g hg hg'
    simp only [Finset.mem_union, h1, h2, h3, h4] at hg hg'
    omega

/-! ### Covering -/

/-- `W m ∪ Q m l = W (m + l)` when `m + l ≤ N`. -/
theorem W_union_Q {m l : ℕ} (h : m + l ≤ N) : W N m ∪ Q N m l = W N (m + l) := by
  ext g
  rw [Finset.mem_union, W, W, mem_Q (o := 0) (l := m) (by omega), mem_Q (o := m) (l := l) h,
    mem_Q (o := 0) (l := m + l) (by omega)]
  constructor <;> intro hg <;> omega

/-- `W 0 = ∅`. -/
theorem W_zero : W N 0 = ∅ := by
  simp [W, Q, J]

/-- `W N = ZMod (4N)`: every `g.val < 4N` falls in one of the four quarters.
 -/
theorem W_self : W N N = Finset.univ := by
  ext g
  simp only [Finset.mem_univ, iff_true]
  rw [W, mem_Q (o := 0) (l := N) (by omega)]
  have := ZMod.val_lt g
  omega

end

end Asym
end HC
