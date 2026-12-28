/-
A Boolean checker for bordered Goethals-Seidel certificates. The theorem behind it is known: it is Theorem 5 of
Hasani, Nellore, Ward, hexagon:2611.00637v1, ported in HC/Bordered.lean (`HC.Bordered.frame_cyclic`). Nothing here is
ours except the check.

Why `frame_cyclic` and not `bordered_cyclic`: `frame_cyclic` needs no Hadamard proof for the corner, no Gram identity with
`4 (I₄ ⊗ J)` (`J` the all-ones matrix of order `m`), and no identity over `Z/n`. All its frame conditions live on `4m`
points. The corner is not even data here: it is read from the signs of `E Kβᵀ D` (see 3), whose entries must have size `4m`.

Data. `n`, `m` with `m` dividing `n`, four masks `ma mb mc md` below `2^n` (bit `x` set: entry `x` is `-1`, as in HC/T3/Checker.lean),
and two lists of `4(m-1)` masks below `2^(4m)`: the columns of the left border `D`, the rows of the top border `E`.
Bit `m*I + x` of a frame mask is the entry at `(I, x)`, `I` the block, `x` in `Z/m`; a set bit means `-1`.

What the kernel checks (`borderCheck`):
1. `borderGuard`: `n` and `m` are not 0, `n = m * (n/m)`, the masks have no stray bit, the lists have the right length.
2. `frameOK` for `D` and for `E`: each word has `m/2` set bits in each of its four blocks, and two words differ in `2m` places.
3. `cornerOK`: let `β` be the coset sums of the four sequences (counted from the masks in steps of `m`), and `Kβ` the
   Goethals-Seidel array of these sums over `Z/m`. Each entry of `E Kβᵀ D` is `4m` or `-4m`.
4. `lagsB`: at each lag `t` from 1 to `n/2` the four agreement counts sum to `2n + 2`, or to `2n - 2(m-1)` if `m`
   divides `t`. By `paf_ofMask` this says that the autocorrelations sum to `4`, or to `-4(m-1)`. The other lags follow
   by `exists_half_lag`.
For a large `n` the lag loop can be cut into pieces in separate theorems (`lagsB_join`, `borderCheck_intro`).
-/
import HC.Bordered
import HC.T3.Checker
import HC.T3.FullCheck

open Matrix

namespace HC
namespace T3

open HC.Cert (ofMask ofMask_pm)
open HC.Bordered (IsFrame red pullRows pullCols cosetSum gsQ gsG entryG)

/-! ### 1. Counting set bits along a progression -/

/-- Entry `k` of a mask, as a sign. -/
def sg (M k : ℕ) : ℤ := if M.testBit k then -1 else 1

theorem sg_pm (M k : ℕ) : sg M k = 1 ∨ sg M k = -1 := by
  unfold sg; split_ifs <;> simp

theorem sg_xor (X Y k : ℕ) : sg (X ^^^ Y) k = sg X k * sg Y k := by
  simp only [sg, Nat.testBit_xor]
  cases X.testBit k <;> cases Y.testBit k <;> simp

/-- Number of `t < N` such that bit `a + d * t` of `M` is set. -/
def cntS (M a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cntS M a d t + (bif M.testBit (a + d * t) then 1 else 0)

theorem cntS_spec (M a d N : ℕ) : ∑ t ∈ Finset.range N, sg M (a + d * t) = (N : ℤ) - 2 * (cntS M a d N : ℤ) := by
  induction N with
  | zero => simp [cntS]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cntS, sg]
    cases M.testBit (a + d * N) <;> simp <;> ring

/-! ### 2. The lag loop -/

/-- The four agreement counts at lag `t` have the sum asked by the core condition. -/
def lagB (n m ma mb mc md t : ℕ) : Bool :=
  Nat.beq (agree n ma t + agree n mb t + agree n mc t + agree n md t + (bif Nat.beq (t % m) 0 then 2 * m else 0))
    (2 * n + 2)

/-- `lagB` at the lags `lo, …, lo + len - 1`. -/
def lagsB (n m ma mb mc md lo : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => lagsB n m ma mb mc md lo j && lagB n m ma mb mc md (lo + j)

theorem lagsB_spec {n m ma mb mc md lo len : ℕ} (h : lagsB n m ma mb mc md lo len = true) :
    ∀ t, lo ≤ t → t < lo + len → lagB n m ma mb mc md t = true := by
  induction len with
  | zero => intro t h1 h2; omega
  | succ j ih =>
    simp only [lagsB, Bool.and_eq_true] at h
    intro t h1 h2
    rcases Nat.lt_or_ge t (lo + j) with hlt | hge
    · exact ih h.1 t h1 hlt
    · obtain rfl : t = lo + j := by omega
      exact h.2

/-- Two consecutive pieces of the lag loop. -/
theorem lagsB_join {n m ma mb mc md lo a b lo' c : ℕ} (h1 : lagsB n m ma mb mc md lo a = true)
    (h2 : lagsB n m ma mb mc md lo' b = true) (hl : lo' = lo + a) (hc : c = a + b) :
    lagsB n m ma mb mc md lo c = true := by
  subst hl hc
  induction b with
  | zero => exact h1
  | succ b ih =>
    simp only [lagsB, Bool.and_eq_true] at h2
    show (lagsB n m ma mb mc md lo (a + b) && lagB n m ma mb mc md (lo + (a + b))) = true
    rw [ih h2.1, ← Nat.add_assoc, h2.2]; rfl

/-- The lag loop gives the autocorrelation hypothesis of `HC.Bordered.frame_cyclic`. -/
theorem pafSum_of_lagsB {n m ma mb mc md : ℕ} [NeZero n] (hm : m ∣ n)
    (h : lagsB n m ma mb mc md 1 (n / 2) = true) :
    ∀ s : ZMod n, s ≠ 0 →
      paf (ofMask n ma) s + paf (ofMask n mb) s + paf (ofMask n mc) s + paf (ofMask n md) s =
        if ZMod.castHom hm (ZMod m) s = 0 then -(4 * ((m : ℤ) - 1)) else 4 := by
  intro s hs
  obtain ⟨t, ht1, ht2, hst⟩ := exists_half_lag s hs
  have hsum := lagsB_spec h t ht1 (by omega)
  have e : ∀ M, paf (ofMask n M) s = 2 * (agree n M t : ℤ) - n := by
    intro M
    rcases hst with rfl | rfl
    · exact paf_ofMask n M t
    · rw [GS.paf_neg]; exact paf_ofMask n M t
  have hz : ZMod.castHom hm (ZMod m) s = 0 ↔ t % m = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    rcases hst with rfl | rfl
    · rw [map_natCast]
    · rw [map_neg, map_natCast, neg_eq_zero]
  rw [e, e, e, e]
  simp only [lagB, nbeq_iff] at hsum
  by_cases h0 : t % m = 0
  · rw [ite_eq_left (hz.mpr h0)]
    have hb : Nat.beq (t % m) 0 = true := (nbeq_iff _ _).mpr h0
    rw [hb, Bool.cond_true] at hsum
    have := congrArg (Nat.cast : ℕ → ℤ) hsum
    push_cast at this
    linarith
  · rw [ite_eq_right (fun h' => h0 (hz.mp h'))]
    have hb : Nat.beq (t % m) 0 = false := by
      rw [← Bool.not_eq_true, nbeq_iff]; exact h0
    rw [hb, Bool.cond_false] at hsum
    have := congrArg (Nat.cast : ℕ → ℤ) hsum
    push_cast at this
    linarith

/-! ### 3. Sums over the four blocks and over a coset -/

/-- A sum over `Fin 4 × ZMod m` as a sum over `range (4m)`. -/
theorem sum_blocks {m : ℕ} [NeZero m] (g : ℕ → ℤ) :
    ∑ p : Fin 4 × ZMod m, g (m * p.1.val + p.2.val) = ∑ k ∈ Finset.range (4 * m), g k := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have h : ∀ I : Fin 4, ∑ x : ZMod m, g (m * (I, x).1.val + (I, x).2.val) = ∑ x ∈ Finset.range m, g (m * I.val + x) :=
    fun I => sum_zmod_eq_sum_range fun k => g (m * I.val + k)
  have e : 4 * m = m + m + m + m := by ring
  rw [h, h, h, h, e, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1
    · congr 1
      · simp
      · simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; simp; ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; simp; ring

/-- The sum over one class mod `m` in `range (m * k)`, taken in steps of `m`. -/
theorem sum_class (m c : ℕ) (hc : c < m) (f : ℕ → ℤ) (k : ℕ) :
    ∑ x ∈ Finset.range (m * k), (if x % m = c then f x else 0) = ∑ t ∈ Finset.range k, f (c + m * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single c]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, ite_eq_left rfl, Nat.add_comm]
    · intro x hx hxc
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx), ite_eq_right hxc]
    · intro h; exact absurd (Finset.mem_range.mpr hc) h

/-- The coset sums of a decoded mask, by counting. -/
theorem cosetSum_ofMask {n m k : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n) (hk : n = m * k) (M : ℕ) (c : ZMod m) :
    cosetSum (red hm) (ofMask n M) c = (k : ℤ) - 2 * (cntS M c.val m k : ℤ) := by
  have h1 : cosetSum (red hm) (ofMask n M) c = ∑ x : ZMod n, (if x.val % m = c.val then sg M x.val else 0) := by
    unfold cosetSum
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : red hm x = ((x.val : ℕ) : ZMod m) := by
      show ZMod.castHom hm (ZMod m) x = _
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    have hiff : red hm x = c ↔ x.val % m = c.val := by
      rw [hx, ← ZMod.val_natCast]
      exact (ZMod.val_injective m).eq_iff.symm
    by_cases h : x.val % m = c.val
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mp h')]
  rw [h1, sum_zmod_eq_sum_range fun x => if x % m = c.val then sg M x else 0]
  have h2 := sum_class m c.val (ZMod.val_lt c) (sg M) k
  rw [← hk] at h2
  rw [h2, cntS_spec]

/-! ### 4. The frame conditions -/

/-- Each block of the word `X` has as many `-1` as `1`. -/
def balOK (m X : ℕ) : Bool :=
  Nat.beq (2 * cntS X (m * 0) 1 m) m && Nat.beq (2 * cntS X (m * 1) 1 m) m &&
    Nat.beq (2 * cntS X (m * 2) 1 m) m && Nat.beq (2 * cntS X (m * 3) 1 m) m

/-- Two words differ in half of the `4m` places, for each pair in the list. -/
def orthOK (m : ℕ) : List ℕ → Bool
  | [] => true
  | X :: l => allK (fun Y => Nat.beq (2 * cntS (X ^^^ Y) 0 1 (4 * m)) (4 * m)) l && orthOK m l

/-- The conditions on one frame, given as a list of masks. -/
def frameOK (m : ℕ) (L : List ℕ) : Bool := allK (balOK m) L && orthOK m L

theorem orthOK_spec {m : ℕ} : ∀ {L : List ℕ}, orthOK m L = true →
    L.Pairwise fun X Y => 2 * cntS (X ^^^ Y) 0 1 (4 * m) = 4 * m
  | [], _ => List.Pairwise.nil
  | X :: l, h => by
    simp only [orthOK, Bool.and_eq_true, allK_iff, nbeq_iff] at h
    exact List.Pairwise.cons h.1 (orthOK_spec h.2)

/-- The entry of word `j` of `L` at `(I, x)`. -/
def word (m : ℕ) (L : List ℕ) (j : ℕ) (p : Fin 4 × ZMod m) : ℤ := sg (L.getD j 0) (m * p.1.val + p.2.val)

theorem word_balanced {m : ℕ} [NeZero m] {L : List ℕ} (h : frameOK m L = true) {j : ℕ} (hj : j < L.length)
    (I : Fin 4) : ∑ e, word m L j (I, e) = 0 := by
  simp only [frameOK, Bool.and_eq_true, allK_iff] at h
  have hb := h.1 (L.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  simp only [balOK, Bool.and_eq_true, nbeq_iff] at hb
  simp only [word]
  rw [sum_zmod_eq_sum_range fun k => sg (L.getD j 0) (m * I.val + k)]
  have hs := cntS_spec (L.getD j 0) (m * I.val) 1 m
  simp only [one_mul] at hs
  rw [hs]
  have hc : 2 * cntS (L.getD j 0) (m * I.val) 1 m = m := by
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hb
    fin_cases I
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have := congrArg (Nat.cast : ℕ → ℤ) hc
  push_cast at this
  linarith

theorem word_orth {m : ℕ} [NeZero m] {L : List ℕ} (h : frameOK m L = true) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (hij : i ≠ j) : ∑ p, word m L i p * word m L j p = 0 := by
  simp only [frameOK, Bool.and_eq_true] at h
  have hp := List.pairwise_iff_getElem.mp (orthOK_spec h.2)
  have key : ∀ i j : ℕ, i < L.length → j < L.length → i < j → ∑ p, word m L i p * word m L j p = 0 := by
    intro i j hi hj hij
    have h1 := hp i j hi hj hij
    simp only [word, ← sg_xor]
    rw [sum_blocks fun k => sg (L.getD i 0 ^^^ L.getD j 0) k]
    have hs := cntS_spec (L.getD i 0 ^^^ L.getD j 0) 0 1 (4 * m)
    simp only [one_mul, zero_add] at hs
    rw [hs, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    have := congrArg (Nat.cast : ℕ → ℤ) h1
    push_cast at this ⊢
    linarith
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hi hj hlt
  · rw [← key j i hj hi hgt]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-! ### 5. The corner -/

/-- `k v` with the integer `v` evaluated before `k` sees it. -/
def forceZ (v : ℤ) (k : ℤ → Bool) : Bool :=
  match v with
  | .ofNat a => force a fun a => k (.ofNat a)
  | .negSucc a => force a fun a => k (.negSucc a)

theorem forceZ_eq (v : ℤ) (k : ℤ → Bool) : forceZ v k = k v := by
  cases v <;> rfl

/-- `k l` with all entries of the list `l` evaluated before. -/
def forceL : List ℤ → (List ℤ → Bool) → Bool
  | [], k => k []
  | v :: l, k => forceZ v fun v => forceL l fun l => k (v :: l)

theorem forceL_eq : ∀ (l : List ℤ) (k : List ℤ → Bool), forceL l k = k l
  | [], _ => rfl
  | v :: l, k => by simp only [forceL, forceZ_eq, forceL_eq l]

/-- `∑ i < N, f i`, as a loop. -/
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => sumZ f i + f i

theorem sumZ_eq (f : ℕ → ℤ) (N : ℕ) : sumZ f N = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- `v` or `-v`, by bit `k` of `M`. -/
def sgMul (M k : ℕ) (v : ℤ) : ℤ := bif M.testBit k then -v else v

theorem sgMul_eq (M k : ℕ) (v : ℤ) : sgMul M k v = sg M k * v := by
  unfold sgMul sg; cases M.testBit k <;> simp

/-- The signed sum of a list, with the signs of the bits `a, a + 1, …` of `M`. -/
def dotL (M : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | a, v :: l => sgMul M a v + dotL M (a + 1) l

theorem dotL_map (M : ℕ) (f : ℕ → ℤ) (N : ℕ) : ∀ a, dotL M a ((List.range' a N).map f) =
    ∑ t ∈ Finset.range N, sg M (a + t) * f (a + t) := by
  induction N with
  | zero => intro a; simp [dotL]
  | succ N ih =>
    intro a
    rw [List.range'_succ, List.map_cons, dotL, ih, Finset.sum_range_succ', sgMul_eq, add_comm]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The Goethals-Seidel entry of `HC.Bordered.entryG` with indices in `ℕ`. -/
def entN (a b c d : ℕ → ℤ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, 0, x, z => a ((z + (m - x)) % m)
  | 0, 1, x, z => b (((m - x) + (m - z)) % m)
  | 0, 2, x, z => c (((m - x) + (m - z)) % m)
  | 0, 3, x, z => d (((m - x) + (m - z)) % m)
  | 1, 0, x, z => -b (((m - x) + (m - z)) % m)
  | 1, 1, x, z => a ((z + (m - x)) % m)
  | 1, 2, x, z => d ((x + z) % m)
  | 1, 3, x, z => -c ((x + z) % m)
  | 2, 0, x, z => -c (((m - x) + (m - z)) % m)
  | 2, 1, x, z => -d ((x + z) % m)
  | 2, 2, x, z => a ((z + (m - x)) % m)
  | 2, 3, x, z => b ((x + z) % m)
  | 3, 0, x, z => -d (((m - x) + (m - z)) % m)
  | 3, 1, x, z => c ((x + z) % m)
  | 3, 2, x, z => -b ((x + z) % m)
  | 3, 3, x, z => a ((z + (m - x)) % m)
  | _, _, _, _ => 0

theorem entN_eq {m : ℕ} [NeZero m] {A B C D : ZMod m → ℤ} {a b c d : ℕ → ℤ} (ha : ∀ x, A x = a x.val)
    (hb : ∀ x, B x = b x.val) (hc : ∀ x, C x = c x.val) (hd : ∀ x, D x = d x.val) (I J : Fin 4) (x z : ZMod m) :
    entryG A B C D I J x z = entN a b c d m I.val J.val x.val z.val := by
  have hneg : ∀ x : ZMod m, ((m - x.val : ℕ) : ZMod m) = -x := fun x => by
    rw [Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  have e1 : (z - x).val = (z.val + (m - x.val)) % m := by
    rw [← ZMod.val_natCast, Nat.cast_add, hneg, ZMod.natCast_zmod_val, sub_eq_add_neg]
  have e2 : (-x - z).val = ((m - x.val) + (m - z.val)) % m := by
    rw [← ZMod.val_natCast, Nat.cast_add, hneg, hneg, sub_eq_add_neg]
  have e3 : (x + z).val = (x.val + z.val) % m := ZMod.val_add x z
  fin_cases I <;> fin_cases J <;> simp only [entryG, entN, ha, hb, hc, hd, e1, e2, e3]

/-- A list as a function, 0 outside. -/
def tab (l : List ℤ) (c : ℕ) : ℤ := l.getD c 0

/-- The coset sums of a mask, `k` elements in each class mod `m`. -/
def cosetL (m k M : ℕ) : List ℤ := (List.range' 0 m).map fun c => (k : ℤ) - 2 * (cntS M c m k : ℤ)

theorem tab_cosetL {m k M c : ℕ} (hc : c < m) : tab (cosetL m k M) c = (k : ℤ) - 2 * (cntS M c m k : ℤ) := by
  unfold tab cosetL
  rw [List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

/-- Entry `p` of `Kβᵀ X`, for the word `X`. -/
def colK (a b c d : List ℤ) (m X p : ℕ) : ℤ :=
  sumZ (fun r => sgMul X r (entN (tab a) (tab b) (tab c) (tab d) m (r / m) (p / m) (r % m) (p % m))) (4 * m)

/-- Every entry of `E Kβᵀ D` is `4m` or `-4m`, the coset sums being given as lists. -/
def cornerT (m : ℕ) (DL EL : List ℕ) (a b c d : List ℤ) : Bool :=
  allK (fun X => forceL ((List.range' 0 (4 * m)).map (colK a b c d m X)) fun w =>
    allK (fun Y => Nat.beq (dotL Y 0 w).natAbs (4 * m)) EL) DL

/-- The corner check from the masks. The coset sums are evaluated once. -/
def cornerOK (m k ma mb mc md : ℕ) (DL EL : List ℕ) : Bool :=
  forceL (cosetL m k ma) fun a => forceL (cosetL m k mb) fun b => forceL (cosetL m k mc) fun c =>
    forceL (cosetL m k md) fun d => cornerT m DL EL a b c d

theorem cornerOK_spec {m k ma mb mc md : ℕ} {DL EL : List ℕ} (h : cornerOK m k ma mb mc md DL EL = true) :
    ∀ X ∈ DL, ∀ Y ∈ EL, (∑ p ∈ Finset.range (4 * m), sg Y p *
      colK (cosetL m k ma) (cosetL m k mb) (cosetL m k mc) (cosetL m k md) m X p).natAbs = 4 * m := by
  simp only [cornerOK, forceL_eq, cornerT, allK_iff, nbeq_iff, dotL_map, zero_add] at h
  exact h

/-! ### 6. The checker and its soundness -/

/-- Sizes and stray bits. -/
def borderGuard (n m ma mb mc md : ℕ) (DL EL : List ℕ) : Bool :=
  (n != 0) && (m != 0) && Nat.beq n (m * (n / m)) &&
    maskOK n ma && maskOK n mb && maskOK n mc && maskOK n md &&
    lenIs (4 * (m - 1)) DL && lenIs (4 * (m - 1)) EL && allK (maskOK (4 * m)) DL && allK (maskOK (4 * m)) EL

/-- All the conditions except the lag loop. -/
def borderSmall (n m ma mb mc md : ℕ) (DL EL : List ℕ) : Bool :=
  borderGuard n m ma mb mc md DL EL && frameOK m DL && frameOK m EL && cornerOK m (n / m) ma mb mc md DL EL

/-- The checker. `n`, `m`, the four masks, the columns of `D`, the rows of `E`. -/
def borderCheck (n m ma mb mc md : ℕ) (DL EL : List ℕ) : Bool :=
  borderSmall n m ma mb mc md DL EL && lagsB n m ma mb mc md 1 (n / 2)

/-- The checker from its two parts, for a check cut in pieces. -/
theorem borderCheck_intro {n m ma mb mc md : ℕ} {DL EL : List ℕ} (h1 : borderSmall n m ma mb mc md DL EL = true)
    (h2 : lagsB n m ma mb mc md 1 (n / 2) = true) : borderCheck n m ma mb mc md DL EL = true := by
  rw [borderCheck, h1, h2]; rfl

/-- The entry `(Kβᵀ D) p j` is what `colK` computes. -/
theorem gsQ_word {n m k : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n) (hk : n = m * k) (ma mb mc md : ℕ) (L : List ℕ)
    (j : ℕ) (p : Fin 4 × ZMod m) :
    ∑ r, gsQ (red hm) (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md) r p * word m L j r =
      colK (cosetL m k ma) (cosetL m k mb) (cosetL m k mc) (cosetL m k md) m (L.getD j 0)
        (m * p.1.val + p.2.val) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : ∀ (I : Fin 4) (x : ZMod m), (m * I.val + x.val) / m = I.val := fun I x => by
    rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt (ZMod.val_lt x), Nat.add_zero]
  have hr : ∀ (I : Fin 4) (x : ZMod m), (m * I.val + x.val) % m = x.val := fun I x => by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have hT : ∀ M (x : ZMod m), cosetSum (red hm) (ofMask n M) x = tab (cosetL m k M) x.val := fun M x => by
    rw [cosetSum_ofMask hm hk, tab_cosetL (ZMod.val_lt x)]
  rw [colK, sumZ_eq, ← sum_blocks]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hd, hr, hd, hr, sgMul_eq, mul_comm, ← entN_eq (hT ma) (hT mb) (hT mc) (hT md)]
  rfl

/-- **Soundness.** If the checker returns `true` there is a Hadamard matrix of order `4n + 4(m-1)`. The proof goes
through `HC.Bordered.frame_cyclic` (Theorem 5 of Hasani, Nellore, Ward). -/
theorem borderCheck_sound (n m ma mb mc md : ℕ) (DL EL : List ℕ)
    (h : borderCheck n m ma mb mc md DL EL = true) : HasOrder (4 * n + 4 * (m - 1)) := by
  simp only [borderCheck, borderSmall, borderGuard, Bool.and_eq_true, bne_iff_ne, ne_eq, nbeq_iff, lenIs_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hm0⟩, hk⟩, -⟩, -⟩, -⟩, -⟩, hDL⟩, hEL⟩, -⟩, -⟩, hD⟩, hE⟩, hC⟩, hl⟩ := h
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm0⟩
  have hm : m ∣ n := ⟨n / m, hk⟩
  let D : Matrix (Fin 4 × ZMod m) (Fin (4 * (m - 1))) ℤ := fun p j => word m DL j p
  let E : Matrix (Fin (4 * (m - 1))) (Fin 4 × ZMod m) ℤ := fun i p => word m EL i p
  let K := gsQ (red hm) (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md)
  let C : Matrix (Fin (4 * (m - 1))) (Fin (4 * (m - 1))) ℤ := fun i j => if 0 < (E * Kᵀ * D) i j then -1 else 1
  have hval : ∀ i j, ((E * Kᵀ * D) i j).natAbs = 4 * m := by
    intro i j
    have hi : i.val < EL.length := by rw [hEL]; exact i.2
    have hj : j.val < DL.length := by rw [hDL]; exact j.2
    rw [← cornerOK_spec hC (DL.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      (EL.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ← sum_blocks,
      Matrix.mul_assoc, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← gsQ_word hm hk]
    rfl
  refine (Bordered.frame_cyclic hm (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md) (ofMask_pm n ma)
    (ofMask_pm n mb) (ofMask_pm n mc) (ofMask_pm n md) (pafSum_of_lagsB hm hl) D E C
    { D_pm := fun p j => sg_pm _ _
      D_balanced := fun I j => word_balanced hD (by rw [hDL]; exact j.2) I
      D_orth := fun i j hij => word_orth hD (by rw [hDL]; exact i.2) (by rw [hDL]; exact j.2)
        fun h' => hij (Fin.ext h')
      E_pm := fun i p => sg_pm _ _
      E_balanced := fun I i => word_balanced hE (by rw [hEL]; exact i.2) I
      E_orth := fun i j hij => word_orth hE (by rw [hEL]; exact i.2) (by rw [hEL]; exact j.2)
        fun h' => hij (Fin.ext h')
      C_pm := fun i j => ?_
      C_formula := ?_ }).1
  · show (if _ then (-1 : ℤ) else 1) = 1 ∨ (if _ then (-1 : ℤ) else 1) = -1
    split_ifs <;> simp
  · rw [ZMod.card]
    ext i j
    have hv := hval i j
    show (4 * (m : ℤ)) * (if 0 < (E * Kᵀ * D) i j then (-1 : ℤ) else 1) = -((E * Kᵀ * D) i j)
    split_ifs with h0 <;> omega

/-! ### 7. Small instances and negative controls

The data of HC/Bordered.lean (orders 20 and 44, classical) as masks. -/

/-- Order 20 through the checker. -/
theorem hasOrder_20_viaBorderCheck : HasOrder 20 :=
  borderCheck_sound 4 2 0 4 9 12 [149, 101, 86, 89] [85, 105, 165, 102] (by decide)

/-- Negative control, lag loop: entry 0 of `b` flipped. -/
example : borderCheck 4 2 0 5 9 12 [149, 101, 86, 89] [85, 105, 165, 102] = false := by decide

/-- Negative control, frame: one bit of word 0 of `D` flipped. -/
example : borderCheck 4 2 0 4 9 12 [148, 101, 86, 89] [85, 105, 165, 102] = false := by decide

/-- Negative control, guard: a stray bit at position `n` of `a`. The decoded sequence is the same. -/
example : borderCheck 4 2 16 4 9 12 [149, 101, 86, 89] [85, 105, 165, 102] = false := by decide

/-- Columns of `D` for order 44. -/
def dL44 : List ℕ := [44121, 13676, 40134, 14947, 43429, 37717, 38569, 51820, 41930, 50531, 39226, 22985]
/-- Rows of `E` for order 44. -/
def eL44 : List ℕ := [15046, 27733, 42595, 39477, 25398, 51802, 15418, 38230, 22163, 42652, 13145, 43411]

/-- Order 44 through the checker. -/
theorem hasOrder_44_viaBorderCheck : HasOrder 44 :=
  borderCheck_sound 8 4 128 224 208 45 dL44 eL44 (by decide +kernel)

/-- The columns of `D` with block 0 negated. -/
def dL44bad : List ℕ := [44118, 13667, 40137, 14956, 43434, 37722, 38566, 51811, 41925, 50540, 39221, 22982]

/-- Negative control, corner only: with block 0 of `D` negated the frame conditions still hold, the corner fails. -/
example : frameOK 4 dL44bad = true ∧ cornerOK 4 2 128 224 208 45 dL44bad eL44 = false ∧
    borderCheck 8 4 128 224 208 45 dL44bad eL44 = false := by decide +kernel

end T3
end HC
