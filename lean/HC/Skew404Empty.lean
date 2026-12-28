/-
What a search with no hit proves, and what it does not. No matrix is claimed here, and no negative result
about order 404 is claimed either.

Setting: the first block `a` is FIXED. A window is a condition on one free block. A pool is a list of
candidates for one free block. The search looks for one candidate from each of the three pools that cancel
with `a` at the tested lags.

* `no_hit_of_empty_join`: if each pool is COMPLETE for its window (it contains EVERY `±1` sequence with the
  prescribed row sum that lies in the window) and no triple from the pools cancels with `a`, then `a` has
  no hit with its three free blocks in the three windows.
* `no_hit_of_empty_join_vec`: the same when the pools hold autocorrelation vectors, not sequences.
* `empty_join_iff`: if the pools hold nothing else, "no triple" and "no hit in the windows" are equivalent.
* Order 404: `no_searchHit_of_empty_join`, `no_searchHit_of_empty_join_vec`, `no_searchHit_of_empty_family`
  (finitely many window triples), `no_quad_of_empty_join` and `no_quad_of_covering_family` (windows that cover
  everything: then `a` starts no skew Goethals-Seidel quadruple at all).

WARNING. Completeness is a HYPOTHESIS. A pool that is a random sample is not complete,
so nothing in this file applies to it, and a search of that kind with no hit proves nothing about `a`.
`incomplete_pools_prove_nothing` shows that the hypothesis cannot be dropped. Even with complete pools and
windows that cover everything, the conclusion is about ONE first block `a` and about the Goethals-Seidel array
only. It never says that no skew Hadamard matrix of order 404 exists.

Kernel evaluation: `decide +kernel` on small checks at `n = 3` and `n = 11`. No `native_decide`.
Elementary mathematics, no novelty claim.
-/
import HC.Skew404Search

open Finset

namespace HC
namespace Skew404

/-! ### Definitions, for any length `n` and lags `1, ..., m` -/

section general
variable {n : ℕ} [NeZero n] {m : ℕ}

/-- `SearchHit` for any length `n`, any prescribed row sums and lags `1, ..., m`. -/
structure Hit (n m : ℕ) [NeZero n] (rb rc rd : ℤ) (a b c d : ZMod n → ℤ) : Prop where
  ha : ∀ x, a x = 1 ∨ a x = -1
  hb : ∀ x, b x = 1 ∨ b x = -1
  hc : ∀ x, c x = 1 ∨ c x = -1
  hd : ∀ x, d x = 1 ∨ d x = -1
  a_zero : a 0 = 1
  a_skew : ∀ x, x ≠ 0 → a (-x) = -a x
  sum_b : ∑ x, b x = rb
  sum_c : ∑ x, c x = rc
  sum_d : ∑ x, d x = rd
  lags : ∀ k : ℕ, 1 ≤ k → k ≤ m →
    paf a (k : ZMod n) + paf b (k : ZMod n) + paf c (k : ZMod n) + paf d (k : ZMod n) = 0

/-- The autocorrelations at lags `1, ..., m`; entry `i` is lag `i + 1`. -/
def lagVec (m : ℕ) (f : ZMod n → ℤ) : Fin m → ℤ := fun i => paf f ((i.val + 1 : ℕ) : ZMod n)

/-- The pool `P` of sequences is complete for row sum `r` and window `W`: it contains EVERY `±1` sequence
with row sum `r` that lies in `W`. A random sample does not satisfy this. -/
def Complete (r : ℤ) (W : (ZMod n → ℤ) → Prop) (P : Set (ZMod n → ℤ)) : Prop :=
  ∀ f : ZMod n → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∑ x, f x = r → W f → f ∈ P

/-- The pool `V` of autocorrelation vectors (lags `1, ..., m`) is complete for row sum `r` and window `W`: it
contains the vector of EVERY `±1` sequence with row sum `r` that lies in `W`. A random sample does not satisfy
this. A pool that keeps one vector per symmetry class does not satisfy it either, unless it is expanded. -/
def VecComplete (r : ℤ) (W : (ZMod n → ℤ) → Prop) (V : Set (Fin m → ℤ)) : Prop :=
  ∀ f : ZMod n → ℤ, (∀ x, f x = 1 ∨ f x = -1) → ∑ x, f x = r → W f → lagVec m f ∈ V

/-- No triple of vectors from the three pools cancels with `a` at lags `1, ..., m`. -/
def EmptyJoinVec (a : ZMod n → ℤ) (VB VC VD : Set (Fin m → ℤ)) : Prop :=
  ∀ u ∈ VB, ∀ v ∈ VC, ∀ w ∈ VD, ¬ ∀ i, lagVec m a i + u i + v i + w i = 0

/-- No triple of sequences from the three pools cancels with `a` at lags `1, ..., m`. -/
def EmptyJoin (m : ℕ) (a : ZMod n → ℤ) (PB PC PD : Set (ZMod n → ℤ)) : Prop :=
  ∀ b ∈ PB, ∀ c ∈ PC, ∀ d ∈ PD, ¬ ∀ k : ℕ, 1 ≤ k → k ≤ m →
    paf a (k : ZMod n) + paf b (k : ZMod n) + paf c (k : ZMod n) + paf d (k : ZMod n) = 0

/-! ### What an empty join proves -/

variable {rb rc rd : ℤ} {a : ZMod n → ℤ} {WB WC WD : (ZMod n → ℤ) → Prop}

/-- **Empty join, pools of vectors.** Three pools of autocorrelation vectors, each COMPLETE for its window, and
no triple that cancels with `a`: then `a` has no hit with its free blocks in the three windows. -/
theorem no_hit_of_empty_join_vec {VB VC VD : Set (Fin m → ℤ)}
    (hB : VecComplete rb WB VB) (hC : VecComplete rc WC VC) (hD : VecComplete rd WD VD)
    (hempty : EmptyJoinVec a VB VC VD) :
    ¬ ∃ b c d, Hit n m rb rc rd a b c d ∧ WB b ∧ WC c ∧ WD d := by
  rintro ⟨b, c, d, h, hb, hc, hd⟩
  exact hempty _ (hB b h.hb h.sum_b hb) _ (hC c h.hc h.sum_c hc) _ (hD d h.hd h.sum_d hd)
    fun i => h.lags (i.val + 1) (by omega) (by omega)

/-- **Empty join, pools of sequences.** Three pools of sequences, each COMPLETE for its window, and no triple
that cancels with `a`: then `a` has no hit with its free blocks in the three windows. -/
theorem no_hit_of_empty_join {PB PC PD : Set (ZMod n → ℤ)}
    (hB : Complete rb WB PB) (hC : Complete rc WC PC) (hD : Complete rd WD PD)
    (hempty : EmptyJoin m a PB PC PD) :
    ¬ ∃ b c d, Hit n m rb rc rd a b c d ∧ WB b ∧ WC c ∧ WD d := by
  rintro ⟨b, c, d, h, hb, hc, hd⟩
  exact hempty _ (hB b h.hb h.sum_b hb) _ (hC c h.hc h.sum_c hc) _ (hD d h.hd h.sum_d hd) h.lags

/-- **Exactness.** If each pool is EXACTLY the set of `±1` sequences with the prescribed row sum in its window,
and `a` is a `±1` sequence of skew type, then "no triple" says neither more nor less than "no hit in the
windows". -/
theorem empty_join_iff (ha : ∀ x, a x = 1 ∨ a x = -1) (h0 : a 0 = 1)
    (hs : ∀ x, x ≠ 0 → a (-x) = -a x) :
    EmptyJoin m a {f | (∀ x, f x = 1 ∨ f x = -1) ∧ ∑ x, f x = rb ∧ WB f}
        {f | (∀ x, f x = 1 ∨ f x = -1) ∧ ∑ x, f x = rc ∧ WC f}
        {f | (∀ x, f x = 1 ∨ f x = -1) ∧ ∑ x, f x = rd ∧ WD f} ↔
      ¬ ∃ b c d, Hit n m rb rc rd a b c d ∧ WB b ∧ WC c ∧ WD d := by
  constructor
  · exact no_hit_of_empty_join (fun f h1 h2 h3 => ⟨h1, h2, h3⟩) (fun f h1 h2 h3 => ⟨h1, h2, h3⟩)
      (fun f h1 h2 h3 => ⟨h1, h2, h3⟩)
  · rintro hno b ⟨hb, sb, wb⟩ c ⟨hc, sc, wc⟩ d ⟨hd, sd, wd⟩ hl
    exact hno ⟨b, c, d, ⟨ha, hb, hc, hd, h0, hs, sb, sc, sd, hl⟩, wb, wc, wd⟩

/-- **Finite family of window triples.** For each `i ∈ I`, three pools complete for the three windows of index
`i`, and an empty join: then `a` has no hit whose blocks lie in the window triple of some `i ∈ I`. -/
theorem no_hit_of_empty_family {ι : Type*} (I : Finset ι) {WB WC WD : ι → (ZMod n → ℤ) → Prop}
    {VB VC VD : ι → Set (Fin m → ℤ)}
    (hB : ∀ i ∈ I, VecComplete rb (WB i) (VB i)) (hC : ∀ i ∈ I, VecComplete rc (WC i) (VC i))
    (hD : ∀ i ∈ I, VecComplete rd (WD i) (VD i))
    (hempty : ∀ i ∈ I, EmptyJoinVec a (VB i) (VC i) (VD i)) :
    ¬ ∃ b c d, Hit n m rb rc rd a b c d ∧ ∃ i ∈ I, WB i b ∧ WC i c ∧ WD i d := by
  rintro ⟨b, c, d, h, i, hi, hw⟩
  exact no_hit_of_empty_join_vec (hB i hi) (hC i hi) (hD i hi) (hempty i hi) ⟨b, c, d, h, hw⟩

end general

/-! ### Order 404: row sums 3, 13, 15 and lags 1 to 49 -/

section order404
variable {a : ZMod 101 → ℤ}

/-- `SearchHit` is the case `n = 101`, lags `1, ..., 49`, row sums 3, 13, 15 of `Hit`. -/
theorem searchHit_iff_hit {b c d : ZMod 101 → ℤ} :
    SearchHit a b c d ↔ Hit 101 49 3 13 15 a b c d :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- **Order 404, pools of sequences.** Completeness of the three pools is a hypothesis. Our real pools are
random samples and do not satisfy it. -/
theorem no_searchHit_of_empty_join {WB WC WD : (ZMod 101 → ℤ) → Prop} {PB PC PD : Set (ZMod 101 → ℤ)}
    (hB : Complete 3 WB PB) (hC : Complete 13 WC PC) (hD : Complete 15 WD PD)
    (hempty : EmptyJoin 49 a PB PC PD) :
    ¬ ∃ b c d, SearchHit a b c d ∧ WB b ∧ WC c ∧ WD d := by
  simp only [searchHit_iff_hit]
  exact no_hit_of_empty_join hB hC hD hempty

/-- **Order 404, pools of autocorrelation vectors on lags 1 to 49.** Completeness of the three pools is a
hypothesis. Our real pools are random samples and do not satisfy it. -/
theorem no_searchHit_of_empty_join_vec {WB WC WD : (ZMod 101 → ℤ) → Prop} {VB VC VD : Set (Fin 49 → ℤ)}
    (hB : VecComplete 3 WB VB) (hC : VecComplete 13 WC VC) (hD : VecComplete 15 WD VD)
    (hempty : EmptyJoinVec a VB VC VD) :
    ¬ ∃ b c d, SearchHit a b c d ∧ WB b ∧ WC c ∧ WD d := by
  simp only [searchHit_iff_hit]
  exact no_hit_of_empty_join_vec hB hC hD hempty

/-- **Order 404, finite family of window triples.** Same warning: every pool must be complete. -/
theorem no_searchHit_of_empty_family {ι : Type*} (I : Finset ι)
    {WB WC WD : ι → (ZMod 101 → ℤ) → Prop} {VB VC VD : ι → Set (Fin 49 → ℤ)}
    (hB : ∀ i ∈ I, VecComplete 3 (WB i) (VB i)) (hC : ∀ i ∈ I, VecComplete 13 (WC i) (VC i))
    (hD : ∀ i ∈ I, VecComplete 15 (WD i) (VD i))
    (hempty : ∀ i ∈ I, EmptyJoinVec a (VB i) (VC i) (VD i)) :
    ¬ ∃ b c d, SearchHit a b c d ∧ ∃ i ∈ I, WB i b ∧ WC i c ∧ WD i d := by
  simp only [searchHit_iff_hit]
  exact no_hit_of_empty_family I hB hC hD hempty

/-- **Windows that cover everything.** If the pools are complete with no window at all (every `±1` sequence with
row sum 3, 13, 15 is represented) and the join is empty, then this `a` starts no skew Goethals-Seidel
quadruple over `ZMod 101`. This says nothing about another first block. -/
theorem no_quad_of_empty_join {VB VC VD : Set (Fin 49 → ℤ)}
    (hB : VecComplete (n := 101) 3 (fun _ => True) VB) (hC : VecComplete (n := 101) 13 (fun _ => True) VC)
    (hD : VecComplete (n := 101) 15 (fun _ => True) VD) (hempty : EmptyJoinVec a VB VC VD) :
    ¬ ∃ b c d, SkewGSQuad 101 a b c d := by
  rw [skew404_search_iff]
  rintro ⟨b, c, d, h⟩
  exact no_searchHit_of_empty_join_vec hB hC hD hempty ⟨b, c, d, h, trivial, trivial, trivial⟩

/-- **A finite family that covers everything.** `hcover` asks that every triple of `±1` sequences with row sums
3, 13, 15 lies in one of the window triples. Then this `a` starts no skew Goethals-Seidel quadruple. -/
theorem no_quad_of_covering_family {ι : Type*} (I : Finset ι)
    {WB WC WD : ι → (ZMod 101 → ℤ) → Prop} {VB VC VD : ι → Set (Fin 49 → ℤ)}
    (hcover : ∀ b c d : ZMod 101 → ℤ, (∀ x, b x = 1 ∨ b x = -1) → (∀ x, c x = 1 ∨ c x = -1) →
      (∀ x, d x = 1 ∨ d x = -1) → ∑ x, b x = 3 → ∑ x, c x = 13 → ∑ x, d x = 15 →
      ∃ i ∈ I, WB i b ∧ WC i c ∧ WD i d)
    (hB : ∀ i ∈ I, VecComplete 3 (WB i) (VB i)) (hC : ∀ i ∈ I, VecComplete 13 (WC i) (VC i))
    (hD : ∀ i ∈ I, VecComplete 15 (WD i) (VD i))
    (hempty : ∀ i ∈ I, EmptyJoinVec a (VB i) (VC i) (VD i)) :
    ¬ ∃ b c d, SkewGSQuad 101 a b c d := by
  rw [skew404_search_iff]
  rintro ⟨b, c, d, h⟩
  exact no_searchHit_of_empty_family I hB hC hD hempty
    ⟨b, c, d, h, hcover b c d h.hb h.hc h.hd h.sum_b h.sum_c h.sum_d⟩

end order404

/-! ### Small lengths: complete pools that the kernel can check

A pool is given as a list of lists of integers. `poolCheck` runs over all `2 ^ n` sign patterns. -/

namespace Small

open HC.Cert (ofMask ofMask_pm)

/-- The set of vectors written in a list. -/
def poolOf (m : ℕ) (L : List (List ℤ)) : Set (Fin m → ℤ) := {v | List.ofFn v ∈ L}

/-- Row sum of a mask, over the first `i` entries. -/
def rowAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => rowAux k i + (if k.testBit i then -1 else 1)

/-- Autocorrelations of a mask at lags `1, ..., m`, computed with `T3.agree`. -/
def lagList (n m k : ℕ) : List ℤ := (List.range m).map fun i => 2 * (T3.agree n k (i + 1) : ℤ) - (n : ℤ)

/-- `p` holds at `acc + k` for every `k < 2 ^ j`; recursion of depth `j`. -/
def allMasks (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, acc => p acc
  | j + 1, acc => allMasks p j acc && allMasks p j (acc + 2 ^ j)

/-- Every sign pattern of length `n` with row sum `r` has its vector in `L`. -/
def poolCheck (n m : ℕ) (r : ℤ) (L : List (List ℤ)) : Bool :=
  allMasks (fun k => !(rowAux k n == r) || L.elem (lagList n m k)) n 0

/-- No triple from the lists cancels with the mask `ka`. -/
def joinCheck (n m ka : ℕ) (LB LC LD : List (List ℤ)) : Bool :=
  LB.all fun u => LC.all fun v => LD.all fun w => !((List.range m).all fun i =>
    (lagList n m ka).getD i 0 + u.getD i 0 + v.getD i 0 + w.getD i 0 == 0)

theorem allMasks_spec {p : ℕ → Bool} {j acc : ℕ} (h : allMasks p j acc = true) :
    ∀ k < 2 ^ j, p (acc + k) = true := by
  induction j generalizing acc with
  | zero => intro k hk; obtain rfl : k = 0 := by simpa using hk
            simpa [allMasks] using h
  | succ j ih =>
    simp only [allMasks, Bool.and_eq_true] at h
    intro k hk
    rw [pow_succ] at hk
    by_cases hlt : k < 2 ^ j
    · exact ih h.1 k hlt
    · have := ih h.2 (k - 2 ^ j) (by omega)
      rwa [show acc + 2 ^ j + (k - 2 ^ j) = acc + k by omega] at this

variable {n : ℕ} [NeZero n] {m : ℕ}

theorem sum_ofMask (k : ℕ) : ∑ x, ofMask n k x = rowAux k n := by
  have h : ∀ i, rowAux k i = ∑ x ∈ Finset.range i, (if k.testBit x then (-1 : ℤ) else 1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Finset.sum_range_succ, ← ih]; rfl
  rw [h, ← T3.sum_zmod_eq_sum_range]; rfl

theorem ofFn_lagVec (k : ℕ) : List.ofFn (lagVec m (ofMask n k)) = lagList n m k := by
  apply List.ext_getElem
  · simp [lagList]
  · intro i h1 h2
    simp only [List.getElem_ofFn, lagVec, lagList, List.getElem_map, List.getElem_range]
    exact T3.paf_ofMask n k (i + 1)

/-- Every `±1` sequence is `ofMask n k` for some `k < 2 ^ n`. -/
theorem exists_mask (f : ZMod n → ℤ) (hf : ∀ x, f x = 1 ∨ f x = -1) : ∃ k < 2 ^ n, ofMask n k = f := by
  refine ⟨Nat.ofBits fun i : Fin n => decide (f ((i.val : ℕ) : ZMod n) = -1), Nat.ofBits_lt_two_pow _, ?_⟩
  funext x
  simp only [ofMask, Nat.testBit_ofBits_lt _ _ (ZMod.val_lt x), ZMod.natCast_zmod_val]
  rcases hf x with h | h <;> simp [h]

/-- The kernel check gives completeness with no window (so also for every window). -/
theorem vecComplete_of_check {r : ℤ} {L : List (List ℤ)} (h : poolCheck n m r L = true)
    (W : (ZMod n → ℤ) → Prop) : VecComplete r W (poolOf m L) := by
  intro f hf hr _
  obtain ⟨k, hk, rfl⟩ := exists_mask f hf
  have := allMasks_spec h k hk
  rw [sum_ofMask] at hr
  simp only [zero_add, hr, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
  show List.ofFn _ ∈ L
  rw [ofFn_lagVec]
  exact List.elem_iff.mp this

theorem emptyJoin_of_check {ka : ℕ} {LB LC LD : List (List ℤ)} (h : joinCheck n m ka LB LC LD = true) :
    EmptyJoinVec (ofMask n ka) (poolOf m LB) (poolOf m LC) (poolOf m LD) := by
  intro u hu v hv w hw hall
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hu) _ hv) _ hw
  rw [Bool.not_eq_true', ← Bool.not_eq_true] at h1
  refine h1 (List.all_eq_true.mpr fun i hi => ?_)
  have hi' : i < m := List.mem_range.mp hi
  have := hall ⟨i, hi'⟩
  rw [← ofFn_lagVec]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi'] using this

/-! #### `n = 3`: a real solution exists, so "no triple" fails -/

/-- A real hit at `n = 3` (order 12): `a = ++-`, `b = +++`, `c = d = ++-`, row sums 3, 1, 1. -/
theorem hit_three : Hit 3 1 3 1 1 (ofMask 3 4) (ofMask 3 0) (ofMask 3 4) (ofMask 3 4) :=
  ⟨ofMask_pm 3 _, ofMask_pm 3 _, ofMask_pm 3 _, ofMask_pm 3 _, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun k h1 h2 => by
      obtain rfl : k = 1 := by omega
      decide +kernel⟩

/-- **Control 1.** The pools `{(3)}`, `{(-1)}`, `{(-1)}` are complete at `n = 3`, and "no triple" is FALSE for
`a = ++-`, as it must be since `hit_three` is a hit. -/
theorem join_three_not_empty :
    VecComplete (n := 3) 3 (fun _ => True) (poolOf 1 [[3]]) ∧
    VecComplete (n := 3) 1 (fun _ => True) (poolOf 1 [[-1]]) ∧
    ¬ EmptyJoinVec (ofMask 3 4) (poolOf 1 [[3]]) (poolOf 1 [[-1]]) (poolOf 1 [[-1]]) := by
  have h3 : VecComplete (n := 3) 3 (fun _ => True) (poolOf 1 [[3]]) :=
    vecComplete_of_check (by decide +kernel) _
  have h1 : VecComplete (n := 3) 1 (fun _ => True) (poolOf 1 [[-1]]) :=
    vecComplete_of_check (by decide +kernel) _
  exact ⟨h3, h1, fun he => no_hit_of_empty_join_vec h3 h1 h1 he
    ⟨_, _, _, hit_three, trivial, trivial, trivial⟩⟩

/-- The kernel check itself also refuses this join. -/
example : joinCheck 3 1 4 [[3]] [[-1]] [[-1]] = false := by decide +kernel

/-- **Control 2: completeness cannot be dropped.** With a pool that misses one vector (here an empty pool for
`b`), "no triple" is true and a hit exists all the same. This is the situation of a random sample. -/
theorem incomplete_pools_prove_nothing :
    EmptyJoinVec (ofMask 3 4) (poolOf 1 []) (poolOf 1 [[-1]]) (poolOf 1 [[-1]]) ∧
    ∃ b c d, Hit 3 1 3 1 1 (ofMask 3 4) b c d :=
  ⟨emptyJoin_of_check (by decide +kernel), _, _, _, hit_three⟩

/-- The completeness check refuses that empty pool. -/
example : poolCheck 3 1 3 [] = false := by decide +kernel

/-! #### `n = 11`: the theorem is used to show that one first block has no completion

`n = 3` and `n = 5` cannot serve here: a short script (not Lean) finds a completion for every skew first block at
`n = 3, 5, 7, 9`. At `n = 11` it finds none for 10 of the 32 skew first blocks. One of them is `++++++-----`. -/

/-- All autocorrelation vectors (lags 1 to 5) of `±1` sequences of length 11 with row sum 3. -/
def pool11_3 : List (List ℤ) :=
  [[-5, -1, 7, -5, 3], [-5, 3, -1, -1, 3], [-5, 3, -1, 3, -1], [-5, 7, -5, 3, -1], [-1, -5, 3, 3, -1],
   [-1, -5, 3, 7, -5], [-1, -1, -5, 3, 3], [-1, -1, -1, -1, 3], [-1, -1, -1, 3, -1], [-1, -1, 3, -5, 3],
   [-1, -1, 3, -1, -1], [-1, 3, -1, -1, -1], [-1, 3, 3, -5, -1], [3, -5, -5, -1, 7], [3, -5, -1, 3, -1],
   [3, -1, -5, -1, 3], [3, -1, -1, -1, -1], [3, -1, 3, -1, -5], [3, 3, -1, -1, -5], [7, 3, -1, -5, -5]]

/-- The same for row sum 5. -/
def pool11_5 : List (List ℤ) :=
  [[-1, -1, 3, 7, -1], [-1, -1, 7, -1, 3], [-1, 3, -1, 3, 3], [-1, 3, 3, -1, 3], [-1, 7, -1, 3, -1],
   [3, -1, -1, -1, 7], [3, -1, -1, 3, 3], [3, -1, 3, 3, -1], [3, 3, 3, -1, -1], [7, 3, -1, -1, -1]]

theorem complete_11_3 : VecComplete (n := 11) 3 (fun _ => True) (poolOf 5 pool11_3) :=
  vecComplete_of_check (by decide +kernel) _

theorem complete_11_5 : VecComplete (n := 11) 5 (fun _ => True) (poolOf 5 pool11_5) :=
  vecComplete_of_check (by decide +kernel) _

/-- The first block `++++++-----` is a `±1` sequence of skew type, so the next theorem is not empty talk. -/
theorem skew_11 : ofMask 11 1984 0 = 1 ∧ ∀ x : ZMod 11, x ≠ 0 → ofMask 11 1984 (-x) = -ofMask 11 1984 x := by
  decide +kernel

/-- `no_hit_of_empty_join_vec` in use: `++++++-----` has no hit with row sums 3, 3, 5. -/
theorem no_hit_11 : ¬ ∃ b c d, Hit 11 5 3 3 5 (ofMask 11 1984) b c d := by
  rintro ⟨b, c, d, h⟩
  exact no_hit_of_empty_join_vec complete_11_3 complete_11_3 complete_11_5
    (emptyJoin_of_check (by decide +kernel)) ⟨b, c, d, h, trivial, trivial, trivial⟩

/-- 43 is a sum of three squares only as `3² + 3² + 5²`. -/
theorem three_sq_43 {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 43) :
    (x.natAbs, y.natAbs, z.natAbs) ∈ [(3, 3, 5), (3, 5, 3), (5, 3, 3)] := by
  have key : ∀ u < 7, ∀ v < 7, ∀ w < 7, (u * u + v * v + w * w != 43 || List.elem (u, v, w)
      [(3, 3, 5), (3, 5, 3), (5, 3, 3)]) = true := by decide +kernel
  have hN : x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs = 43 := by
    zify; simp only [← sq, sq_abs]; exact h
  have := key x.natAbs (by nlinarith) y.natAbs (by nlinarith) z.natAbs (by nlinarith)
  rw [hN] at this
  exact List.elem_iff.mp (by simpa using this)

/-- **Control 3: a true negative.** The skew first block `++++++-----` of length 11 starts NO skew
Goethals-Seidel quadruple, whatever the row sums. (Order 44 itself is a skew order, see `HC.T3.skew_table_352`:
this is about one first block, not about the order.) -/
theorem no_quad_11 : ¬ ∃ b c d, SkewGSQuad 11 (ofMask 11 1984) b c d := by
  rintro ⟨b, c, d, h⟩
  obtain ⟨b', hb, pb, sb⟩ := exists_sign b h.hb
  obtain ⟨c', hc, pc, sc⟩ := exists_sign c h.hc
  obtain ⟨d', hd, pd, sd⟩ := exists_sign d h.hd
  have hlag : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → paf (ofMask 11 1984) (k : ZMod 11) + paf b' (k : ZMod 11)
      + paf c' (k : ZMod 11) + paf d' (k : ZMod 11) = 0 := by
    intro k h1 h2
    rw [pb, pc, pd]
    refine h.paf_sum _ fun h0 => ?_
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k 11).mp h0)
    omega
  have hsq : (∑ x, b x) ^ 2 + (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 43 := by
    have := h.sum_sq; push_cast at this; linarith
  have hr := three_sq_43 hsq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rw [e1] at sb <;> rw [e2] at sc <;> rw [e3] at sd
  · exact no_hit_11 ⟨b', c', d', h.ha, hb, hc, hd, h.a_zero, h.a_skew, sb, sc, sd, hlag⟩
  · exact no_hit_11 ⟨b', d', c', h.ha, hb, hd, hc, h.a_zero, h.a_skew, sb, sd, sc,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩
  · exact no_hit_11 ⟨c', d', b', h.ha, hc, hd, hb, h.a_zero, h.a_skew, sc, sd, sb,
      fun k h1 h2 => by linarith [hlag k h1 h2]⟩

end Small

end Skew404
end HC
