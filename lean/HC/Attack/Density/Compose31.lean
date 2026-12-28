/-
Lemma 3.1 of C. Young, "A Positive Lower Density of Real Hadamard Orders", hexagonmath 2612.08633 v1, pp. 3-4.
A known, published result; this file is a port of it.

Statement of the paper. Let `q` be an odd prime and `ℓ, c` positive integers with `ℓ ≥ 3 c`. Put `r = ℓ - c`,
`t = (q + 1) ℓ`, `a = t - 2 c`, `N = t - c`, `d = lcm(c, r)`. For `j = ℓ, a, r, c` let `H_j` be a Hadamard matrix of
order `s j`, divided into `j × j` blocks of side `s`. If the blocks of `H_ℓ` commute with those of `H_r` and the
blocks of `H_a` with those of `H_c`, then `R(2 s N, 4 d)` holds.

Construction.
* `calW P K` is the matrix (3.2), `[[P^, K^], [K^ᵀ, -P^ᵀ]]`, where `P^` acts on `(z, h)` and fixes `i`, and `K^` acts
  on `(i, h)` and fixes `z`. It has row Gram matrix `(v + w) I` when the blocks of `P` and `K` commute.
* The base labels are `A`, `B` (`a` labels each), `E`, `F` (`c` labels each). `A ∪ E ∪ F` is divided into `q + 1` groups
  of `ℓ` points, with `E` and `F` in the first one. Each group carries a list of `ℓ` sets of size `c` in which every
  point occurs `c` times. Hall's theorem turns a list into bijections.
* Two large matrices `𝒲(C ⊗ H_ℓ, I ⊗ H_r)`, with `C` the Paley conference matrix of `q`: a row at position `z` sees all
  the labels of `A ∪ E ∪ F` (or of `B ∪ E ∪ F`) except the set listed at `z`.
* Two copies of the smaller matrix `𝒲(H_a, I ⊗ H_c)`: a top row sees `A` and one listed subset of `B`, a bottom row
  sees `B` and one listed subset of `A`.
* The rows of the direct sum are paired so that each pair sees every label once; the third rule of Lemma 2.1 ends.

Index types.
* `Pt c m = (Bool × Fin c) ⊕ Fin m`, `m = ℓ - 2 c`: the `ℓ` points (and positions) of a group. In the first group
  `inl (false, k)` is in `E`, `inl (true, k)` in `F`, `inr k` in `A`.
* `Pos q c m = Option (ZMod q) × Pt c m`: the `t` positions; the first group is `none`.
* `Core q c m = (ZMod q × Pt c m) ⊕ Fin m`: the `a` points of `A` (or of `B`).
* `Lab q c m = (Bool × Core q c m) ⊕ (Bool × Fin c)`: the `2 N` base labels, `A`, `B`, then `E`, `F`.
"Row `x` sees label `b` exactly once" is written: the sum of the squares of the entries of row `x` on the columns
with label `b` is `1` (the entries are `0`, `1`, `-1`).
-/
import HC.Attack.Density.RCalculus
import HC.Attack.Density.QuatBlocks

open Matrix
open scoped Kronecker

namespace HC.Density.Compose31

/-! ### Pairing with a label map (Lemma 2.1 (3), p. 2) -/

/-- Entries `0`, `1`, `-1` whose squares sum to `1`: exactly one of them is not zero. -/
theorem existsUnique_of_sum_sq {T : Type*} [Fintype T] {g : T → ℤ} (h : ∀ t, g t = 0 ∨ g t = 1 ∨ g t = -1)
    (hs : ∑ t, g t ^ 2 = 1) : ∃! t, g t ≠ 0 := by
  classical
  have h1 : ∀ t, g t ^ 2 = if g t ≠ 0 then 1 else 0 := fun t => by
    rcases h t with h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_boole] at hs
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (by exact_mod_cast hs)
  have hm : ∀ u, g u ≠ 0 ↔ u = t := fun u => by
    rw [← Finset.mem_singleton, ← ht, Finset.mem_filter]
    simp
  exact ⟨t, (hm t).2 rfl, fun u hu => (hm u).1 hu⟩

/-- The third rule of Lemma 2.1 (p. 2), with the labels of the columns given by a map `lab`: weight `n`, `2 n` labels,
`b` columns for each label, rows in pairs, and each pair sees each label exactly once. -/
theorem hasR_of_labels {ρ Col L : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype Col] [Fintype L] [DecidableEq L]
    {n b : ℕ} {W : Matrix (ρ × Bool) Col ℤ} (lab : Col → L) (hL : Fintype.card L = 2 * n)
    (hρ : Fintype.card ρ * 2 = 2 * n * b) (hfib : ∀ c, (∑ y, if lab y = c then 1 else 0) = b)
    (entry : ∀ x y, W x y = 0 ∨ W x y = 1 ∨ W x y = -1)
    (gram : W * Wᵀ = (n : ℤ) • (1 : Matrix (ρ × Bool) (ρ × Bool) ℤ))
    (pair : ∀ i c, (∑ j : Bool, ∑ y, if lab y = c then W (i, j) y ^ 2 else 0) = 1) : HasR (2 * n) b := by
  classical
  have hcard : ∀ c, Fintype.card {y // lab y = c} = b := fun c => by
    rw [Fintype.card_subtype, ← hfib c, Finset.card_filter]
  let e : (c : L) → Fin b ≃ {y // lab y = c} := fun c => (Fintype.equivFinOfCardEq (hcard c)).symm
  let E : L × Fin b ≃ Col :=
    ((Equiv.sigmaEquivProd L (Fin b)).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv lab)
  have hE : ∀ c p, lab (E (c, p)) = c := fun c p => (e c p).2
  have hsum : ∀ (i : ρ) (c : L) (j : Bool), (∑ y, if lab y = c then W (i, j) y ^ 2 else 0) =
      ∑ p, W (i, j) (E (c, p)) ^ 2 := by
    intro i c j
    rw [← E.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single c]
    · exact Finset.sum_congr rfl fun p _ => by rw [hE, ite_eq_left rfl]
    · intro c' hc'
      exact Finset.sum_eq_zero fun p _ => by rw [hE, ite_eq_right hc']
  have hR : IsR (pairR (W.submatrix id E)) := by
    refine isR_of_pairs hL (fun x y => entry _ _) ?_ fun i c => ?_
    · rw [transpose_submatrix, submatrix_mul_equiv, gram, submatrix_id_id]
    · refine existsUnique_of_sum_sq (g := fun jp : Bool × Fin b => W (i, jp.1) (E (c, jp.2)))
        (fun jp => entry _ _) ?_
      rw [Fintype.sum_prod_type, ← pair i c]
      exact Finset.sum_congr rfl fun j _ => (hsum i c j).symm
  have hrow : Fintype.card (Fin (2 * n * b)) = Fintype.card (ρ × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, hρ]
  have hlab : Fintype.card (Fin (2 * n)) = Fintype.card L := by rw [Fintype.card_fin, hL]
  exact ⟨_, hR.reindex (Fintype.equivOfCardEq hrow) (Fintype.equivOfCardEq hlab) (Equiv.refl _)⟩

/-! ### Lists of sets and bijections (p. 3) -/

/-- "For any list of `m` sets on `m` points, all of size `j` and with each point used `j` times, there are `j`
bijections from positions to points whose values at each position give its set" (p. 3). -/
theorem exists_bijections {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X = Fintype.card Y) (j : ℕ) (S : X → Finset Y) (h1 : ∀ x, (S x).card = j)
    (h2 : ∀ y, (Finset.univ.filter fun x => y ∈ S x).card = j) :
    ∃ f : Fin j → X → Y, (∀ u, Function.Bijective (f u)) ∧
      ∀ x y, (∑ u, if f u x = y then (1 : ℤ) else 0) = if y ∈ S x then 1 else 0 := by
  induction j generalizing S with
  | zero =>
    refine ⟨fun u => u.elim0, fun u => u.elim0, fun x y => ?_⟩
    simp [Finset.card_eq_zero.1 (h1 x)]
  | succ j ih =>
    have hall : ∀ s : Finset X, s.card ≤ (s.biUnion S).card := by
      intro s
      refine Nat.le_of_mul_le_mul_right (Finset.card_mul_le_card_mul (fun x y => y ∈ S x)
        (m := j + 1) (n := j + 1) (fun x hx => ?_) fun y _ => ?_) (Nat.succ_pos j)
      · rw [← h1 x]
        refine Finset.card_le_card fun y hy => ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x, hx, hy⟩, hy⟩
      · rw [← h2 y]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
    obtain ⟨f, hf, hfS⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective S).1 hall
    have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hXY⟩
    obtain ⟨f', hf', hs⟩ := ih (fun x => (S x).erase (f x))
      (fun x => by rw [Finset.card_erase_of_mem (hfS x), h1, Nat.add_sub_cancel]) (fun y => by
        obtain ⟨x₀, rfl⟩ := hfb.2 y
        have he : (Finset.univ.filter fun x => f x₀ ∈ (S x).erase (f x)) =
            (Finset.univ.filter fun x => f x₀ ∈ S x).erase x₀ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, hf.eq_iff,
            eq_comm]
        rw [he, Finset.card_erase_of_mem (a := x₀) (s := Finset.univ.filter fun x => f x₀ ∈ S x)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfS x₀⟩), h2, Nat.add_sub_cancel])
    refine ⟨Fin.cons f f', fun u => ?_, fun x y => ?_⟩
    · refine Fin.cases ?_ (fun u => ?_) u
      · exact hfb
      · exact hf' u
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs, Finset.mem_erase]
      by_cases h : f x = y
      · subst h
        simp [hfS x]
      · simp [h, Ne.symm h]

/-- The cyclic intervals of size `c`, one for each starting point (p. 3). -/
theorem exists_intervals {X : Type*} [Fintype X] [DecidableEq X] {c : ℕ} (h0 : 0 < Fintype.card X)
    (hc : c ≤ Fintype.card X) :
    ∃ S : X → Finset X, (∀ x, (S x).card = c) ∧ ∀ y, (Finset.univ.filter fun x => y ∈ S x).card = c := by
  have : NeZero (Fintype.card X) := ⟨h0.ne'⟩
  let e : X ≃ ZMod (Fintype.card X) := Fintype.equivOfCardEq (ZMod.card _).symm
  let I : Finset (ZMod (Fintype.card X)) := (Finset.range c).image fun v : ℕ => (v : ZMod (Fintype.card X))
  have hI : I.card = c := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro v hv w hw h
    have hv' := Finset.mem_range.1 (Finset.mem_coe.1 hv)
    have hw' := Finset.mem_range.1 (Finset.mem_coe.1 hw)
    have h3 := congrArg ZMod.val h
    simpa only [ZMod.val_cast_of_lt (lt_of_lt_of_le hv' hc), ZMod.val_cast_of_lt (lt_of_lt_of_le hw' hc)]
      using h3
  refine ⟨fun x => Finset.univ.filter fun y => e y - e x ∈ I, fun x => ?_, fun y => ?_⟩
  · rw [← hI]
    exact Finset.card_equiv (e.trans (Equiv.subRight (e x))) fun y => by simp
  · rw [← hI]
    exact Finset.card_equiv (e.trans (Equiv.subLeft (e y))) fun x => by simp

/-- The points of a group; in the first group `inl (false, ·)` is `E` and `inl (true, ·)` is `F`. -/
abbrev Pt (c m : ℕ) : Type := (Bool × Fin c) ⊕ Fin m

/-- The positions of a large matrix: a group and a position in it. The first group is `none`. -/
abbrev Pos (q c m : ℕ) : Type := Option (ZMod q) × Pt c m

/-- The points of `A`: those of the other groups, and those of the first group outside `E` and `F`. -/
abbrev Core (q c m : ℕ) : Type := (ZMod q × Pt c m) ⊕ Fin m

/-- The base labels: `inl (false, ·)` is `A`, `inl (true, ·)` is `B`,
`inr (false, ·)` is `E`, `inr (true, ·)` is `F`. -/
abbrev Lab (q c m : ℕ) : Type := (Bool × Core q c m) ⊕ (Bool × Fin c)

/-- Decidable equality of positions, named so that instance search stays small on the composite index types. -/
instance decEqPos (q c m : ℕ) : DecidableEq (Pos q c m) := fun a b => instDecidableEqProd a b

/-- Decidable equality of the points of `A`. -/
instance decEqCore (q c m : ℕ) : DecidableEq (Core q c m) := fun a b => instDecidableEqSum a b

/-- Decidable equality of the base labels. -/
instance decEqLab (q c m : ℕ) : DecidableEq (Lab q c m) := fun a b => instDecidableEqSum a b

/-- A point of `A` as a point of `A ∪ E ∪ F`. -/
def core {q c m : ℕ} : Core q c m → Pos q c m
  | Sum.inl (j, p) => (some j, p)
  | Sum.inr k => (none, Sum.inr k)

/-- The listed sets of each group (p. 3): `E` and `F`, `c` times each, then the intervals `J` on the other points of
the first group; the intervals `U` in every other group. -/
def sets {q c m : ℕ} (U : Pt c m → Finset (Pt c m)) (J : Fin m → Finset (Fin m)) :
    Option (ZMod q) → Pt c m → Finset (Pt c m)
  | some _, p => U p
  | none, Sum.inl (e, _) => Finset.univ.image fun k => Sum.inl (e, k)
  | none, Sum.inr k => (J k).image Sum.inr

/-- The list of subsets of `A` obtained by deleting the copies of `E` and `F` (p. 3). -/
def coreSets {q c m : ℕ} (U : Pt c m → Finset (Pt c m)) (J : Fin m → Finset (Fin m)) :
    Core q c m → Finset (Core q c m)
  | Sum.inl (j, p) => (U p).image fun p' => Sum.inl (j, p')
  | Sum.inr k => (J k).image Sum.inr

theorem mem_coreSets {q c m : ℕ} (U : Pt c m → Finset (Pt c m)) (J : Fin m → Finset (Fin m)) (x y : Core q c m) :
    y ∈ coreSets U J x ↔ (core x).1 = (core y).1 ∧ (core y).2 ∈ sets (q := q) U J (core x).1 (core x).2 := by
  rcases x with ⟨j, p⟩ | k <;> rcases y with ⟨j', p'⟩ | k' <;> simp [coreSets, sets, core]
  exact and_comm

theorem sets_card {q c m : ℕ} {U : Pt c m → Finset (Pt c m)} {J : Fin m → Finset (Fin m)}
    (hU : ∀ p, (U p).card = c) (hJ : ∀ k, (J k).card = c) (g : Option (ZMod q)) (p : Pt c m) :
    (sets U J g p).card = c := by
  rcases g with _ | j
  · rcases p with ⟨e, k⟩ | k
    · refine (Finset.card_image_of_injective _ fun k k' h => ?_).trans (by simp)
      simpa using h
    · exact (Finset.card_image_of_injective _ Sum.inr_injective).trans (hJ k)
  · exact hU p

theorem sets_degree {q c m : ℕ} {U : Pt c m → Finset (Pt c m)} {J : Fin m → Finset (Fin m)}
    (hU : ∀ p, (Finset.univ.filter fun p' => p ∈ U p').card = c)
    (hJ : ∀ k, (Finset.univ.filter fun k' => k ∈ J k').card = c) (g : Option (ZMod q)) (p : Pt c m) :
    (Finset.univ.filter fun p' => p ∈ sets U J g p').card = c := by
  rcases g with _ | j
  · rcases p with ⟨e, k⟩ | k
    · have h : (Finset.univ.filter fun p' => (Sum.inl (e, k) : Pt c m) ∈ sets (q := q) U J none p') =
          Finset.univ.image fun k' : Fin c => (Sum.inl (e, k') : Pt c m) := by
        ext p'
        rw [Finset.mem_filter]
        rcases p' with ⟨e', k'⟩ | k' <;> simp [sets, eq_comm]
      rw [h, Finset.card_image_of_injective _ fun k k' h => by simpa using h]
      simp
    · have h : (Finset.univ.filter fun p' => (Sum.inr k : Pt c m) ∈ sets (q := q) U J none p') =
          (Finset.univ.filter fun k' => k ∈ J k').image Sum.inr := by
        ext p'
        rw [Finset.mem_filter]
        rcases p' with ⟨e', k'⟩ | k' <;> simp [sets]
      rw [h, Finset.card_image_of_injective _ Sum.inr_injective, hJ]
  · exact hU p

theorem coreSets_card {q c m : ℕ} {U : Pt c m → Finset (Pt c m)} {J : Fin m → Finset (Fin m)}
    (hU : ∀ p, (U p).card = c) (hJ : ∀ k, (J k).card = c) (x : Core q c m) : (coreSets U J x).card = c := by
  rcases x with ⟨j, p⟩ | k
  · refine (Finset.card_image_of_injective _ fun p p' h => ?_).trans (hU p)
    simpa using h
  · exact (Finset.card_image_of_injective _ Sum.inr_injective).trans (hJ k)

theorem coreSets_degree {q c m : ℕ} [NeZero q] {U : Pt c m → Finset (Pt c m)} {J : Fin m → Finset (Fin m)}
    (hU : ∀ p, (Finset.univ.filter fun p' => p ∈ U p').card = c)
    (hJ : ∀ k, (Finset.univ.filter fun k' => k ∈ J k').card = c) (y : Core q c m) :
    (Finset.univ.filter fun x => y ∈ coreSets U J x).card = c := by
  rcases y with ⟨j, p⟩ | k
  · have h : (Finset.univ.filter fun x => (Sum.inl (j, p) : Core q c m) ∈ coreSets U J x) =
        (Finset.univ.filter fun p' => p ∈ U p').image fun p' => (Sum.inl (j, p') : Core q c m) := by
      ext x
      rw [Finset.mem_filter]
      rcases x with ⟨j', p'⟩ | k'
      · simp only [coreSets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨a, ha, h⟩ <;> cases h <;> exact ⟨_, ha, rfl⟩
      · simp [coreSets]
    rw [h, Finset.card_image_of_injective _ fun p p' h => by simpa using h, hU]
  · have h : (Finset.univ.filter fun x => (Sum.inr k : Core q c m) ∈ coreSets U J x) =
        (Finset.univ.filter fun k' => k ∈ J k').image Sum.inr := by
      ext x
      rw [Finset.mem_filter]
      rcases x with ⟨j', p'⟩ | k' <;> simp [coreSets]
    rw [h, Finset.card_image_of_injective _ Sum.inr_injective, hJ]

/-- The `r` bijections of each group for the complements of the listed sets (p. 3, "The two larger matrices"). -/
theorem exists_groupBijections {q c m r : ℕ} (hr : r + c = 2 * c + m) {U : Pt c m → Finset (Pt c m)}
    {J : Fin m → Finset (Fin m)} (hU : ∀ p, (U p).card = c) (hJ : ∀ k, (J k).card = c)
    (hU' : ∀ p, (Finset.univ.filter fun p' => p ∈ U p').card = c)
    (hJ' : ∀ k, (Finset.univ.filter fun k' => k ∈ J k').card = c) :
    ∃ ψ : Option (ZMod q) → Fin r → Pt c m → Pt c m, (∀ g u, Function.Bijective (ψ g u)) ∧
      ∀ g p p', (∑ u, if ψ g u p = p' then (1 : ℤ) else 0) = if p' ∈ sets U J g p then 0 else 1 := by
  have hcard : Fintype.card (Pt c m) = r + c := by
    rw [hr]
    simp
  have key : ∀ g : Option (ZMod q), ∃ f : Fin r → Pt c m → Pt c m, (∀ u, Function.Bijective (f u)) ∧
      ∀ p p', (∑ u, if f u p = p' then (1 : ℤ) else 0) = if p' ∈ (sets U J g p)ᶜ then 1 else 0 := by
    intro g
    refine exists_bijections rfl r (fun p => (sets U J g p)ᶜ) (fun p => ?_) fun p => ?_
    · rw [Finset.card_compl, sets_card hU hJ, hcard, Nat.add_sub_cancel]
    · have h : (Finset.univ.filter fun p' => p ∈ (sets U J g p')ᶜ) =
          (Finset.univ.filter fun p' => p ∈ sets U J g p')ᶜ := by
        ext p'
        simp
      rw [h, Finset.card_compl, sets_degree hU' hJ', hcard, Nat.add_sub_cancel]
  choose ψ h1 h2 using key
  refine ⟨ψ, h1, fun g p p' => ?_⟩
  rw [h2]
  by_cases h : p' ∈ sets U J g p <;> simp [h]

/-! ### The block identity (3.2) (p. 3) -/

section blocks

variable {Z I S : Type*}

/-- `P^`: acts on `(z, h)` and fixes `i`. -/
def hatP [DecidableEq I] (P : Matrix (Z × S) (Z × S) ℤ) : Matrix (Z × I × S) (Z × I × S) ℤ :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then P (x.1, x.2.2) (y.1, y.2.2) else 0

/-- `K^`: acts on `(i, h)` and fixes `z`. -/
def hatK [DecidableEq Z] (K : Matrix (I × S) (I × S) ℤ) : Matrix (Z × I × S) (Z × I × S) ℤ :=
  Matrix.of fun x y => if x.1 = y.1 then K x.2 y.2 else 0

/-- The matrix `𝒲(P, K)` of (3.2). The first index says which half: `false` is the top, or the left. -/
def calW [DecidableEq Z] [DecidableEq I] (P : Matrix (Z × S) (Z × S) ℤ) (K : Matrix (I × S) (I × S) ℤ) :
    Matrix (Bool × Z × I × S) (Bool × Z × I × S) ℤ :=
  (fromBlocks (hatP P) (hatK K) (hatK K)ᵀ (-(hatP P)ᵀ)).submatrix
    (Equiv.boolProdEquivSum _) (Equiv.boolProdEquivSum _)

variable [Fintype Z] [Fintype I] [Fintype S] [DecidableEq Z] [DecidableEq I]

/-- "Thus `P^` and `K^` commute if the blocks commute across the two inputs" (p. 3). -/
theorem hat_comm {P : Matrix (Z × S) (Z × S) ℤ} {K : Matrix (I × S) (I × S) ℤ} (h : BlocksCommute P K) :
    (hatP P * hatK K : Matrix (Z × I × S) (Z × I × S) ℤ) = hatK K * hatP P := by
  ext ⟨z, i, s⟩ ⟨z', i', s'⟩
  have h1 := congrFun (congrFun (h z z' i i') s) s'
  simp only [Matrix.mul_apply, blk_apply] at h1
  simp only [Matrix.mul_apply, hatP, hatK, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
    zero_mul, mul_zero]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_comm] using h1

omit [Fintype Z] [Fintype I] [Fintype S] [DecidableEq Z] in
/-- `P^` is the block diagonal matrix with one copy of `P` for each `i`. -/
theorem hatP_eq (P : Matrix (Z × S) (Z × S) ℤ) : (hatP P : Matrix (Z × I × S) (Z × I × S) ℤ) =
    (blockDiagonal fun _ : I => P).submatrix
      ((Equiv.prodCongr (Equiv.refl Z) (Equiv.prodComm I S)).trans (Equiv.prodAssoc Z S I).symm)
      ((Equiv.prodCongr (Equiv.refl Z) (Equiv.prodComm I S)).trans (Equiv.prodAssoc Z S I).symm) :=
  rfl

omit [Fintype Z] [Fintype I] [Fintype S] [DecidableEq I] in
/-- `K^` is the block diagonal matrix with one copy of `K` for each `z`. -/
theorem hatK_eq (K : Matrix (I × S) (I × S) ℤ) : (hatK K : Matrix (Z × I × S) (Z × I × S) ℤ) =
    (blockDiagonal fun _ : Z => K).submatrix (Equiv.prodComm Z (I × S)) (Equiv.prodComm Z (I × S)) :=
  rfl

omit [Fintype Z] [Fintype I] [Fintype S] [DecidableEq Z] in
theorem hatP_transpose (P : Matrix (Z × S) (Z × S) ℤ) :
    (hatP P : Matrix (Z × I × S) (Z × I × S) ℤ)ᵀ = hatP Pᵀ := by
  ext x y
  simp only [hatP, transpose_apply, Matrix.of_apply, eq_comm]

omit [Fintype Z] [Fintype I] [Fintype S] [DecidableEq I] in
theorem hatK_transpose (K : Matrix (I × S) (I × S) ℤ) :
    (hatK K : Matrix (Z × I × S) (Z × I × S) ℤ)ᵀ = hatK Kᵀ := by
  ext x y
  simp only [hatK, transpose_apply, Matrix.of_apply, eq_comm]

/-- A block diagonal matrix with every block `v I` is `v I`. -/
theorem blockDiagonal_smul_one {A B : Type*} [DecidableEq A] [DecidableEq B] (v : ℤ) :
    (blockDiagonal fun _ : B => v • (1 : Matrix A A ℤ)) = v • 1 := by
  rw [← blockDiagonal_one, ← blockDiagonal_smul]
  rfl

theorem hatP_mul [DecidableEq S] {P P' : Matrix (Z × S) (Z × S) ℤ} {v : ℤ} (h : P * P' = v • 1) :
    (hatP P * hatP P' : Matrix (Z × I × S) (Z × I × S) ℤ) = v • 1 := by
  rw [hatP_eq, hatP_eq, submatrix_mul_equiv, ← blockDiagonal_mul, h, blockDiagonal_smul_one, smul_one_submatrix]

theorem hatK_mul [DecidableEq S] {K K' : Matrix (I × S) (I × S) ℤ} {w : ℤ} (h : K * K' = w • 1) :
    (hatK K * hatK K' : Matrix (Z × I × S) (Z × I × S) ℤ) = w • 1 := by
  rw [hatK_eq, hatK_eq, submatrix_mul_equiv, ← blockDiagonal_mul, h, blockDiagonal_smul_one, smul_one_submatrix]

/-- The identity (3.2): `𝒲(P, K) 𝒲(P, K)ᵀ = (v + w) I`. -/
theorem calW_gram [DecidableEq S] {P : Matrix (Z × S) (Z × S) ℤ} {K : Matrix (I × S) (I × S) ℤ} {v w : ℤ}
    (hP : P * Pᵀ = v • 1) (hP' : Pᵀ * P = v • 1) (hK : K * Kᵀ = w • 1) (hK' : Kᵀ * K = w • 1)
    (h : BlocksCommute P K) : calW P K * (calW P K)ᵀ = (v + w) • 1 := by
  have h1 : (hatP P * hatP Pᵀ : Matrix (Z × I × S) (Z × I × S) ℤ) = v • 1 := hatP_mul hP
  have h2 : (hatP Pᵀ * hatP P : Matrix (Z × I × S) (Z × I × S) ℤ) = v • 1 := hatP_mul hP'
  have h3 : (hatK K * hatK Kᵀ : Matrix (Z × I × S) (Z × I × S) ℤ) = w • 1 := hatK_mul hK
  have h4 : (hatK Kᵀ * hatK K : Matrix (Z × I × S) (Z × I × S) ℤ) = w • 1 := hatK_mul hK'
  have h5 : (hatP P * hatK K : Matrix (Z × I × S) (Z × I × S) ℤ) = hatK K * hatP P := hat_comm h
  have h6 : (hatK Kᵀ * hatP Pᵀ : Matrix (Z × I × S) (Z × I × S) ℤ) = hatP Pᵀ * hatK Kᵀ := by
    rw [← hatP_transpose, ← hatK_transpose, ← transpose_mul, h5, transpose_mul]
  unfold calW
  rw [transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_neg, transpose_transpose, hatP_transpose, hatK_transpose, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, h1, h2, h3, h4, h5, h6, add_neg_cancel]
  rw [add_comm (w • _) (v • _), ← add_smul, ← smul_one_submatrix (v + w) (Equiv.boolProdEquivSum _),
    ← fromBlocks_one, fromBlocks_smul]
  simp only [smul_zero]

omit [Fintype Z] [Fintype I] [Fintype S] in
theorem calW_entry {P : Matrix (Z × S) (Z × S) ℤ} {K : Matrix (I × S) (I × S) ℤ}
    (hP : ∀ x y, P x y = 0 ∨ P x y = 1 ∨ P x y = -1) (hK : ∀ x y, K x y = 0 ∨ K x y = 1 ∨ K x y = -1)
    (x y : Bool × Z × I × S) : calW P K x y = 0 ∨ calW P K x y = 1 ∨ calW P K x y = -1 := by
  have h1 : ∀ x y : Z × I × S, hatP P x y = 0 ∨ hatP P x y = 1 ∨ hatP P x y = -1 := fun x y => by
    unfold hatP
    rw [Matrix.of_apply]
    split_ifs
    · exact hP _ _
    · exact Or.inl rfl
  have h2 : ∀ x y : Z × I × S, hatK K x y = 0 ∨ hatK K x y = 1 ∨ hatK K x y = -1 := fun x y => by
    unfold hatK
    rw [Matrix.of_apply]
    split_ifs
    · exact hK _ _
    · exact Or.inl rfl
  obtain ⟨ε, x⟩ := x
  obtain ⟨ε', y⟩ := y
  cases ε <;> cases ε'
  · exact h1 x y
  · exact h2 x y
  · exact h2 y x
  · change -hatP P y x = 0 ∨ -hatP P y x = 1 ∨ -hatP P y x = -1
    rcases h1 y x with h | h | h <;> simp [h]

omit [DecidableEq Z] in
/-- The part of a row where `i` stays fixed. -/
theorem sum_fix_right {B : Type*} [DecidableEq B] [DecidableEq S] (β : Z → I → B) (F : Z → S → ℤ) (i : I) (b : B)
    (h' : S) :
    (∑ z', ∑ i', ∑ h₁, if (β z' i', h₁) = (b, h') then (if i = i' then F z' h₁ else 0) ^ 2 else 0) =
      ∑ z', if β z' i = b then F z' h' ^ 2 else 0 := by
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single h']
  · simp
  · intro h₁ hh
    simp [hh]
  · intro i' hi
    simp [hi.symm]

omit [DecidableEq I] in
/-- The part of a row where `z` stays fixed. -/
theorem sum_fix_left {B : Type*} [DecidableEq B] [DecidableEq S] (β : Z → I → B) (F : I → S → ℤ) (z : Z) (b : B)
    (h' : S) :
    (∑ z', ∑ i', ∑ h₁, if (β z' i', h₁) = (b, h') then (if z = z' then F i' h₁ else 0) ^ 2 else 0) =
      ∑ i', if β z i' = b then F i' h' ^ 2 else 0 := by
  rw [Fintype.sum_eq_single z]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Fintype.sum_eq_single h']
    · simp
    · intro h₁ hh
      simp [hh]
  · intro z' hz
    simp [hz.symm]

/-- What a row of `𝒲(P, K)` sees, when the column `(ε, z, i, h)` has the label `(β ε z i, h)`: in the part with `P^`
or `P^ᵀ` the coordinate `i` stays fixed, in the other part `z` stays fixed (p. 4). -/
theorem calW_seen [DecidableEq S] {B : Type*} [DecidableEq B] (P : Matrix (Z × S) (Z × S) ℤ)
    (K : Matrix (I × S) (I × S) ℤ) (β : Bool → Z → I → B) (ε : Bool) (z : Z) (i : I) (h : S) (b : B) (h' : S) :
    (∑ y : Bool × Z × I × S,
      if (β y.1 y.2.1 y.2.2.1, y.2.2.2) = (b, h') then calW P K (ε, z, i, h) y ^ 2 else 0) =
      (∑ z', if β ε z' i = b then (if ε then P (z', h') (z, h) else P (z, h) (z', h')) ^ 2 else 0) +
        ∑ i', if β (!ε) z i' = b then (if ε then K (i', h') (i, h) else K (i, h) (i', h')) ^ 2 else 0 := by
  have e1 : ∀ y, calW P K (false, z, i, h) (false, y) = if i = y.2.1 then P (z, h) (y.1, y.2.2) else 0 :=
    fun y => rfl
  have e2 : ∀ y, calW P K (false, z, i, h) (true, y) = if z = y.1 then K (i, h) y.2 else 0 := fun y => rfl
  have e3 : ∀ y, calW P K (true, z, i, h) (false, y) = if z = y.1 then K y.2 (i, h) else 0 := fun y => by
    change (if y.1 = z then K y.2 (i, h) else 0) = _
    simp only [eq_comm]
  have e4 : ∀ y, calW P K (true, z, i, h) (true, y) ^ 2 =
      (if i = y.2.1 then P (y.1, y.2.2) (z, h) else 0) ^ 2 := fun y => by
    change (-(if y.2.1 = i then P (y.1, y.2.2) (z, h) else 0)) ^ 2 = _
    rw [neg_sq]
    simp only [eq_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ε
  · simp only [e1, e2, Fintype.sum_prod_type, Bool.not_false, Bool.false_eq_true, ite_false]
    rw [sum_fix_right (β false) (fun z' h₁ => P (z, h) (z', h₁)),
      sum_fix_left (β true) (fun i' h₁ => K (i, h) (i', h₁)), add_comm]
  · simp only [e3, e4, Fintype.sum_prod_type, Bool.not_true, ite_true]
    rw [sum_fix_right (β true) (fun z' h₁ => P (z', h₁) (z, h)),
      sum_fix_left (β false) (fun i' h₁ => K (i', h₁) (i, h))]

/-- `K_j = I_{d/j} ⊗ H_j` (p. 3). The bijection `e` gives the copy and the color of a block index. -/
def copies {D C : Type*} [DecidableEq D] (e : I ≃ D × C) (H : Matrix (C × S) (C × S) ℤ) :
    Matrix (I × S) (I × S) ℤ :=
  (blockKron (1 : Matrix D D ℤ) H).submatrix (Prod.map e id) (Prod.map e id)

/-- Products of Kronecker products on the block index. -/
theorem blockKron_mul {A C : Type*} [Fintype A] [Fintype C] (G G' : Matrix A A ℤ)
    (M M' : Matrix (C × S) (C × S) ℤ) : blockKron G M * blockKron G' M' = blockKron (G * G') (M * M') := by
  unfold blockKron
  rw [submatrix_mul_equiv, mul_kronecker_mul]

omit [Fintype S] in
theorem blockKron_smul_one [DecidableEq S] {A C : Type*} [DecidableEq A] [DecidableEq C] (v w : ℤ) :
    blockKron (v • (1 : Matrix A A ℤ)) (w • (1 : Matrix (C × S) (C × S) ℤ)) = (v * w) • 1 := by
  unfold blockKron
  rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, smul_one_submatrix]

omit [Fintype S] in
theorem blockKron_transpose {A C : Type*} (G : Matrix A A ℤ) (M : Matrix (C × S) (C × S) ℤ) :
    (blockKron G M)ᵀ = blockKron Gᵀ Mᵀ :=
  rfl

theorem copies_mul [DecidableEq S] {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    (e : I ≃ D × C) {H H' : Matrix (C × S) (C × S) ℤ} {w : ℤ} (h : H * H' = w • 1) :
    copies e H * copies e H' = w • 1 := by
  have he : Prod.map e id = ⇑(Equiv.prodCongr e (Equiv.refl S)) := rfl
  have h1 : blockKron (1 : Matrix D D ℤ) (w • (1 : Matrix (C × S) (C × S) ℤ)) = w • 1 := by
    have := blockKron_smul_one (S := S) (A := D) (C := C) 1 w
    rwa [one_smul, one_mul] at this
  unfold copies
  rw [he, submatrix_mul_equiv, blockKron_mul, h, Matrix.one_mul, h1, smul_one_submatrix]

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem copies_apply {D C : Type*} [DecidableEq D] (e : I ≃ D × C) (H : Matrix (C × S) (C × S) ℤ)
    (i i' : I) (h h' : S) :
    copies e H (i, h) (i', h') = if (e i).1 = (e i').1 then H ((e i).2, h) ((e i').2, h') else 0 := by
  change (1 : Matrix D D ℤ) (e i).1 (e i').1 * H ((e i).2, h) ((e i').2, h') = _
  rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem copies_transpose {D C : Type*} [DecidableEq D] (e : I ≃ D × C) (H : Matrix (C × S) (C × S) ℤ) :
    (copies e H)ᵀ = copies e Hᵀ := by
  ext ⟨i, h⟩ ⟨i', h'⟩
  rw [transpose_apply, copies_apply, copies_apply]
  simp only [transpose_apply, eq_comm]

omit [Fintype S] [DecidableEq I] in
/-- "In both `K_j` and `K_jᵀ` each row sees one full group of `s` signs in each color" (p. 3). -/
theorem copies_seen {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C] (e : I ≃ D × C)
    {H : Matrix (C × S) (C × S) ℤ} (hH : ∀ x y, H x y = 1 ∨ H x y = -1) (T : C → Prop) [DecidablePred T]
    (i : I) (h h' : S) (ε : Bool) :
    (∑ i', if T (e i').2 then
      (if ε then copies e H (i', h') (i, h) else copies e H (i, h) (i', h')) ^ 2 else 0) =
      ∑ u, if T u then (1 : ℤ) else 0 := by
  have hsq : ∀ x y, H x y ^ 2 = 1 := fun x y => by rcases hH x y with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ i', (if T (e i').2 then
      (if ε then copies e H (i', h') (i, h) else copies e H (i, h) (i', h')) ^ 2 else 0) =
      (fun p : D × C => if (e i).1 = p.1 then (if T p.2 then (1 : ℤ) else 0) else 0) (e i') := by
    intro i'
    rw [copies_apply, copies_apply]
    by_cases hi : (e i).1 = (e i').1
    · cases ε <;> simp [hi, hsq]
    · cases ε <;> simp [hi, Ne.symm hi]
  rw [Finset.sum_congr rfl fun i' _ => h1 i',
    e.sum_comp fun p : D × C => if (e i).1 = p.1 then (if T p.2 then (1 : ℤ) else 0) else 0,
    Fintype.sum_prod_type, Fintype.sum_eq_single (e i).1]
  · simp
  · intro κ hκ
    simp [hκ.symm]

end blocks

/-- The squares of the entries of a Hadamard matrix are `1`. -/
theorem hadamard_sq {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} (hH : H.IsHadamard) (x y : n) :
    H x y ^ 2 = 1 := by
  rcases hadamard_pm hH x y with h | h <;> rw [h] <;> norm_num

/-- The column Gram matrix of a Hadamard matrix. -/
theorem hadamard_gram' {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} (hH : H.IsHadamard) :
    Hᵀ * H = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) := by
  have h := hH.conjTranspose_mul
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Counting the columns with a given label: if `z ↦ Ψ i z` is a bijection for every `i`, the label `(w, h')` is
carried by one triple `(z, i, h')` for each `i`. -/
theorem fiber_count {Z I S W : Type*} [Fintype Z] [Fintype I] [Fintype S] [DecidableEq S] [Fintype W]
    [DecidableEq W] {Ψ : I → Z → W} (hΨ : ∀ i, Function.Bijective (Ψ i)) (w : W) (h' : S) :
    (∑ y : Z × I × S, if (Ψ y.2.1 y.1, y.2.2) = (w, h') then 1 else 0) = Fintype.card I := by
  have h1 : ∀ i, (∑ z, ∑ h, if (Ψ i z, h) = (w, h') then 1 else 0) = 1 := fun i => by
    rw [(hΨ i).sum_comp fun w' => ∑ h, if (w', h) = (w, h') then 1 else 0, Fintype.sum_eq_single w,
      Fintype.sum_eq_single h']
    · simp
    · intro h hh
      simp [hh]
    · intro w' hw
      simp [hw]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h1 i]
  simp

/-- Over the integers `M Mᵀ = v I` with `v ≠ 0` gives `Mᵀ M = v I`. -/
theorem transpose_mul_self_of {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℤ} {v : ℤ} (hv : v ≠ 0)
    (h : M * Mᵀ = v • 1) : Mᵀ * M = v • 1 := by
  have hdet : IsRegular (M.det * M.det) := by
    have := congrArg det h
    rw [det_mul, det_transpose, det_smul, det_one, mul_one] at this
    rw [this]
    exact (IsRegular.of_ne_zero hv).pow _
  have hreg : IsLeftRegular M := (isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  exact hreg <| show M * (Mᵀ * M) = M * (v • 1) by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-! ### The two larger matrices (pp. 3-4) -/

section large

variable {q c m r k d s : ℕ} [Fact q.Prime]

/-- `𝒲(C ⊗ H_ℓ, K_r)` with `C` the conference matrix of the prime `q` (p. 3). -/
noncomputable def large (e : Fin d ≃ Fin k × Fin r) (Hl : Matrix (Pt c m × Fin s) (Pt c m × Fin s) ℤ)
    (Hr : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) :
    Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ :=
  calW (blockKron (Paley.conf (F := ZMod q)) Hl) (copies e Hr)

/-- The label of a column of a large matrix: in both halves, the value at `z` of the bijection selected by the color of
`i` for the group `g`, with the last coordinate `h` appended (p. 3). -/
def largeLab (e : Fin d ≃ Fin k × Fin r) (ψ : Option (ZMod q) → Fin r → Pt c m → Pt c m)
    (y : Bool × Pos q c m × Fin d × Fin s) : Pos q c m × Fin s :=
  ((y.2.1.1, ψ y.2.1.1 (e y.2.2.1).2 y.2.1.2), y.2.2.2)

/-- The conference matrix has zero diagonal and signs elsewhere. -/
theorem conf_sq (a b : Option (ZMod q)) : (Paley.conf a b : ℤ) ^ 2 = if a = b then 0 else 1 := by
  split_ifs with h
  · rw [h, Paley.conf_diag]
    norm_num
  · rcases Paley.conf_pm h with h | h <;> rw [h] <;> norm_num

omit [Fact q.Prime] in
/-- The bijections of the groups, put together, permute the positions. -/
theorem group_bijective {ψ : Option (ZMod q) → Fin r → Pt c m → Pt c m} (hψ : ∀ g u, Function.Bijective (ψ g u))
    (u : Fin r) : Function.Bijective fun z : Pos q c m => ((z.1, ψ z.1 u z.2) : Pos q c m) := by
  constructor
  · rintro ⟨g, p⟩ ⟨g', p'⟩ h
    obtain rfl : g = g' := congrArg Prod.fst h
    exact congrArg (Prod.mk g) ((hψ g u).1 (congrArg Prod.snd h))
  · rintro ⟨g, p⟩
    obtain ⟨p', rfl⟩ := (hψ g u).2 p
    exact ⟨(g, p'), rfl⟩

/-- Weight `s (q ℓ + r)` (p. 3). -/
theorem large_gram (hq : q ≠ 2) (e : Fin d ≃ Fin k × Fin r) {Hl : Matrix (Pt c m × Fin s) (Pt c m × Fin s) ℤ}
    {Hr : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ} (hl : Hl.IsHadamard) (hr : Hr.IsHadamard)
    (hlr : BlocksCommute Hl Hr) :
    large (q := q) e Hl Hr * (large e Hl Hr)ᵀ = ((s * (q * (2 * c + m) + r) : ℕ) : ℤ) • 1 := by
  have h2 : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hC := Paley.conf_mul_transpose (F := ZMod q) h2
  rw [ZMod.card] at hC
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  have hC' := transpose_mul_self_of hq0 hC
  unfold large
  rw [calW_gram (v := (q : ℤ) * (Fintype.card (Pt c m × Fin s) : ℤ)) (w := (Fintype.card (Fin r × Fin s) : ℤ))]
  · refine congrArg (· • (1 : Matrix _ _ ℤ)) ?_
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  · rw [blockKron_transpose, blockKron_mul, hC, hadamard_gram hl, blockKron_smul_one]
  · rw [blockKron_transpose, blockKron_mul, hC', hadamard_gram' hl, blockKron_smul_one]
  · rw [copies_transpose, copies_mul e (hadamard_gram hr)]
  · rw [copies_transpose, copies_mul e (hadamard_gram' hr)]
  · exact ((hlr.kron_left _).kron_right _).submatrix_right e e

theorem copies_entry {k r d s : ℕ} (e : Fin d ≃ Fin k × Fin r) {H : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ}
    (hH : H.IsHadamard) (x y : Fin d × Fin s) :
    copies e H x y = 0 ∨ copies e H x y = 1 ∨ copies e H x y = -1 := by
  obtain ⟨i, h⟩ := x
  obtain ⟨i', h'⟩ := y
  rw [copies_apply]
  split_ifs
  · exact Or.inr (hadamard_pm hH _ _)
  · exact Or.inl rfl

theorem large_entry (e : Fin d ≃ Fin k × Fin r) {Hl : Matrix (Pt c m × Fin s) (Pt c m × Fin s) ℤ}
    {Hr : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ} (hl : Hl.IsHadamard) (hr : Hr.IsHadamard)
    (x y : Bool × Pos q c m × Fin d × Fin s) :
    large e Hl Hr x y = 0 ∨ large e Hl Hr x y = 1 ∨ large e Hl Hr x y = -1 := by
  refine calW_entry ?_ (copies_entry e hr) x y
  rintro ⟨⟨g, p⟩, h⟩ ⟨⟨g', p'⟩, h'⟩
  rw [blockKron_apply]
  by_cases hg : g = g'
  · rw [hg, Paley.conf_diag, zero_mul]
    exact Or.inl rfl
  · rcases Paley.conf_pm hg with h1 | h1 <;> rcases hadamard_pm hl (p, h) (p', h') with h2 | h2 <;>
      rw [h1, h2] <;> norm_num

/-- "The row thus omits just that set from `A ∪ E ∪ F`" (p. 4): the row `(ε, (g, p), i, h)` sees every label
`((g', p'), h')` once, except those with `g' = g` and `p'` in the set listed at `p`. -/
theorem large_seen (e : Fin d ≃ Fin k × Fin r) {Hl : Matrix (Pt c m × Fin s) (Pt c m × Fin s) ℤ}
    {Hr : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ} (hl : Hl.IsHadamard) (hr : Hr.IsHadamard)
    {T : Option (ZMod q) → Pt c m → Finset (Pt c m)} {ψ : Option (ZMod q) → Fin r → Pt c m → Pt c m}
    (hψ : ∀ g u, Function.Bijective (ψ g u))
    (hT : ∀ g p p', (∑ u, if ψ g u p = p' then (1 : ℤ) else 0) = if p' ∈ T g p then 0 else 1)
    (ε : Bool) (z : Pos q c m) (i : Fin d) (h : Fin s) (z' : Pos q c m) (h' : Fin s) :
    (∑ y, if largeLab e ψ y = (z', h') then large e Hl Hr (ε, z, i, h) y ^ 2 else 0) =
      if z.1 = z'.1 ∧ z'.2 ∈ T z.1 z.2 then 0 else 1 := by
  obtain ⟨g, p⟩ := z
  obtain ⟨g', p'⟩ := z'
  refine (calW_seen _ _ (fun _ z i => ((z.1, ψ z.1 (e i).2 z.2) : Pos q c m)) ε (g, p) i h (g', p') h').trans ?_
  have hsq : ∀ z₁ : Pos q c m, (if ε then blockKron (Paley.conf (F := ZMod q)) Hl (z₁, h') ((g, p), h)
      else blockKron (Paley.conf (F := ZMod q)) Hl ((g, p), h) (z₁, h')) ^ 2 = if g = z₁.1 then 0 else 1 := by
    rintro ⟨g₁, p₁⟩
    cases ε
    · simp only [Bool.false_eq_true, ite_false, blockKron_apply, mul_pow, hadamard_sq hl, mul_one, conf_sq]
    · simp only [ite_true, blockKron_apply, mul_pow, hadamard_sq hl, mul_one, conf_sq, eq_comm]
  have h1 : (∑ z₁ : Pos q c m, if ((z₁.1, ψ z₁.1 (e i).2 z₁.2) : Pos q c m) = (g', p') then
      (if ε then blockKron (Paley.conf (F := ZMod q)) Hl (z₁, h') ((g, p), h)
        else blockKron (Paley.conf (F := ZMod q)) Hl ((g, p), h) (z₁, h')) ^ 2 else 0) =
      if g = g' then 0 else 1 := by
    rw [Finset.sum_congr rfl fun z₁ _ => by rw [hsq z₁],
      (group_bijective hψ (e i).2).sum_comp fun w : Pos q c m =>
        if w = (g', p') then (if g = w.1 then (0 : ℤ) else 1) else 0,
      Finset.sum_ite_eq' Finset.univ ((g', p') : Pos q c m), ite_eq_left (Finset.mem_univ _)]
  have h2 := copies_seen e (hadamard_pm hr) (fun u => ((g, ψ g u p) : Pos q c m) = (g', p')) i h h' ε
  have h3 : (∑ u, if ((g, ψ g u p) : Pos q c m) = (g', p') then (1 : ℤ) else 0) =
      if g = g' then (if p' ∈ T g p then 0 else 1) else 0 := by
    by_cases hg : g = g'
    · simp only [hg, Prod.mk.injEq, true_and, ite_true, hT]
    · simp [hg]
  refine (congrArg₂ (· + ·) h1 (h2.trans h3)).trans ?_
  by_cases hg : g = g'
  · simp [hg]
  · simp [hg]

/-- Every label is carried by `2 d` columns of a large matrix. -/
theorem largeLab_fiber (e : Fin d ≃ Fin k × Fin r) {ψ : Option (ZMod q) → Fin r → Pt c m → Pt c m}
    (hψ : ∀ g u, Function.Bijective (ψ g u)) (b : Pos q c m × Fin s) :
    (∑ y, if largeLab e ψ y = b then 1 else 0) = 2 * d := by
  obtain ⟨w, h'⟩ := b
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ε : Bool, (∑ y, if largeLab e ψ (ε, y) = (w, h') then 1 else 0) = d := fun ε =>
    (fiber_count (fun i : Fin d => group_bijective hψ (e i).2) w h').trans (Fintype.card_fin d)
  rw [Finset.sum_congr rfl fun ε _ => h1 ε]
  simp

end large

/-! ### The two smaller matrices (p. 4) -/

section small

variable {X : Type*} [Fintype X] [DecidableEq X] {c k d s : ℕ}

/-- `𝒲(H_a, K_c)` (p. 4). -/
def small (e : Fin d ≃ Fin k × Fin c) (Ha : Matrix (X × Fin s) (X × Fin s) ℤ)
    (Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ) :
    Matrix (Bool × X × Fin d × Fin s) (Bool × X × Fin d × Fin s) ℤ :=
  calW Ha (copies e Hc)

/-- The label of a column of a small matrix: the left half carries `A`, the right half `B`; the color of `i` selects the
bijection (p. 4). -/
def smallLab (e : Fin d ≃ Fin k × Fin c) (φ : Fin c → X → X) (y : Bool × X × Fin d × Fin s) :
    (Bool × X) × Fin s :=
  ((y.1, φ (e y.2.2.1).2 y.2.1), y.2.2.2)

/-- Weight `s (a + c)` (p. 4). -/
theorem small_gram (e : Fin d ≃ Fin k × Fin c) {Ha : Matrix (X × Fin s) (X × Fin s) ℤ}
    {Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ} (ha : Ha.IsHadamard) (hc : Hc.IsHadamard)
    (hac : BlocksCommute Ha Hc) :
    small e Ha Hc * (small e Ha Hc)ᵀ = ((s * (Fintype.card X + c) : ℕ) : ℤ) • 1 := by
  unfold small
  rw [calW_gram (v := (Fintype.card (X × Fin s) : ℤ)) (w := (Fintype.card (Fin c × Fin s) : ℤ))
    (hadamard_gram ha) (hadamard_gram' ha)]
  · refine congrArg (· • (1 : Matrix _ _ ℤ)) ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [copies_transpose, copies_mul e (hadamard_gram hc)]
  · rw [copies_transpose, copies_mul e (hadamard_gram' hc)]
  · exact (hac.kron_right _).submatrix_right e e

theorem small_entry (e : Fin d ≃ Fin k × Fin c) {Ha : Matrix (X × Fin s) (X × Fin s) ℤ}
    {Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ} (ha : Ha.IsHadamard) (hc : Hc.IsHadamard)
    (x y : Bool × X × Fin d × Fin s) :
    small e Ha Hc x y = 0 ∨ small e Ha Hc x y = 1 ∨ small e Ha Hc x y = -1 := by
  exact calW_entry (fun x y => Or.inr (hadamard_pm ha x y)) (copies_entry e hc) x y

/-- "The top rows see all of `A` and one listed subset of `B`. The bottom rows see all of `B` and one listed subset of
`A`" (p. 4). -/
theorem small_seen (e : Fin d ≃ Fin k × Fin c) {Ha : Matrix (X × Fin s) (X × Fin s) ℤ}
    {Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ} (ha : Ha.IsHadamard) (hc : Hc.IsHadamard)
    {T : X → Finset X} {φ : Fin c → X → X} (hφ : ∀ u, Function.Bijective (φ u))
    (hT : ∀ x y, (∑ u, if φ u x = y then (1 : ℤ) else 0) = if y ∈ T x then 1 else 0)
    (ε : Bool) (x : X) (i : Fin d) (h : Fin s) (σ : Bool) (x' : X) (h' : Fin s) :
    (∑ y, if smallLab e φ y = ((σ, x'), h') then small e Ha Hc (ε, x, i, h) y ^ 2 else 0) =
      if ε = σ then 1 else if x' ∈ T x then 1 else 0 := by
  refine (calW_seen _ _ (fun ε x i => (ε, φ (e i).2 x)) ε x i h (σ, x') h').trans ?_
  have h1 : (∑ z', if (ε, φ (e i).2 z') = (σ, x') then
      (if ε then Ha (z', h') (x, h) else Ha (x, h) (z', h')) ^ 2 else 0) = if ε = σ then 1 else 0 := by
    have hsq : ∀ z', (if ε then Ha (z', h') (x, h) else Ha (x, h) (z', h')) ^ 2 = 1 := fun z' => by
      cases ε <;> simp [hadamard_sq ha]
    rw [Finset.sum_congr rfl fun z' _ => by rw [hsq z'],
      (hφ (e i).2).sum_comp fun w => if (ε, w) = (σ, x') then (1 : ℤ) else 0]
    by_cases hε : ε = σ <;> simp [hε]
  have h2 := copies_seen e (hadamard_pm hc) (fun u => (!ε, φ u x) = (σ, x')) i h h' ε
  have h3 : (∑ u, if (!ε, φ u x) = (σ, x') then (1 : ℤ) else 0) =
      if ε = σ then 0 else if x' ∈ T x then 1 else 0 := by
    rw [← hT x x']
    cases ε <;> cases σ <;> simp
  refine (congrArg₂ (· + ·) h1 (h2.trans h3)).trans ?_
  by_cases hε : ε = σ <;> simp [hε]

/-- Every label is carried by `d` columns of a small matrix. -/
theorem smallLab_fiber (e : Fin d ≃ Fin k × Fin c) {φ : Fin c → X → X} (hφ : ∀ u, Function.Bijective (φ u))
    (b : (Bool × X) × Fin s) : (∑ y, if smallLab e φ y = b then 1 else 0) = d := by
  obtain ⟨⟨σ, x'⟩, h'⟩ := b
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single σ]
  · refine (Finset.sum_congr rfl fun y _ => ?_).trans
      ((fiber_count (fun i : Fin d => hφ (e i).2) x' h').trans (Fintype.card_fin d))
    simp [smallLab]
  · intro ε hε
    simp [smallLab, hε]

end small

/-! ### The direct sum and the pairing (p. 4) -/

section pairing

variable {q c m d s : ℕ}

/-- The label in `A ∪ E ∪ F` (for `σ = false`) or in `B ∪ E ∪ F` (for `σ = true`) of a point of the `q + 1` groups. -/
def emb (σ : Bool) : Pos q c m → Lab q c m
  | (some j, p) => Sum.inl (σ, Sum.inl (j, p))
  | (none, Sum.inr k) => Sum.inl (σ, Sum.inr k)
  | (none, Sum.inl p) => Sum.inr p

theorem emb_eq_inl (σ σ' : Bool) (z : Pos q c m) (y : Core q c m) :
    emb σ z = Sum.inl (σ', y) ↔ σ = σ' ∧ z = core y := by
  rcases z with ⟨_ | j, p | k⟩ <;> rcases y with ⟨j', p'⟩ | k' <;> simp [emb, core]

theorem emb_eq_inr (σ : Bool) (z : Pos q c m) (p : Bool × Fin c) :
    emb σ z = Sum.inr p ↔ z = (none, Sum.inl p) := by
  rcases z with ⟨_ | j, p' | k⟩ <;> simp [emb]

/-- Rows and columns of the direct sum of the four matrices: the two large ones, then the two small ones. -/
abbrev Idx (q c m d s : ℕ) : Type :=
  ((Bool × Pos q c m × Fin d × Fin s) × Bool) ⊕ ((Bool × Core q c m × Fin d × Fin s) × Bool)

/-- Decidable equality of the rows of the direct sum. -/
instance decEqIdx (q c m d s : ℕ) : DecidableEq (Idx q c m d s) :=
  have : DecidableEq (Bool × Pos q c m × Fin d × Fin s) := fun a b => instDecidableEqProd a b
  have : DecidableEq (Bool × Core q c m × Fin d × Fin s) := fun a b => instDecidableEqProd a b
  fun a b => instDecidableEqSum a b

/-- The pairs of rows: one for each point of `A` or `B`, or for each of the `2 c` exceptional omissions, and each choice
of a half (or copy), of `i` and of `h`. -/
abbrev Pairs (q c m d s : ℕ) : Type := ((Bool × Core q c m) ⊕ (Bool × Fin c)) × (Bool × Fin d × Fin s)

/-- The direct sum of two copies of `V` and two copies of `V'`. -/
def total (V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ)
    (V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ) :
    Matrix (Idx q c m d s) (Idx q c m d s) ℤ :=
  fromBlocks (blockDiagonal fun _ => V) 0 0 (blockDiagonal fun _ => V')

/-- The label of a column of the direct sum. The first large matrix uses `A ∪ E ∪ F`, the second `B ∪ E ∪ F`. -/
def totalLab (f : Bool × Pos q c m × Fin d × Fin s → Pos q c m × Fin s)
    (f' : Bool × Core q c m × Fin d × Fin s → (Bool × Core q c m) × Fin s) : Idx q c m d s → Lab q c m × Fin s
  | Sum.inl (y, σ) => (emb σ (f y).1, (f y).2)
  | Sum.inr (y, _) => (Sum.inl (f' y).1, (f' y).2)

/-- The pairing of p. 4. A row of a large matrix at a position of `A` goes with the row of a small matrix that sees `B`
and the same listed set; the row missing `E` in one large matrix goes with the row missing `F` in the other. -/
def rowOf : Pairs q c m d s × Bool → Idx q c m d s
  | ((Sum.inl (σ, x), (ε, i, h)), false) => Sum.inl ((ε, core x, i, h), σ)
  | ((Sum.inl (σ, x), (ε, i, h)), true) => Sum.inr ((!σ, x, i, h), ε)
  | ((Sum.inr (σ, k), (ε, i, h)), false) => Sum.inl ((ε, (none, Sum.inl (false, k)), i, h), σ)
  | ((Sum.inr (σ, k), (ε, i, h)), true) => Sum.inl ((ε, (none, Sum.inl (true, k)), i, h), !σ)

theorem rowOf_injective : Function.Injective (rowOf : Pairs q c m d s × Bool → Idx q c m d s) := by
  have hcore : Function.Injective (core : Core q c m → Pos q c m) := by
    rintro (⟨j, p⟩ | k) (⟨j', p'⟩ | k') h <;> simp_all [core]
  have hne : ∀ (x : Core q c m) (p : Bool × Fin c), core x ≠ (none, Sum.inl p) := by
    rintro (⟨j, p⟩ | k) p' h <;> simp [core] at h
  rintro ⟨⟨⟨σ, x⟩ | ⟨σ, k⟩, ε, i, h⟩, b⟩ ⟨⟨⟨σ', x'⟩ | ⟨σ', k'⟩, ε', i', h'⟩, b'⟩ heq <;> cases b <;> cases b' <;>
    simp [rowOf, hcore.eq_iff, hne, (hne _ _).symm] at heq ⊢ <;> tauto

theorem total_gram [NeZero q]
    {V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ}
    {V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ} {n : ℤ}
    (h : V * Vᵀ = n • 1) (h' : V' * V'ᵀ = n • 1) : total V V' * (total V V')ᵀ = n • 1 := by
  have hb : ∀ {A : Type} [Fintype A] [DecidableEq A] {M : Matrix A A ℤ}, M * Mᵀ = n • 1 →
      blockDiagonal (fun _ : Bool => M) * (blockDiagonal fun _ : Bool => M)ᵀ = n • 1 := by
    intro A _ _ M hM
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, hM, blockDiagonal_smul_one]
  unfold total
  rw [fromBlocks_transpose, fromBlocks_multiply, hb h, hb h']
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 : (1 : Matrix (Idx q c m d s) (Idx q c m d s) ℤ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
  rw [h1, fromBlocks_smul, smul_zero, smul_zero]

theorem total_entry {V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ}
    {V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ}
    (h : ∀ x y, V x y = 0 ∨ V x y = 1 ∨ V x y = -1) (h' : ∀ x y, V' x y = 0 ∨ V' x y = 1 ∨ V' x y = -1)
    (x y : Idx q c m d s) : total V V' x y = 0 ∨ total V V' x y = 1 ∨ total V V' x y = -1 := by
  rcases x with ⟨x, σ⟩ | ⟨x, σ⟩ <;> rcases y with ⟨y, σ'⟩ | ⟨y, σ'⟩
  · change blockDiagonal (fun _ : Bool => V) (x, σ) (y, σ') = 0 ∨
      blockDiagonal (fun _ : Bool => V) (x, σ) (y, σ') = 1 ∨ blockDiagonal (fun _ : Bool => V) (x, σ) (y, σ') = -1
    rw [blockDiagonal_apply]
    split_ifs
    · exact h x y
    · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change blockDiagonal (fun _ : Bool => V') (x, σ) (y, σ') = 0 ∨
      blockDiagonal (fun _ : Bool => V') (x, σ) (y, σ') = 1 ∨ blockDiagonal (fun _ : Bool => V') (x, σ) (y, σ') = -1
    rw [blockDiagonal_apply]
    split_ifs
    · exact h' x y
    · exact Or.inl rfl

/-- What a row of one of the two large matrices sees in the direct sum. -/
theorem total_seen_large [NeZero q]
    (V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ)
    (V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ)
    (f : Bool × Pos q c m × Fin d × Fin s → Pos q c m × Fin s)
    (f' : Bool × Core q c m × Fin d × Fin s → (Bool × Core q c m) × Fin s)
    (x : Bool × Pos q c m × Fin d × Fin s) (σ : Bool) (b : Lab q c m × Fin s) :
    (∑ y, if totalLab f f' y = b then total V V' (Sum.inl (x, σ)) y ^ 2 else 0) =
      ∑ y, if (emb σ (f y).1, (f y).2) = b then V x y ^ 2 else 0 := by
  have h1 : ∀ y σ', total V V' (Sum.inl (x, σ)) (Sum.inl (y, σ')) = if σ = σ' then V x y else 0 :=
    fun y σ' => rfl
  have h2 : ∀ y, total V V' (Sum.inl (x, σ)) (Sum.inr y) = 0 := fun y => rfl
  rw [Fintype.sum_sum_type]
  have h3 : (∑ y, if totalLab f f' (Sum.inr y) = b then total V V' (Sum.inl (x, σ)) (Sum.inr y) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [h2]; simp
  rw [h3, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single σ]
  · rw [h1, ite_eq_left rfl]
    rfl
  · intro σ' hσ
    rw [h1, ite_eq_right hσ.symm]
    simp

/-- What a row of one of the two small matrices sees in the direct sum. -/
theorem total_seen_small [NeZero q]
    (V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ)
    (V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ)
    (f : Bool × Pos q c m × Fin d × Fin s → Pos q c m × Fin s)
    (f' : Bool × Core q c m × Fin d × Fin s → (Bool × Core q c m) × Fin s)
    (x : Bool × Core q c m × Fin d × Fin s) (ε : Bool) (b : Lab q c m × Fin s) :
    (∑ y, if totalLab f f' y = b then total V V' (Sum.inr (x, ε)) y ^ 2 else 0) =
      ∑ y, if ((Sum.inl (f' y).1 : Lab q c m), (f' y).2) = b then V' x y ^ 2 else 0 := by
  have h1 : ∀ y ε', total V V' (Sum.inr (x, ε)) (Sum.inr (y, ε')) = if ε = ε' then V' x y else 0 :=
    fun y ε' => rfl
  have h2 : ∀ y, total V V' (Sum.inr (x, ε)) (Sum.inl y) = 0 := fun y => rfl
  rw [Fintype.sum_sum_type]
  have h3 : (∑ y, if totalLab f f' (Sum.inl y) = b then total V V' (Sum.inr (x, ε)) (Sum.inl y) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [h2]; simp
  rw [h3, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single ε]
  · rw [h1, ite_eq_left rfl]
    rfl
  · intro ε' hε
    rw [h1, ite_eq_right hε.symm]
    simp

/-- A column of a large matrix has a label of `A` or `B`. -/
theorem emb_pair_inl (σ σ' : Bool) (z : Pos q c m × Fin s) (y : Core q c m) (h' : Fin s) :
    (emb σ z.1, z.2) = (Sum.inl (σ', y), h') ↔ σ = σ' ∧ z = (core y, h') := by
  obtain ⟨z, h⟩ := z
  simp only [Prod.mk.injEq, emb_eq_inl, and_assoc]

/-- A column of a large matrix has a label of `E` or `F`. -/
theorem emb_pair_inr (σ : Bool) (z : Pos q c m × Fin s) (p : Bool × Fin c) (h' : Fin s) :
    (emb σ z.1, z.2) = (Sum.inr p, h') ↔ z = ((none, Sum.inl p), h') := by
  obtain ⟨z, h⟩ := z
  simp only [Prod.mk.injEq, emb_eq_inr]

/-- The columns of a small matrix with a label of `A` or `B`. -/
theorem small_pair_inl (w : (Bool × Core q c m) × Fin s) (y : Bool × Core q c m) (h' : Fin s) :
    ((Sum.inl w.1 : Lab q c m), w.2) = (Sum.inl y, h') ↔ w = (y, h') := by
  obtain ⟨w, h⟩ := w
  simp only [Prod.mk.injEq, Sum.inl.injEq]

/-- No column of a small matrix has a label of `E` or `F`. -/
theorem small_pair_inr (w : (Bool × Core q c m) × Fin s) (p : Bool × Fin c) (h' : Fin s) :
    ((Sum.inl w.1 : Lab q c m), w.2) ≠ (Sum.inr p, h') := by
  simp

/-- Each label is carried by `4 d` columns of the direct sum. -/
theorem totalLab_fiber [NeZero q] {f : Bool × Pos q c m × Fin d × Fin s → Pos q c m × Fin s}
    {f' : Bool × Core q c m × Fin d × Fin s → (Bool × Core q c m) × Fin s}
    (hf : ∀ b, (∑ y, if f y = b then 1 else 0) = 2 * d) (hf' : ∀ b, (∑ y, if f' y = b then 1 else 0) = d)
    (b : Lab q c m × Fin s) : (∑ y, if totalLab f f' y = b then 1 else 0) = 4 * d := by
  have e1 : ∀ y σ, totalLab f f' (Sum.inl (y, σ)) = (emb σ (f y).1, (f y).2) := fun y σ => rfl
  have e2 : ∀ y ε, totalLab f f' (Sum.inr (y, ε)) = (Sum.inl (f' y).1, (f' y).2) := fun y ε => rfl
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [e1, e2]
  obtain ⟨⟨σ, y⟩ | p, h'⟩ := b
  · simp only [emb_pair_inl, small_pair_inl, hf', ite_and]
    have h1 : ∀ σ' : Bool, (∑ x, if σ' = σ then (if f x = (core y, h') then 1 else 0) else 0) =
        if σ' = σ then 2 * d else 0 := fun σ' => by
      split_ifs
      · exact hf _
      · simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, smul_eq_mul]
    ring
  · simp only [emb_pair_inr, small_pair_inr, hf, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, smul_eq_mul]
    ring

/-- "This pairs the rows on all `2 s N` actual labels" (p. 4): each pair of rows sees each label exactly once. -/
theorem pair_seen [NeZero q]
    {V : Matrix (Bool × Pos q c m × Fin d × Fin s) (Bool × Pos q c m × Fin d × Fin s) ℤ}
    {V' : Matrix (Bool × Core q c m × Fin d × Fin s) (Bool × Core q c m × Fin d × Fin s) ℤ}
    {f : Bool × Pos q c m × Fin d × Fin s → Pos q c m × Fin s}
    {f' : Bool × Core q c m × Fin d × Fin s → (Bool × Core q c m) × Fin s}
    {U : Pt c m → Finset (Pt c m)} {J : Fin m → Finset (Fin m)}
    (hV : ∀ ε z i h z' h', (∑ y, if f y = (z', h') then V (ε, z, i, h) y ^ 2 else 0) =
      if z.1 = z'.1 ∧ z'.2 ∈ sets U J z.1 z.2 then 0 else 1)
    (hV' : ∀ ε x i h σ x' h', (∑ y, if f' y = ((σ, x'), h') then V' (ε, x, i, h) y ^ 2 else 0) =
      if ε = σ then 1 else if x' ∈ coreSets U J x then 1 else 0)
    (i : Pairs q c m d s) (b : Lab q c m × Fin s) :
    (∑ j : Bool, ∑ y, if totalLab f f' y = b then (total V V').submatrix rowOf id (i, j) y ^ 2 else 0) = 1 := by
  have a1 : ∀ ε z i h σ σ' y h', (∑ x, if (emb σ (f x).1, (f x).2) = (Sum.inl (σ', y), h') then
      V (ε, z, i, h) x ^ 2 else 0) =
      if σ = σ' then (if z.1 = (core y).1 ∧ (core y).2 ∈ sets U J z.1 z.2 then 0 else 1) else 0 := by
    intro ε z i h σ σ' y h'
    simp only [emb_pair_inl, ite_and]
    split_ifs with h1 h2 h3
    · exact (hV ε z i h (core y) h').trans (ite_eq_left ⟨h2, h3⟩)
    · exact (hV ε z i h (core y) h').trans (ite_eq_right fun h4 => h3 h4.2)
    · exact (hV ε z i h (core y) h').trans (ite_eq_right fun h4 => h2 h4.1)
    · simp
  have a2 : ∀ ε z i h σ p h', (∑ x, if (emb σ (f x).1, (f x).2) = (Sum.inr p, h') then
      V (ε, z, i, h) x ^ 2 else 0) =
      if z.1 = none ∧ Sum.inl p ∈ sets U J z.1 z.2 then 0 else 1 := by
    intro ε z i h σ p h'
    simp only [emb_pair_inr]
    exact hV ε z i h (none, Sum.inl p) h'
  have a3 : ∀ ε x i h σ y h', (∑ w, if ((Sum.inl (f' w).1 : Lab q c m), (f' w).2) = (Sum.inl (σ, y), h') then
      V' (ε, x, i, h) w ^ 2 else 0) = if ε = σ then 1 else if y ∈ coreSets U J x then 1 else 0 := by
    intro ε x i h σ y h'
    simp only [small_pair_inl]
    exact hV' ε x i h σ y h'
  have a4 : ∀ ε x i h p h', (∑ w, if ((Sum.inl (f' w).1 : Lab q c m), (f' w).2) = (Sum.inr p, h') then
      V' (ε, x, i, h) w ^ 2 else 0) = 0 := by
    intro ε x i h p h'
    simp only [small_pair_inr, ite_false, Finset.sum_const_zero]
  rw [Fintype.sum_bool]
  simp only [submatrix_apply, id_eq]
  obtain ⟨⟨σ', y⟩ | ⟨e, k'⟩, h'⟩ := b <;> obtain ⟨⟨σ, x⟩ | ⟨σ, k⟩, ε, i, h⟩ := i <;>
    simp only [rowOf, total_seen_large, total_seen_small, a1, a2, a3, a4]
  · simp only [← mem_coreSets]
    by_cases h1 : y ∈ coreSets U J x <;> cases σ <;> cases σ' <;> simp [h1]
  · rcases y with ⟨j, p⟩ | k₁ <;> cases σ <;> cases σ' <;> simp [core, sets]
  · rcases x with ⟨j, p⟩ | k₁ <;> simp [core, sets]
  · cases e <;> simp [sets]

end pairing

/-! ### Lemma 3.1 -/

/-- The construction on the index types above; `m = ℓ - 2 c`, and `e`, `e'` cut `d` into copies of `r` and of `c`. -/
theorem hasR_of_blocks {q c m r k k' d s : ℕ} [Fact q.Prime] (hq : q ≠ 2) (hc : 0 < c) (hm : c ≤ m)
    (hr : r + c = 2 * c + m) (e : Fin d ≃ Fin k × Fin r) (e' : Fin d ≃ Fin k' × Fin c)
    {Hl : Matrix (Pt c m × Fin s) (Pt c m × Fin s) ℤ} {Hr : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ}
    {Ha : Matrix (Core q c m × Fin s) (Core q c m × Fin s) ℤ} {Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ}
    (hl : Hl.IsHadamard) (hr' : Hr.IsHadamard) (ha : Ha.IsHadamard) (hc' : Hc.IsHadamard)
    (hlr : BlocksCommute Hl Hr) (hac : BlocksCommute Ha Hc) :
    HasR (2 * (s * (Fintype.card (Core q c m) + c))) (4 * d) := by
  have hU0 : 0 < Fintype.card (Pt c m) := Fintype.card_pos_iff.2 ⟨Sum.inl (false, ⟨0, hc⟩)⟩
  have hU1 : c ≤ Fintype.card (Pt c m) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨U, hU, hU'⟩ := exists_intervals hU0 hU1
  obtain ⟨J, hJ, hJ'⟩ := exists_intervals (X := Fin m) (c := c) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; exact hm)
  obtain ⟨ψ, hψ, hψs⟩ := exists_groupBijections (q := q) hr hU hJ hU' hJ'
  obtain ⟨φ, hφ, hφs⟩ := exists_bijections rfl c (coreSets (q := q) U J) (coreSets_card hU hJ)
    (coreSets_degree hU' hJ')
  have hn : s * (q * (2 * c + m) + r) = s * (Fintype.card (Core q c m) + c) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
    have : r = m + c := by omega
    rw [this]
    ring
  have hV := large_gram hq e hl hr' hlr
  rw [hn] at hV
  refine hasR_of_labels (ρ := Pairs q c m d s)
    (W := (total (large e Hl Hr) (small e' Ha Hc)).submatrix rowOf id)
    (totalLab (largeLab e ψ) (smallLab e' φ)) ?_ ?_
    (totalLab_fiber (largeLab_fiber e hψ) (smallLab_fiber e' hφ))
    (fun x y => total_entry (large_entry e hl hr') (small_entry e' ha hc') _ _) ?_
    (pair_seen (large_seen e hl hr' hψ hψs) (small_seen e' ha hc' hφ hφs))
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  · have hT := total_gram hV (small_gram e' ha hc' hac)
    have h1 := submatrix_mul (total (large e Hl Hr) (small e' Ha Hc)) (total (large e Hl Hr) (small e' Ha Hc))ᵀ
      (rowOf : Pairs q c m d s × Bool → Idx q c m d s) id rowOf Function.bijective_id
    rw [transpose_submatrix, ← h1, hT]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, rowOf_injective.eq_iff]

end HC.Density.Compose31

namespace HC.Density

/-- Lemma 3.1 of the paper (p. 3). Let `q` be an odd prime and `ℓ, c` positive integers with `ℓ ≥ 3 c`; put
`r = ℓ - c`, `t = (q + 1) ℓ`, `a = t - 2 c`, `N = t - c`, `d = lcm(c, r)`. For `j = ℓ, a, r, c` let `H_j` be a
Hadamard matrix of order `s j`, divided into `j` by `j` blocks of side `s`. If the blocks of `H_ℓ` commute with those
of `H_r` and the blocks of `H_a` with those of `H_c`, then `R(2 s N, 4 d)`. -/
theorem hasR_compose {q ℓ c s : ℕ} (hq : q.Prime) (hodd : Odd q) (hc : 0 < c) (hℓ : 3 * c ≤ ℓ)
    {Hℓ : Matrix (Fin ℓ × Fin s) (Fin ℓ × Fin s) ℤ}
    {Ha : Matrix (Fin ((q + 1) * ℓ - 2 * c) × Fin s) (Fin ((q + 1) * ℓ - 2 * c) × Fin s) ℤ}
    {Hr : Matrix (Fin (ℓ - c) × Fin s) (Fin (ℓ - c) × Fin s) ℤ}
    {Hc : Matrix (Fin c × Fin s) (Fin c × Fin s) ℤ}
    (hHℓ : Hℓ.IsHadamard) (hHa : Ha.IsHadamard) (hHr : Hr.IsHadamard) (hHc : Hc.IsHadamard)
    (hℓr : BlocksCommute Hℓ Hr) (hac : BlocksCommute Ha Hc) :
    HasR (2 * s * ((q + 1) * ℓ - c)) (4 * Nat.lcm c (ℓ - c)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = 2 * c + m := ⟨ℓ - 2 * c, by omega⟩
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_right c (2 * c + m - c)
  obtain ⟨k', hk'⟩ := Nat.dvd_lcm_left c (2 * c + m - c)
  let e : Fin (Nat.lcm c (2 * c + m - c)) ≃ Fin k × Fin (2 * c + m - c) :=
    (finCongr (hk.trans (Nat.mul_comm _ _))).trans finProdFinEquiv.symm
  let e' : Fin (Nat.lcm c (2 * c + m - c)) ≃ Fin k' × Fin c :=
    (finCongr (hk'.trans (Nat.mul_comm _ _))).trans finProdFinEquiv.symm
  have hcardQ : Fintype.card (Compose31.Pt c m) = Fintype.card (Fin (2 * c + m)) := by simp
  have hN : Fintype.card (Compose31.Core q c m) + 2 * c = (q + 1) * (2 * c + m) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
    ring
  have hcardA : Fintype.card (Compose31.Core q c m) = Fintype.card (Fin ((q + 1) * (2 * c + m) - 2 * c)) := by
    rw [Fintype.card_fin]
    omega
  let f : Compose31.Pt c m ≃ Fin (2 * c + m) := Fintype.equivOfCardEq hcardQ
  let g : Compose31.Core q c m ≃ Fin ((q + 1) * (2 * c + m) - 2 * c) := Fintype.equivOfCardEq hcardA
  have h := Compose31.hasR_of_blocks (q := q) (s := s) hq2 hc (by omega) (by omega) e e'
    (Hl := Hℓ.submatrix (Prod.map f id) (Prod.map f id)) (Ha := Ha.submatrix (Prod.map g id) (Prod.map g id))
    ((isHadamard_submatrix_equiv_iff (f.prodCongr (Equiv.refl _)) (f.prodCongr (Equiv.refl _))).2 hHℓ) hHr
    ((isHadamard_submatrix_equiv_iff (g.prodCongr (Equiv.refl _)) (g.prodCongr (Equiv.refl _))).2 hHa) hHc
    (hℓr.submatrix_left f f) (hac.submatrix_left g g)
  have hw : 2 * (s * (Fintype.card (Compose31.Core q c m) + c)) = 2 * s * ((q + 1) * (2 * c + m) - c) := by
    rw [Nat.mul_assoc, show (q + 1) * (2 * c + m) - c = Fintype.card (Compose31.Core q c m) + c by omega]
  rwa [hw] at h

end HC.Density
