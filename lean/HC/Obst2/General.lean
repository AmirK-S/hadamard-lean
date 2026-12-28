/-
Layer G: the general statements, Corollary 2, Theorem C, Propositions 1 and 2.






Notation. For `U ≤ (ZMod n)ˣ` and `d ∣ n`, `imgCard U d` is `h_d`, the order of the image of `U` in
`(ZMod d)ˣ`, computed as the size of the image set under `ZMod.cast` (no dependent `d ∣ n` argument).
-/
import HC.Obst2.Bound

open Finset

namespace HC
namespace Obst2

/-- (cyclotomic classes) `F` a finite field of odd order `q`, `e ∣ q - 1`, four
`±1` functions on `(F, +)` forming a GS quadruple, each invariant under multiplication by `e`-th powers
of units (that is, each `-1` set is a union of cyclotomic classes of order `e`, with or without `0`):
`e (e + 1) ≥ q - 1`.

-/
theorem cyclotomic_bound {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) {e : ℕ}
    (he : e ∣ Fintype.card F - 1) {f : Fin 4 → F → ℤ} (hf : IsGSQuad f)
    (hinv : ∀ i, ∀ y : Fˣ, ∀ x : F, f i ((y : F) ^ e * x) = f i x) :
    Fintype.card F - 1 ≤ e * (e + 1) := by
  classical
  have hn : 1 < Fintype.card F := Fintype.one_lt_card
  set U : Subgroup Fˣ := (powMonoidHom e : Fˣ →* Fˣ).range with hU
  have hcardF : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard : Nat.card U * e = Fintype.card F - 1 := by
    rw [hU, IsCyclic.card_powMonoidHom_range, hcardF, Nat.gcd_eq_right he, Nat.div_mul_cancel he]
  have hsr : Semiregular U F := by
    intro u x hx hux
    have h1 : ((u : Fˣ) : F) * x = 1 * x := by
      rw [one_mul]; exact hux
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hx h1))
  have hinv' : ∀ i, IsInv U (f i) := by
    rintro i ⟨u, y, rfl⟩ x
    have := hinv i y x
    simpa [Subgroup.smul_def, Units.smul_def] using this
  have hb := hc_bound hodd hn hsr hf hinv'
  have hq : (Fintype.card F : ℤ) = Nat.card U * e + 1 := by
    have : Fintype.card F = Nat.card U * e + 1 := by omega
    exact_mod_cast this
  have hpos : (0 : ℤ) < Nat.card U := by exact_mod_cast Nat.card_pos
  rw [← hcard]
  have hle : (Nat.card U : ℤ) ≤ e + 1 := by
    rw [hq] at hb
    by_contra hlt
    push Not at hlt
    nlinarith
  have hle' : Nat.card U ≤ e + 1 := by exact_mod_cast hle
  calc Nat.card U * e ≤ (e + 1) * e := Nat.mul_le_mul_right _ hle'
    _ = e * (e + 1) := Nat.mul_comm _ _

/-- `h_d`: order of the image of `U` in `(ZMod d)ˣ`, as the size of an image set.
 -/
noncomputable def imgCard {n : ℕ} (U : Subgroup (ZMod n)ˣ) (d : ℕ) : ℕ :=
  Nat.card ((fun u : (ZMod n)ˣ => (ZMod.cast (u : ZMod n) : ZMod d)) '' (U : Set (ZMod n)ˣ))

/-! ### Helpers: counting by orbits -/

/-- All fibres of `π` on `S` have size `h`: a sum of a function of `π x` over `S`. -/
theorem sum_fibre {X Q : Type*} [DecidableEq Q] (S : Finset X) (π : X → Q) (h : ℕ)
    (hfib : ∀ x ∈ S, #{y ∈ S | π y = π x} = h) (F : Q → ℤ) :
    ∑ x ∈ S, F (π x) = (h : ℤ) * ∑ q ∈ S.image π, F q := by
  rw [← Finset.sum_fiberwise_of_maps_to' (fun x hx => Finset.mem_image_of_mem π hx) F,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.sum_const, hfib x hx, nsmul_eq_mul]

theorem card_fibre {X Q : Type*} [DecidableEq Q] (S : Finset X) (π : X → Q) (h : ℕ)
    (hfib : ∀ x ∈ S, #{y ∈ S | π y = π x} = h) : #S = h * #(S.image π) := by
  have := sum_fibre S π h hfib (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- A sum of signs is bounded by the number of terms and has its parity. -/
theorem pm_sum {Q : Type*} (T : Finset Q) (F : Q → ℤ) (hF : ∀ q, F q = 1 ∨ F q = -1) :
    |∑ q ∈ T, F q| ≤ (#T : ℤ) ∧ ∑ q ∈ T, F q ≡ (#T : ℤ) [ZMOD 2] := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rw [abs_le] at *
    simp only [Int.ModEq] at *
    push_cast
    rcases hF a with h | h <;> rw [h] <;> omega

/-- Every integer with the right size and parity is a sum of signs. -/
theorem pm_exists {Q : Type*} (T : Finset Q) (s : ℤ) (hs : |s| ≤ (#T : ℤ))
    (hp : s ≡ (#T : ℤ) [ZMOD 2]) : ∃ F : Q → ℤ, (∀ q, F q = 1 ∨ F q = -1) ∧ ∑ q ∈ T, F q = s := by
  classical
  rw [abs_le] at hs
  simp only [Int.ModEq] at hp
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := T) (n := (((#T : ℤ) - s) / 2).toNat)
    (by omega)
  refine ⟨fun q => if q ∈ A then -1 else 1, fun q => ?_, ?_⟩
  · by_cases h : q ∈ A <;> simp [h]
  · have h1 : ∀ q, (if q ∈ A then (-1 : ℤ) else 1) = 1 - 2 * (if q ∈ A then 1 else 0) := by
      intro q; by_cases h : q ∈ A <;> simp [h]
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hA, hAc]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    omega

theorem addOrderOf_unit_mul {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    addOrderOf ((u : ZMod n) * x) = addOrderOf x :=
  addOrderOf_injective (AddMonoidHom.mulLeft (u : ZMod n))
    (fun _ _ hab => (Units.mul_right_inj u).mp hab) x

/-- The orbit of an element of additive order `d` has size `h_d`. -/
theorem card_orbit_eq {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x : ZMod n) :
    Nat.card (MulAction.orbit U x) = imgCard U (addOrderOf x) := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos x
  have : NeZero (addOrderOf x) := ⟨hpos.ne'⟩
  have hact : ∀ u : (ZMod n)ˣ,
      (ZMod.cast (u : ZMod n) : ZMod (addOrderOf x)).val • x = (u : ZMod n) * x := by
    intro u
    rw [ZMod.cast_eq_val, ZMod.val_natCast, mod_addOrderOf_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  have hset : MulAction.orbit U x = (fun c : ZMod (addOrderOf x) => c.val • x) ''
      ((fun u : (ZMod n)ˣ => (ZMod.cast (u : ZMod n) : ZMod (addOrderOf x))) ''
        (U : Set (ZMod n)ˣ)) := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨(u : (ZMod n)ˣ), u.2, rfl⟩, hact u⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, hu⟩, (hact u).symm⟩
  rw [hset, imgCard]
  refine Nat.card_image_of_injective ?_ _
  intro a b hab
  exact ZMod.val_injective _ (nsmul_injOn_Iio_addOrderOf (ZMod.val_lt a) (ZMod.val_lt b) hab)

/-- The orbit map of `U` on `ZMod n`. -/
def orb {n : ℕ} (U : Subgroup (ZMod n)ˣ) (x : ZMod n) :
    Quotient (MulAction.orbitRel U (ZMod n)) := Quotient.mk _ x

theorem orb_eq_iff {n : ℕ} (U : Subgroup (ZMod n)ˣ) (x y : ZMod n) :
    orb U y = orb U x ↔ y ∈ MulAction.orbit U x := by
  unfold orb
  rw [Quotient.eq]
  exact MulAction.orbitRel_apply

theorem orb_mul {n : ℕ} (U : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) (hu : u ∈ U) (x : ZMod n) :
    orb U ((u : ZMod n) * x) = orb U x :=
  (orb_eq_iff U _ _).mpr ⟨⟨u, hu⟩, rfl⟩

/-- An invariant function factors through the orbit map. -/
theorem exists_orb_factor {n : ℕ} (U : Subgroup (ZMod n)ˣ) (f : ZMod n → ℤ)
    (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod n) * x) = f x) :
    ∃ F : Quotient (MulAction.orbitRel U (ZMod n)) → ℤ, ∀ x, F (orb U x) = f x := by
  refine ⟨Quotient.lift f ?_, fun x => rfl⟩
  intro a b hab
  obtain ⟨u, rfl⟩ : a ∈ MulAction.orbit U b := MulAction.orbitRel_apply.mp hab
  exact hinv u u.2 b

open Classical in
theorem orb_fibre {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (d : ℕ) :
    ∀ x ∈ (univ.filter fun x : ZMod n => addOrderOf x = d),
      #{y ∈ univ.filter (fun x : ZMod n => addOrderOf x = d) | orb U y = orb U x} = imgCard U d := by
  intro x hx
  have hxd : addOrderOf x = d := (Finset.mem_filter.mp hx).2
  rw [← hxd, ← card_orbit_eq, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    orb_eq_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨u, rfl⟩ := h
  exact addOrderOf_unit_mul u x

/-- The number of elements of additive order `d`. -/
theorem card_order {n : ℕ} [NeZero n] {d : ℕ} (hd : d ∈ n.divisors) :
    #(univ.filter fun x : ZMod n => addOrderOf x = d) = Nat.totient d :=
  IsAddCyclic.card_addOrderOf_eq_totient (by rw [ZMod.card]; exact Nat.dvd_of_mem_divisors hd)

theorem imgCard_pos {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (d : ℕ) : 0 < imgCard U d := by
  unfold imgCard
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, 1, U.one_mem, rfl⟩

open Classical in
theorem card_orbs {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) {d : ℕ} (hd : d ∈ n.divisors) :
    #((univ.filter fun x : ZMod n => addOrderOf x = d).image (orb U)) =
      Nat.totient d / imgCard U d ∧ imgCard U d * (Nat.totient d / imgCard U d) =
      Nat.totient d := by
  have h := card_fibre _ _ _ (orb_fibre U d)
  rw [card_order hd] at h
  have h2 : Nat.totient d / imgCard U d =
      #((univ.filter fun x : ZMod n => addOrderOf x = d).image (orb U)) := by
    rw [h, Nat.mul_div_cancel_left _ (imgCard_pos U d)]
  exact ⟨h2.symm, by rw [h2, ← h]⟩

theorem sum_by_order {n : ℕ} [NeZero n] (f : ZMod n → ℤ) :
    rs f = ∑ d ∈ n.divisors, ∑ x ∈ univ.filter (fun x : ZMod n => addOrderOf x = d), f x := by
  unfold rs
  refine (Finset.sum_fiberwise_of_maps_to (fun x _ => ?_) f).symm
  rw [Nat.mem_divisors]
  refine ⟨?_, NeZero.ne n⟩
  have := addOrderOf_dvd_card (x := x)
  rwa [ZMod.card] at this

theorem filter_order_one {n : ℕ} [NeZero n] :
    (univ.filter fun x : ZMod n => addOrderOf x = 1) = {0} := by
  ext x; simp

/-- `U ≤ (ZMod n)ˣ` any subgroup, `f` a `U`-invariant `±1` function on
`ZMod n`: `a(f) = ∑_{d ∣ n} h_d s_d` with `|s_d| ≤ φ(d)/h_d`, `s_d ≡ φ(d)/h_d (mod 2)`, `s_1 = f(0)`.

-/
theorem orbit_rowSum {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (f : ZMod n → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod n) * x) = f x) :
    ∃ s : ℕ → ℤ, s 1 = f 0 ∧
      (∀ d ∈ n.divisors, |s d| ≤ ((Nat.totient d / imgCard U d : ℕ) : ℤ) ∧
        s d ≡ ((Nat.totient d / imgCard U d : ℕ) : ℤ) [ZMOD 2]) ∧
      rs f = ∑ d ∈ n.divisors, (imgCard U d : ℤ) * s d := by
  classical
  obtain ⟨F, hF⟩ := exists_orb_factor U f hinv
  have hFpm : ∀ q, F q = 1 ∨ F q = -1 := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => have := hf x; rw [← hF x] at this; exact this
  refine ⟨fun d => ∑ q ∈ (univ.filter fun x : ZMod n => addOrderOf x = d).image (orb U), F q,
    ?_, ?_, ?_⟩
  · simp only [filter_order_one, Finset.image_singleton, Finset.sum_singleton, hF]
  · intro d hd
    rw [← (card_orbs U hd).1]
    exact pm_sum _ F hFpm
  · rw [sum_by_order]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← sum_fibre _ _ _ (orb_fibre U d)]
    exact Finset.sum_congr rfl fun x _ => (hF x).symm

/-- Every such value occurs as the row sum of a `U`-invariant `±1` function
(with `f 0 = s 1`). -/
theorem orbit_rowSum_exists {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (s : ℕ → ℤ)
    (h1 : s 1 = 1 ∨ s 1 = -1)
    (hs : ∀ d ∈ n.divisors, |s d| ≤ ((Nat.totient d / imgCard U d : ℕ) : ℤ) ∧
      s d ≡ ((Nat.totient d / imgCard U d : ℕ) : ℤ) [ZMOD 2]) :
    ∃ f : ZMod n → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ u ∈ U, ∀ x, f ((u : ZMod n) * x) = f x) ∧ f 0 = s 1 ∧
      rs f = ∑ d ∈ n.divisors, (imgCard U d : ℤ) * s d := by
  classical
  have hex : ∀ d, ∃ F : Quotient (MulAction.orbitRel U (ZMod n)) → ℤ,
      (∀ q, F q = 1 ∨ F q = -1) ∧ (d ∈ n.divisors →
        ∑ q ∈ (univ.filter fun x : ZMod n => addOrderOf x = d).image (orb U), F q = s d) := by
    intro d
    by_cases hd : d ∈ n.divisors
    · have h := hs d hd
      rw [← (card_orbs U hd).1] at h
      obtain ⟨F, h1, h2⟩ := pm_exists _ (s d) h.1 h.2
      exact ⟨F, h1, fun _ => h2⟩
    · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun h => absurd h hd⟩
  choose F hF1 hF2 using hex
  refine ⟨fun x => F (addOrderOf x) (orb U x), fun x => hF1 _ _, ?_, ?_, ?_⟩
  · intro u hu x
    simp only [addOrderOf_unit_mul, orb_mul U u hu]
  · have h := hF2 1 (Nat.one_mem_divisors.mpr (NeZero.ne n))
    simp only [filter_order_one, Finset.image_singleton, Finset.sum_singleton] at h
    simpa only [addOrderOf_zero] using h
  · rw [sum_by_order]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← hF2 d hd, ← sum_fibre _ _ _ (orb_fibre U d)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]

theorem imgCard_eq_map {n d : ℕ} (hd : d ∣ n) (U : Subgroup (ZMod n)ˣ) :
    imgCard U d = Nat.card (U.map (ZMod.unitsMap hd)) := by
  have hset : ((fun u : (ZMod n)ˣ => (ZMod.cast (u : ZMod n) : ZMod d)) '' (U : Set (ZMod n)ˣ)) =
      Units.val '' ((U.map (ZMod.unitsMap hd) : Subgroup (ZMod d)ˣ) : Set (ZMod d)ˣ) := by
    rw [Subgroup.coe_map, Set.image_image]
    rfl
  rw [imgCard, hset]
  exact Nat.card_image_of_injective Units.val_injective _

/-- `h_r ∣ h_d` when `r ∣ d ∣ n`. -/
theorem imgCard_dvd {n r d : ℕ} (hr : r ∣ d) (hd : d ∣ n) (U : Subgroup (ZMod n)ˣ) :
    imgCard U r ∣ imgCard U d := by
  rw [imgCard_eq_map hd, imgCard_eq_map (hr.trans hd), ← ZMod.unitsMap_comp hr hd,
    ← Subgroup.map_map]
  exact Subgroup.card_map_dvd _ _

/-- `a(f) ≡ n - 1 + f(0) (mod 2g)`, `g = gcd of h_r over the primes r ∣ n`.
(`n = 1`: no primes, `g = 0`, and the statement is `a(f) = f(0)`.) -/
theorem rowSum_mod_gcd {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (f : ZMod n → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod n) * x) = f x) :
    rs f ≡ (n : ℤ) - 1 + f 0 [ZMOD 2 * (n.primeFactors.gcd (imgCard U) : ℕ)] := by
  obtain ⟨s, h1, h2, h3⟩ := orbit_rowSum U f hf hinv
  have h1n : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (NeZero.ne n)
  have htot : (n : ℤ) = ∑ d ∈ n.divisors, (imgCard U d : ℤ) * (Nat.totient d / imgCard U d : ℕ) := by
    conv_lhs => rw [← Nat.sum_totient n]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have := (card_orbs U hd).2
    exact_mod_cast this.symm
  have hone : imgCard U 1 = 1 := by
    have h := (card_orbs U h1n).2
    rw [Nat.totient_one] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  have key : (n : ℤ) - 1 + f 0 - rs f = ∑ d ∈ n.divisors.erase 1,
      (imgCard U d : ℤ) * ((Nat.totient d / imgCard U d : ℕ) - s d) := by
    rw [h3, htot, ← Finset.add_sum_erase _ _ h1n, ← Finset.add_sum_erase _ (fun d =>
      (imgCard U d : ℤ) * s d) h1n, hone, h1]
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp
    ring
  rw [Int.modEq_iff_dvd, key]
  refine Finset.dvd_sum fun d hd => ?_
  obtain ⟨hd1, hdn⟩ := Finset.mem_erase.mp hd
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hd1
  have hdn' := Nat.dvd_of_mem_divisors hdn
  have hg : n.primeFactors.gcd (imgCard U) ∣ imgCard U d :=
    (Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans hdn', NeZero.ne n⟩)).trans
      (imgCard_dvd hrd hdn' U)
  rw [mul_comm (2 : ℤ)]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hg) (Int.modEq_iff_dvd.mp (h2 d hdn).2)

/-! ### Helpers: compression modulo `r` -/

/-- The compression of `f` modulo `r`. -/
def compr {n : ℕ} [NeZero n] (r : ℕ) (f : ZMod n → ℤ) (y : ZMod r) : ℤ :=
  ∑ x ∈ univ.filter (fun x : ZMod n => (ZMod.cast x : ZMod r) = y), f x

/-- The squares of the compression add to the autocorrelations over the multiples of `r`. -/
theorem sum_compr_sq {n r : ℕ} [NeZero n] [NeZero r] (hr : r ∣ n) (f : ZMod n → ℤ) :
    ∑ y, compr r f y ^ 2 =
      ∑ s ∈ univ.filter (fun s : ZMod n => (ZMod.cast s : ZMod r) = 0), pafG f s := by
  have h1 : ∀ y, compr r f y ^ 2 =
      ∑ x ∈ univ.filter (fun x : ZMod n => (ZMod.cast x : ZMod r) = y),
        f x * compr r f (ZMod.cast x) := by
    intro y
    rw [sq]
    nth_rewrite 1 [compr]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl fun y _ => h1 y,
    Finset.sum_fiberwise univ (fun x : ZMod n => (ZMod.cast x : ZMod r))
      (fun x => f x * compr r f (ZMod.cast x))]
  simp only [pafG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, compr]
  congr 1
  refine (Finset.sum_bij (fun s _ => x + s) ?_ ?_ ?_ ?_).symm
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [ZMod.cast_add hr, hs, add_zero]
  · intro a _ b _ hab
    exact add_left_cancel hab
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z - x, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.cast_sub hr, hz, sub_self]
  · intro s _; rfl

theorem card_cast_fibre {n r t : ℕ} [NeZero n] [NeZero r] (hn : n = r * t) (y : ZMod r) :
    #(univ.filter fun x : ZMod n => (ZMod.cast x : ZMod r) = y) = t := by
  have hr : r ∣ n := ⟨t, hn⟩
  have hsurj := ZMod.castHom_surjective hr
  have hc : ∀ z : ZMod r, #(univ.filter fun x : ZMod n => (ZMod.cast x : ZMod r) = z) =
      #(univ.filter fun x : ZMod n => (ZMod.cast x : ZMod r) = y) := by
    intro z
    exact AddMonoidHom.card_fiber_eq_of_mem_range (ZMod.castHom hr (ZMod r)) (hsurj z) (hsurj y)
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod n)))
    (t := (univ : Finset (ZMod r))) (f := fun x => (ZMod.cast x : ZMod r))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.sum_congr rfl fun z _ => hc z, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    ZMod.card, ZMod.card, smul_eq_mul] at h
  have h' : r * t = r * _ := hn.symm.trans h
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne r)) h').symm

theorem compr_inv {n r : ℕ} [NeZero n] (hr : r ∣ n) (U : Subgroup (ZMod n)ˣ) (f : ZMod n → ℤ)
    (hinv : ∀ u ∈ U, ∀ x, f ((u : ZMod n) * x) = f x) :
    ∀ v ∈ U.map (ZMod.unitsMap hr), ∀ y, compr r f ((v : ZMod r) * y) = compr r f y := by
  rintro _ ⟨u, hu, rfl⟩ y
  unfold compr
  refine (Finset.sum_bij (fun x _ => (u : ZMod n) * x) ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [ZMod.cast_mul hr, hx]
    rfl
  · intro a _ b _ hab
    exact (Units.mul_right_inj u).mp hab
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Units.mul_right_inj (ZMod.unitsMap hr u)]
    change _ = ((ZMod.unitsMap hr u : (ZMod r)ˣ) : ZMod r) * y
    refine Eq.trans ?_ hz
    change (ZMod.cast (u : ZMod n) : ZMod r) * _ = _
    rw [← ZMod.cast_mul hr, Units.mul_inv_cancel_left]
  · intro x _
    exact (hinv u hu x).symm

/-- An invariant function on `ZMod r`, `r` prime, divisible by `8` off zero: its sum off zero is
divisible by `8 |V|`. -/
theorem sum_ne_zero_dvd {r : ℕ} (hr : r.Prime) [NeZero r] (V : Subgroup (ZMod r)ˣ)
    (g : ZMod r → ℤ) (hg : ∀ y, (8 : ℤ) ∣ g y) (hinv : ∀ v ∈ V, ∀ y, g ((v : ZMod r) * y) = g y) :
    (8 * Nat.card V : ℤ) ∣ ∑ y ∈ univ.erase (0 : ZMod r), g y := by
  classical
  obtain ⟨F, hF⟩ := exists_orb_factor V g hinv
  have hS : univ.erase (0 : ZMod r) = univ.filter fun y : ZMod r => addOrderOf y = r := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    have hd : addOrderOf y ∣ r := by
      have := addOrderOf_dvd_card (x := y)
      rwa [ZMod.card] at this
    rcases (Nat.dvd_prime hr).mp hd with h | h
    · rw [h]
      have := AddMonoid.addOrderOf_eq_one_iff.mp h
      simp [this, hr.one_lt.ne]
    · simp only [h, iff_true]
      rintro rfl
      rw [addOrderOf_zero] at h
      exact hr.one_lt.ne h
  have hV : imgCard V r = Nat.card V := by
    rw [imgCard_eq_map dvd_rfl, ZMod.unitsMap_self, Subgroup.map_id]
  rw [hS, Finset.sum_congr rfl fun y _ => (hF y).symm, sum_fibre _ _ _ (orb_fibre V r), hV,
    mul_comm (8 : ℤ)]
  refine mul_dvd_mul_left _ (Finset.dvd_sum fun q hq => ?_)
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
  rw [hF]; exact hg y

/-- `n = r t` odd, `r` prime, `U ≤ (ZMod n)ˣ` with image of order `h_r` mod `r`, a GS
quadruple over `ZMod n` with four `U`-invariant blocks. With `bᵢ` the sum of `fᵢ` over the multiples of
`r`: `∑ bᵢ² ≡ 4(n - r + 1) (mod 8 h_r)`, each `bᵢ` odd, `|bᵢ| ≤ t`.


-/
theorem compression_congr {n r t : ℕ} [NeZero n] (hn : n = r * t) (hodd : Odd n) (hr : r.Prime)
    (U : Subgroup (ZMod n)ˣ) {f : Fin 4 → ZMod n → ℤ} (hf : IsGSQuad f)
    (hinv : ∀ i, ∀ u ∈ U, ∀ x, f i ((u : ZMod n) * x) = f i x) :
    let b : Fin 4 → ℤ := fun i => ∑ x ∈ Finset.univ.filter (fun x : ZMod n => r ∣ x.val), f i x
    (∑ i, b i ^ 2 ≡ 4 * ((n : ℤ) - r + 1) [ZMOD 8 * imgCard U r]) ∧
      ∀ i, Odd (b i) ∧ |b i| ≤ t := by
  classical
  intro b
  have : NeZero r := ⟨hr.ne_zero⟩
  have hrn : r ∣ n := ⟨t, hn⟩
  have hb : ∀ i, b i = compr r (f i) 0 := by
    intro i
    simp only [b, compr]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have htodd : Odd t := by rw [hn] at hodd; exact (Nat.odd_mul.mp hodd).2
  have hpm : ∀ i y, |compr r (f i) y| ≤ (t : ℤ) ∧ Odd (compr r (f i) y) := by
    intro i y
    have h := pm_sum (univ.filter fun x : ZMod n => (ZMod.cast x : ZMod r) = y) (f i) (hf.1 i)
    rw [card_cast_fibre hn y] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    have ht : (t : ℤ) % 2 = 1 := by
      have := Nat.odd_iff.mp htodd
      omega
    rw [Int.odd_iff]
    exact Eq.trans h2 ht
  refine ⟨?_, fun i => by rw [hb i]; exact ⟨(hpm i 0).2, (hpm i 0).1⟩⟩
  have hsum : ∑ i, ∑ y, compr r (f i) y ^ 2 = 4 * (n : ℤ) := by
    simp only [sum_compr_sq hrn]
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : ZMod n)]
    · have h0 : ∀ i, pafG (f i) 0 = n := by
        intro i
        have h1 : ∀ x, f i x * f i (x + 0) = 1 := by
          intro x; rw [add_zero]; rcases hf.1 i x with h | h <;> rw [h] <;> norm_num
        unfold pafG
        rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
      simp [h0]
    · intro s _ hs
      exact hf.2 s hs
    · intro h
      exact absurd (by simp) h
  have hdiv : ∀ i, (8 * imgCard U r : ℤ) ∣
      ∑ y ∈ univ.erase (0 : ZMod r), (compr r (f i) y ^ 2 - 1) := by
    intro i
    rw [imgCard_eq_map hrn]
    refine sum_ne_zero_dvd hr _ _ (fun y => ?_) ?_
    · exact Int.eight_dvd_sq_sub_one_of_odd (hpm i y).2
    · intro v hv y
      simp only [compr_inv hrn U (f i) (hinv i) v hv y]
  have hsplit : ∀ i, ∑ y ∈ univ.erase (0 : ZMod r), (compr r (f i) y ^ 2 - 1) =
      ∑ y, compr r (f i) y ^ 2 - b i ^ 2 - ((r : ℤ) - 1) := by
    intro i
    have hc : ((#(univ.erase (0 : ZMod r)) : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hr.one_lt.le, Nat.cast_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc, hb i,
      ← Finset.add_sum_erase univ (fun y => compr r (f i) y ^ 2) (Finset.mem_univ 0)]
    ring
  rw [Int.modEq_iff_dvd]
  have hall := Finset.dvd_sum (s := (univ : Finset (Fin 4))) fun i _ => hdiv i
  simp only [hsplit, Finset.sum_sub_distrib, hsum] at hall
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  convert hall using 1
  push_cast
  ring

end Obst2
end HC
