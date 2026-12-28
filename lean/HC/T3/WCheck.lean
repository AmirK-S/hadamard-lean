/-
A Boolean checker for bordered Goethals-Seidel certificates in the case W on cyclic groups. The mathematics is known and
is not ours; ours is only the check.

Case covered. `m` divides `n`, and the four periodic autocorrelations of four sign sequences on `Z/n` sum to `-4m` at the
non-zero multiples of `m` and to `0` at the other shifts. The border has width `4m` and the order is `4n + 4m`. The size
`n / m` of the kernel may be even or odd. For `m = 1` the condition is: sum `-4` at every non-zero shift.
Case not covered: the sums `-4(m-1)` and `4` of HC/T3/BorderCheck.lean, and groups that are not cyclic.

Whose it is, as our reading notes say. The general family is in K. Kumar's research notes (github.com/vatskishan03/Hadamard,
file NOTES.md of the folder "search", section 18), stated there without proof, with a cyclic quotient. The case `m = 1`, `n` even is
Proposition 2 of hexagon:2611.00637v1 (byline Claude; contributors E. Hasani, A. Nellore, R. Ward), pp. 5-6, which has
an explicit border and a proof (the paper names it after Wallis and Whiteman, and says, p. 21, that Spence, Theorem
2.1, states it for the cyclic group and that Yamada, Theorem 1, has the same border around another array; neither was
read);
the case `m = 1`, `n` odd is Theorem 12 of J. Wallis and A. L. Whiteman, 1972. The Lean theorem used here is
`HC.BorderedGen.full_hasOrder` (HC/BorderedGen.lean), a port. The preprint and its record page were read in the check of this file (28 Dec 2026); Kumar's notes and Wallis and Whiteman 1972 were not opened again for it.

Data. `n`, `m`, four masks `ma mb mc md` below `2^n` (bit `x` set means entry `x` is `-1`, as in HC/T3/Checker.lean), and
two lists of `4m` masks below `2^(4m)`: the columns of the left border `F`, the rows of the top border `E`. Bit `m*I + x`
of a border mask is the entry at `(I, x)`, `I` the block, `x` in `Z/m`; a set bit means `-1`.

What the kernel checks (`wCheck`):
1. `wGuard`: `n` and `m` are not 0, `n = m * (n/m)`, the masks have no stray bit, the lists have the right length.
2. `orthOK` for `F` and for `E`: two different words differ in `2m` places. So `F` and `E` are Hadamard of order `4m`.
3. `cornerOK` (from HC/T3/BorderCheck.lean): with `K₀` the array of the coset sums, counted from the masks, each entry of
   `E K₀ᵀ F` is `4m` or `-4m`. The corner is `C = -E K₀ᵀ F / 4m`; it is not data. The relation `K₀ Eᵀ + F Cᵀ = 0` and the
   fact that `C` is Hadamard are proved from this, not assumed.
4. `lagsW`: at each lag `t` from 1 to `n/2` the four agreement counts sum to `2n`, or to `2n - 2m` if `m` divides `t`.
   By `paf_ofMask` this says that the autocorrelations sum to `0`, or to `-4m`. The other lags follow by
   `exists_half_lag`.
For a large `n` the lag loop can be cut into pieces in separate theorems (`lagsW_join`, `wCheck_intro`).
-/
import HC.BorderedGen
import HC.T3.BorderCheck

open Matrix

namespace HC
namespace T3

open HC.Cert (ofMask ofMask_pm)
open HC.Bordered (red red_surjective gsQ gram_comm isHadamard_of)

/-! ### 1. The lag loop -/

/-- The four agreement counts at lag `t` have the sum asked by the case W. -/
def lagW (n m ma mb mc md t : ℕ) : Bool :=
  Nat.beq (agree n ma t + agree n mb t + agree n mc t + agree n md t + (bif Nat.beq (t % m) 0 then 2 * m else 0))
    (2 * n)

/-- `lagW` at the lags `lo, …, lo + len - 1`. -/
def lagsW (n m ma mb mc md lo : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => lagsW n m ma mb mc md lo j && lagW n m ma mb mc md (lo + j)

theorem lagsW_spec {n m ma mb mc md lo len : ℕ} (h : lagsW n m ma mb mc md lo len = true) :
    ∀ t, lo ≤ t → t < lo + len → lagW n m ma mb mc md t = true := by
  induction len with
  | zero => intro t h1 h2; omega
  | succ j ih =>
    simp only [lagsW, Bool.and_eq_true] at h
    intro t h1 h2
    rcases Nat.lt_or_ge t (lo + j) with hlt | hge
    · exact ih h.1 t h1 hlt
    · obtain rfl : t = lo + j := by omega
      exact h.2

/-- Two consecutive pieces of the lag loop. -/
theorem lagsW_join {n m ma mb mc md lo a b lo' c : ℕ} (h1 : lagsW n m ma mb mc md lo a = true)
    (h2 : lagsW n m ma mb mc md lo' b = true) (hl : lo' = lo + a) (hc : c = a + b) :
    lagsW n m ma mb mc md lo c = true := by
  subst hl hc
  induction b with
  | zero => exact h1
  | succ b ih =>
    simp only [lagsW, Bool.and_eq_true] at h2
    show (lagsW n m ma mb mc md lo (a + b) && lagW n m ma mb mc md (lo + (a + b))) = true
    rw [ih h2.1, ← Nat.add_assoc, h2.2]; rfl

/-- The lag loop gives the autocorrelation hypothesis of the case W. -/
theorem pafSum_of_lagsW {n m ma mb mc md : ℕ} [NeZero n] (hm : m ∣ n)
    (h : lagsW n m ma mb mc md 1 (n / 2) = true) :
    ∀ s : ZMod n, s ≠ 0 →
      paf (ofMask n ma) s + paf (ofMask n mb) s + paf (ofMask n mc) s + paf (ofMask n md) s =
        if ZMod.castHom hm (ZMod m) s = 0 then -(4 * (m : ℤ)) else 0 := by
  intro s hs
  obtain ⟨t, ht1, ht2, hst⟩ := exists_half_lag s hs
  have hsum := lagsW_spec h t ht1 (by omega)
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
  simp only [lagW, nbeq_iff] at hsum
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

/-! ### 2. A list of `4m` orthogonal words is a Hadamard matrix -/

/-- The place of `(I, x)` in a word. -/
def pos4 {m : ℕ} (p : Fin 4 × ZMod m) : ℕ := m * p.1.val + p.2.val

theorem pos4_lt {m : ℕ} [NeZero m] (p : Fin 4 × ZMod m) : pos4 p < 4 * m := by
  have h1 := p.1.2
  have h2 := ZMod.val_lt p.2
  have h3 : m * (p.1.val + 1) ≤ m * 4 := Nat.mul_le_mul_left m (by omega)
  unfold pos4
  rw [Nat.mul_add] at h3
  omega

theorem pos4_inj {m : ℕ} [NeZero m] {p q : Fin 4 × ZMod m} (h : pos4 p = pos4 q) : p = q := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : ∀ r : Fin 4 × ZMod m, pos4 r / m = r.1.val := fun r => by
    rw [pos4, Nat.mul_add_div hm0, Nat.div_eq_of_lt (ZMod.val_lt r.2), Nat.add_zero]
  have hr : ∀ r : Fin 4 × ZMod m, pos4 r % m = r.2.val := fun r => by
    rw [pos4, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt r.2)]
  refine Prod.ext (Fin.ext ?_) (ZMod.val_injective m ?_)
  · rw [← hd p, ← hd q, h]
  · rw [← hr p, ← hr q, h]

/-- Two different words of a list that passes `orthOK` are orthogonal. -/
theorem word_orth' {m : ℕ} [NeZero m] {L : List ℕ} (h : orthOK m L = true) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (hij : i ≠ j) : ∑ p, word m L i p * word m L j p = 0 := by
  have hp := List.pairwise_iff_getElem.mp (orthOK_spec h)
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

/-- The matrix whose rows are the words of the list. -/
def rowsM (m : ℕ) (L : List ℕ) : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ := fun i p => word m L (pos4 i) p

theorem rowsM_pm (m : ℕ) (L : List ℕ) : PM (rowsM m L) := fun _ _ => sg_pm _ _

theorem card4 (m : ℕ) [NeZero m] : (Fintype.card (Fin 4 × ZMod m) : ℤ) = 4 * m := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; push_cast; ring

theorem rowsM_gram {m : ℕ} [NeZero m] {L : List ℕ} (hL : L.length = 4 * m) (h : orthOK m L = true) :
    rowsM m L * (rowsM m L)ᵀ = (4 * m : ℤ) • (1 : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ p, rowsM m L i p * (rowsM m L)ᵀ p i = 1 := fun p => by
      rw [Matrix.transpose_apply]
      rcases rowsM_pm m L i p with h | h <;> rw [h] <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte, smul_eq_mul]
    exact card4 m
  · rw [ite_eq_right hij, smul_zero]
    exact word_orth' h (by rw [hL]; exact pos4_lt i) (by rw [hL]; exact pos4_lt j) fun h' => hij (pos4_inj h')

/-! ### 3. The checker and its soundness -/

/-- Sizes and stray bits. -/
def wGuard (n m ma mb mc md : ℕ) (FL EL : List ℕ) : Bool :=
  (n != 0) && (m != 0) && Nat.beq n (m * (n / m)) &&
    maskOK n ma && maskOK n mb && maskOK n mc && maskOK n md &&
    lenIs (4 * m) FL && lenIs (4 * m) EL && allK (maskOK (4 * m)) FL && allK (maskOK (4 * m)) EL

/-- All the conditions except the lag loop. -/
def wSmall (n m ma mb mc md : ℕ) (FL EL : List ℕ) : Bool :=
  wGuard n m ma mb mc md FL EL && orthOK m FL && orthOK m EL && cornerOK m (n / m) ma mb mc md FL EL

/-- The checker. `n`, `m`, the four masks, the columns of `F`, the rows of `E`. -/
def wCheck (n m ma mb mc md : ℕ) (FL EL : List ℕ) : Bool :=
  wSmall n m ma mb mc md FL EL && lagsW n m ma mb mc md 1 (n / 2)

/-- The checker from its two parts, for a check cut in pieces. -/
theorem wCheck_intro {n m ma mb mc md : ℕ} {FL EL : List ℕ} (h1 : wSmall n m ma mb mc md FL EL = true)
    (h2 : lagsW n m ma mb mc md 1 (n / 2) = true) : wCheck n m ma mb mc md FL EL = true := by
  rw [wCheck, h1, h2]; rfl

/-- **Soundness.** If the checker returns `true` there is a Hadamard matrix of order `4n + 4m`. The proof goes through
`HC.BorderedGen.full_hasOrder` (the case W); no hypothesis on the border is left. -/
theorem wCheck_sound (n m ma mb mc md : ℕ) (FL EL : List ℕ)
    (h : wCheck n m ma mb mc md FL EL = true) : HasOrder (4 * n + 4 * m) := by
  simp only [wCheck, wSmall, wGuard, Bool.and_eq_true, bne_iff_ne, ne_eq, nbeq_iff, lenIs_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hm0⟩, hk⟩, -⟩, -⟩, -⟩, -⟩, hFL⟩, hEL⟩, -⟩, -⟩, hF⟩, hE⟩, hC⟩, hl⟩ := h
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm0⟩
  have hm : m ∣ n := ⟨n / m, hk⟩
  have hq : (4 * m : ℤ) ≠ 0 := by
    have : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
    omega
  let F : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ := (rowsM m FL)ᵀ
  let E : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ := rowsM m EL
  let K := gsQ (red hm) (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md)
  let C : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ := fun i j => if 0 < (E * Kᵀ * F) i j then -1 else 1
  have hval : ∀ i j, ((E * Kᵀ * F) i j).natAbs = 4 * m := by
    intro i j
    have hi : pos4 i < EL.length := by rw [hEL]; exact pos4_lt i
    have hj : pos4 j < FL.length := by rw [hFL]; exact pos4_lt j
    rw [← cornerOK_spec hC (FL.getD (pos4 j) 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      (EL.getD (pos4 i) 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ← sum_blocks,
      Matrix.mul_assoc, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← gsQ_word hm hk]
    rfl
  have hCf : (4 * m : ℤ) • C = -(E * Kᵀ * F) := by
    ext i j
    have hv := hval i j
    show (4 * (m : ℤ)) * (if 0 < (E * Kᵀ * F) i j then (-1 : ℤ) else 1) = -((E * Kᵀ * F) i j)
    split_ifs with h0 <;> omega
  have hCpm : PM C := fun i j => by
    show (if _ then (-1 : ℤ) else 1) = 1 ∨ (if _ then (-1 : ℤ) else 1) = -1
    split_ifs <;> simp
  have hFF : F * Fᵀ = (4 * m : ℤ) • (1 : Matrix (Fin 4 × ZMod m) (Fin 4 × ZMod m) ℤ) := by
    refine gram_comm rfl F _ hq ?_
    show (rowsM m FL)ᵀᵀ * (rowsM m FL)ᵀ = _
    rw [Matrix.transpose_transpose]
    exact rowsM_gram hFL hF
  have hFh : F.IsHadamard :=
    isHadamard_of F (fun i j => rowsM_pm m FL j i) (by rw [card4]; exact hFF)
  have hEh : E.IsHadamard := isHadamard_of E (rowsM_pm m EL) (by rw [card4]; exact rowsM_gram hEL hE)
  have hlin : K * Eᵀ + F * Cᵀ = 0 := by
    have h1 : (4 * m : ℤ) • (F * Cᵀ) = (4 * m : ℤ) • (-(K * Eᵀ)) := by
      calc (4 * m : ℤ) • (F * Cᵀ) = F * ((4 * m : ℤ) • C)ᵀ := by rw [Matrix.transpose_smul, Matrix.mul_smul]
        _ = -((F * Fᵀ) * (K * Eᵀ)) := by
            rw [hCf, Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose K, Matrix.mul_assoc]
        _ = (4 * m : ℤ) • (-(K * Eᵀ)) := by rw [hFF, Matrix.smul_mul, Matrix.one_mul, smul_neg]
    rw [smul_right_injective _ hq h1, add_neg_cancel]
  have hcore : BorderedGen.FullCore (red hm) (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md) := fun s hs => by
    rw [ZMod.card]; exact pafSum_of_lagsW hm hl s hs
  have hCh := BorderedGen.full_corner_isHadamard (red_surjective hm) (ofMask_pm n ma) (ofMask_pm n mb) (ofMask_pm n mc)
    (ofMask_pm n md) hcore F E C hFh hEh hCpm hlin
  have := BorderedGen.full_hasOrder (red hm) (red_surjective hm) (ofMask n ma) (ofMask n mb) (ofMask n mc) (ofMask n md)
    (ofMask_pm n ma) (ofMask_pm n mb) (ofMask_pm n mc) (ofMask_pm n md) hcore F E C hFh hEh hCh hlin
  simpa only [ZMod.card] using this

/-! ### 4. Small instances and negative controls

Orders 20 and 36, classical. The data were found by a small script; the kernel `n / m` has even size in both. -/

/-- Order 20 = 4*4 + 4 (`n = 4`, `m = 1`). -/
theorem hasOrder_20_viaWCheck : HasOrder 20 :=
  wCheck_sound 4 1 12 10 8 12 [0, 10, 12, 6] [8, 4, 2, 14] (by decide +kernel)

/-- Columns of `F` for order 36. -/
def fW36 : List ℕ := [2738, 2841, 1209, 2003, 3456, 368, 712, 3, 3162, 2539, 3681, 1834]
/-- Rows of `E` for order 36. -/
def eW36 : List ℕ := [3744, 3928, 56, 1284, 724, 2540, 2114, 1522, 906, 2870, 1646, 3230]

/-- Order 36 = 4*6 + 12 (`n = 6`, `m = 3`). -/
theorem hasOrder_36_viaWCheck : HasOrder 36 :=
  wCheck_sound 6 3 40 56 48 40 fW36 eW36 (by decide +kernel)

/-- Negative control, lag loop: entry 0 of `a` flipped. -/
example : lagsW 6 3 41 56 48 40 1 3 = false ∧ wCheck 6 3 41 56 48 40 fW36 eW36 = false := by decide +kernel

/-- Negative control, border: one bit of word 0 of `F` flipped. -/
example : orthOK 1 [1, 10, 12, 6] = false ∧ wCheck 4 1 12 10 8 12 [1, 10, 12, 6] [8, 4, 2, 14] = false := by
  decide +kernel

/-- Negative control, guard only: a stray bit at position `n` of `a`. The decoded sequence is the same. -/
example : wCheck 4 1 28 10 8 12 [0, 10, 12, 6] [8, 4, 2, 14] = false := by decide +kernel

/-- Negative control, corner only: with row 0 of `F` negated the words are still orthogonal, the corner fails. -/
example : orthOK 1 [1, 11, 13, 7] = true ∧ cornerOK 1 4 12 10 8 12 [1, 11, 13, 7] [8, 4, 2, 14] = false ∧
    wCheck 4 1 12 10 8 12 [1, 11, 13, 7] [8, 4, 2, 14] = false := by decide +kernel

end T3
end HC
