/-
Kolpakov's packets, checked by machine. Part 2: Lemma 4 (i), Lemma 4 (ii), Lemma 5, base cases.

The mathematics of this file is NOT ours: Alexander Kolpakov, "Hadamard orders in short intervals", hexagonmath
2612.00445 v3 (10 December 2026), Section 2, pp. 2-3. The proofs follow that text; C. Young (hexagonmath 2612.06253,
Section 2.1) gives the same rules. The definition and the differences of form are recorded in KolpakovDefs.lean.
-/
import HC.Attack.Packet.KolpakovDefs

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix Kronecker

namespace HC
namespace Packet

open Asym HC.Sub

noncomputable
section

/-! ### Lengths `0` and `1` -/

/-- Direct sum of copies of the Hadamard matrix of order two. -/
def hadC (κ : Type*) [DecidableEq κ] : Matrix (Bool × κ) (Bool × κ) ℤ := fun p q =>
  if p.2 = q.2 then (if p.1 = true ∧ q.1 = true then -1 else 1) else 0

theorem hadC_transpose (κ : Type*) [DecidableEq κ] : (hadC κ)ᵀ = hadC κ := by
  ext p q
  simp only [Matrix.transpose_apply, hadC, eq_comm (a := q.2), and_comm (a := q.1 = true)]

theorem hadC_sparse (κ : Type*) [DecidableEq κ] : Sparse Prod.fst (hadC κ) := by
  have h : RowSp Prod.fst (hadC κ) := by
    rintro ⟨b, x⟩ c
    refine ⟨(c, x), rfl, ?_, ?_⟩
    · simp only [hadC, ite_true]
      split_ifs <;> simp
    · rintro ⟨c', x'⟩ hc hne
      have hc : c' = c := hc
      subst hc
      exact ite_eq_right fun hx : x = x' => hne (by rw [hx])
  exact ⟨h, by rw [hadC_transpose]; exact h⟩

theorem hadC_sq (κ : Type*) [Fintype κ] [DecidableEq κ] :
    hadC κ * hadC κ = (2 : ℤ) • (1 : Matrix (Bool × κ) (Bool × κ) ℤ) := by
  ext ⟨b, x⟩ ⟨c, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hxy : x = y
  · subst hxy
    cases b <;> cases c <;> simp [hadC]
  · cases b <;> cases c <;> simp [hadC, hxy]

theorem hadC_gram (N : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    lift N (hadC κ) * dag (lift N (hadC κ))
      = ((2 : ℕ) : A N) • (1 : Matrix (Bool × κ) (Bool × κ) (A N)) := by
  rw [dag_lift, hadC_transpose, ← lift_mul, hadC_sq]
  exact lift_smul_one 2

theorem isPacket_one (N : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    IsPacket N Prod.fst 1 fun _ => hadC κ := by
  refine ⟨fun _ _ => hadC_sparse κ, ?_⟩
  have h : poly N 1 (fun _ => hadC κ) = lift N (hadC κ) := by
    simp [poly, mono_zero]
  rw [h, hadC_gram]

/-- Length one is available at every width. -/
theorem plen_one (v : ℕ) : PLen (v + 1) 1 := by
  intro N _ _
  exact ⟨Bool × Fin (2 ^ v), inferInstance, inferInstance, Prod.fst, _,
    card_bool_prod (Fintype.card_fin _), balanced_fst _, isPacket_one N _⟩

/-- Length zero (not in the source; a convention that costs nothing). -/
theorem plen_zero (v : ℕ) : PLen (v + 1) 0 := by
  intro N _ _
  refine ⟨Bool × Fin (2 ^ v), inferInstance, inferInstance, Prod.fst, fun _ => 0,
    card_bool_prod (Fintype.card_fin _), balanced_fst _, fun s hs => absurd hs (Nat.not_lt_zero s), ?_⟩
  rw [poly_zero_len, Matrix.zero_mul, Nat.mul_zero, Nat.cast_zero, zero_smul]

/-! ### Lemma 5, first half: from packets to full witnesses -/

/-- The direct sum of two copies of `W`, one on each colour class. -/
def wal {κ : Type*} (W : Matrix κ κ ℤ) : Matrix (Bool × κ) (Bool × κ) ℤ := fun p q =>
  if p.1 = q.1 then W p.2 q.2 else 0

theorem wal_gram {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℤ}
    (hW : W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) :
    wal W * (wal W)ᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix (Bool × κ) (Bool × κ) ℤ) := by
  ext ⟨b, x⟩ ⟨c, y⟩
  have h := congrFun (congrFun hW x) y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> cases c <;> simp [wal, Matrix.one_apply, h]

/-- Each row of a coefficient selects one signed row of each Walsh block: the product has only signs. -/
theorem RowSp.mul_wal {ρ κ : Type*} [Fintype κ] {M : Matrix ρ (Bool × κ) ℤ}
    {W : Matrix κ κ ℤ} (h : RowSp Prod.fst M) (hW : ∀ x y, W x y = 1 ∨ W x y = -1) (i : ρ)
    (q : Bool × κ) : (M * wal W) i q = 1 ∨ (M * wal W) i q = -1 := by
  obtain ⟨j, hj, hs, h0⟩ := h i q.1
  have key : (M * wal W) i q = M i j * W j.2 q.2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [wal, ite_eq_left hj]
    · intro j' _ hne
      by_cases hc : j'.1 = q.1
      · rw [h0 j' hc hne, zero_mul]
      · rw [wal, ite_eq_right hc, mul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  rw [key]
  rcases hs with hs | hs <;> rcases hW j.2 q.2 with h | h <;> rw [hs, h] <;> norm_num

/-- A polynomial with sign coefficients is signed on the arc. -/
theorem sig_poly {N a : ℕ} {ι : Type*} {V : ℕ → Matrix ι ι ℤ} {i j : ι} (ha : a ≤ N)
    (h : ∀ s < a, V s i j = 1 ∨ V s i j = -1) : Sig (arc a) (poly N a V i j) := by
  have h1 : Sig (arc 1) (1 : A N) := by rw [Sub.arc_one]; exact sig_one
  have := sig_cat (N := N) 1 a (fun s => ((V s i j : ℤ) : A N))
    (fun s => by have := sig_pm_mul (h s s.isLt) h1; rwa [mul_one] at this) (by omega)
  rw [poly_apply, Finset.sum_range]
  simpa only [mul_one] using this

/-- **Kolpakov, Lemma 5, first half.** A packet times the Walsh blocks is a full witness of the same length and
width. -/
theorem PLen.toKLen {w a : ℕ} (h : PLen w a) : Sub.KLen w a := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by have := h.pos; omega⟩
  intro N _ hN
  obtain ⟨V, hV, hG⟩ := h.exists_on (Fin (2 ^ v)) (Fintype.card_fin _) N hN
  obtain ⟨W, hW, hWW⟩ := exists_pm_orth (Fin (2 ^ v)) (Fintype.card_fin _)
  have hc := card_bool_prod (κ := Fin (2 ^ v)) (Fintype.card_fin _)
  have hD : lift N (wal W) * dag (lift N (wal W))
      = ((2 ^ v : ℕ) : A N) • (1 : Matrix (Bool × Fin (2 ^ v)) (Bool × Fin (2 ^ v)) (A N)) := by
    rw [dag_lift, ← lift_mul, wal_gram hWW, Fintype.card_fin]
    exact lift_smul_one _
  have hp : poly N a V * lift N (wal W) = poly N a fun s => V s * wal W := by
    rw [poly, poly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, lift_mul]
  refine ⟨_, inferInstance, inferInstance, poly N a V * lift N (wal W), hc, fun p q => ?_, ?_⟩
  · rw [hp]
    exact sig_poly hN fun s hs => (hV s hs).1.mul_wal hW p q
  · rw [gram_mul hG hD, hc]
    congr 1
    push_cast
    ring

/-- **Kolpakov, Lemma 5.** A packet of length `a ≥ 1` and width `2 ^ w` gives a Hadamard matrix of order
`2 ^ w * a`. -/
theorem PLen.hasOrder {w a : ℕ} (h : PLen w a) (ha : 0 < a) : HasOrder (2 ^ w * a) :=
  hasOrder_of_klen h.toKLen ha

/-! ### Lemma 4 (i): the product -/

/-- The coefficients of `diag(T^(b χ)) B`. -/
def joinC {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (b : ℕ) (B : ℕ → Matrix ι ι ℤ)
    (s : ℕ) : Matrix ι ι ℤ :=
  if s < b then proj χ false * B s else proj χ true * B (s - b)

theorem poly_joinC {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (b : ℕ)
    (B : ℕ → Matrix ι ι ℤ) :
    poly N (b + b) (joinC χ b B) = del N χ ((b : ℕ) : ZMod N) * poly N b B := by
  rw [poly_add, del_mul_poly]
  congr 1
  · exact poly_congr fun s hs => ite_eq_left hs
  · congr 1
    refine poly_congr fun s _ => ?_
    rw [joinC, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The coefficients of `A(T^(2b)) diag(T^(b χ)) B(T)`. -/
def prodC {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (b : ℕ) (U B : ℕ → Matrix ι ι ℤ)
    (s : ℕ) : Matrix ι ι ℤ :=
  U (s / (b + b)) * joinC χ b B (s % (b + b))

theorem poly_prodC {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (a b : ℕ)
    (U B : ℕ → Matrix ι ι ℤ) :
    poly N (a * (b + b)) (prodC χ b U B)
      = (poly N a U).map (dil N (b + b)) * (del N χ ((b : ℕ) : ZMod N) * poly N b B) := by
  rw [poly_mul_len, poly_map_dil, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, ← poly_joinC, lift_mul_poly]
  congr 1
  refine poly_congr fun s hs => ?_
  have h1 : (q * (b + b) + s) / (b + b) = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]
  have h2 : (q * (b + b) + s) % (b + b) = s := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [prodC, h1, h2]

/-- The product of two packets with a common colouring. No size condition on `N` is needed here. -/
theorem IsPacket.mul {N a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → Bool}
    {U B : ℕ → Matrix ι ι ℤ} (hU : IsPacket N χ a U) (hB : IsPacket N χ b B) :
    IsPacket N χ (a * (b + b)) (prodC χ b U B) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have hb : 0 < b + b := Nat.pos_of_ne_zero fun h => by rw [h] at hs; simp at hs
    have h1 : s / (b + b) < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h2 := Nat.mod_lt s hb
    rw [prodC, joinC]
    split_ifs with h
    · exact (hU.1 _ h1).mul (hB.1 _ h) false
    · exact (hU.1 _ h1).mul (hB.1 _ (by omega)) true
  · rw [poly_prodC, gram_mul (gram_map_dil _ hU.2) (gram_mul (del_gram χ _) hB.2)]
    congr 1
    push_cast
    ring

/-- **Kolpakov, Lemma 4 (i).** Lengths `a` and `b` at a common width give the length `2 a b` at that width. -/
theorem PLen.mul {w a b : ℕ} (ha : PLen w a) (hb : PLen w b) : PLen w (2 * a * b) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by have := ha.pos; omega⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simpa using plen_zero v
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simpa using plen_zero v
  intro N _ hN
  have h1 : a ≤ 2 * a * b := by nlinarith
  have h2 : b ≤ 2 * a * b := by nlinarith
  obtain ⟨U, hU⟩ := ha.exists_on (Fin (2 ^ v)) (Fintype.card_fin _) N (h1.trans hN)
  obtain ⟨B, hB⟩ := hb.exists_on (Fin (2 ^ v)) (Fintype.card_fin _) N (h2.trans hN)
  have hP := hU.mul hB
  rw [show a * (b + b) = 2 * a * b by ring] at hP
  exact ⟨_, inferInstance, inferInstance, _, _, card_bool_prod (Fintype.card_fin _), balanced_fst _, hP⟩

/-! ### Lemma 4 (ii): the insertion -/

/-- Gram identity of `[[P, Q], [-w Q*, w P*]]` when `P` and `Q` commute. -/
theorem block_gram {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι (A N)}
    {w ca cb : A N} (hw : w * inv w = 1) (hPQ : P * Q = Q * P)
    (hP : P * dag P = ca • (1 : Matrix ι ι (A N))) (hP' : dag P * P = ca • (1 : Matrix ι ι (A N)))
    (hQ : Q * dag Q = cb • (1 : Matrix ι ι (A N))) (hQ' : dag Q * Q = cb • (1 : Matrix ι ι (A N))) :
    Matrix.fromBlocks P Q (-(w • dag Q)) (w • dag P)
        * dag (Matrix.fromBlocks P Q (-(w • dag Q)) (w • dag P))
      = (ca + cb) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (A N)) := by
  have hd : dag Q * dag P = dag P * dag Q := by rw [← dag_mul, ← dag_mul, hPQ]
  rw [dag_fromBlocks, dag_neg, dag_smul, dag_smul, dag_dag, dag_dag, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hPQ, hd, hP, hP',
    hQ, hQ', smul_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_smul]
  · exact neg_add_cancel _
  · exact neg_add_cancel _
  · match_scalars
    linear_combination (ca + cb) * hw

theorem poly_kron_one {N n : ℕ} {ι κ : Type*} [DecidableEq κ] (V : ℕ → Matrix ι ι ℤ) :
    poly N n (fun s => V s ⊗ₖ (1 : Matrix κ κ ℤ)) = poly N n V ⊗ₖ (1 : Matrix κ κ (A N)) := by
  ext ⟨i, x⟩ ⟨j, y⟩ : 1
  rw [Matrix.kroneckerMap_apply, poly_apply, poly_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : x = y
  · subst h; simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h]

theorem poly_one_kron {N n : ℕ} {ι κ : Type*} [DecidableEq ι] (V : ℕ → Matrix κ κ ℤ) :
    poly N n (fun s => (1 : Matrix ι ι ℤ) ⊗ₖ V s) = (1 : Matrix ι ι (A N)) ⊗ₖ poly N n V := by
  ext ⟨x, i⟩ ⟨y, j⟩ : 1
  rw [Matrix.kroneckerMap_apply, poly_apply, poly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : x = y
  · subst h; simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h]

theorem dag_kron_one {N : ℕ} {ι κ : Type*} [DecidableEq κ] (X : Matrix ι ι (A N)) :
    dag (X ⊗ₖ (1 : Matrix κ κ (A N))) = dag X ⊗ₖ (1 : Matrix κ κ (A N)) := by
  ext ⟨i, x⟩ ⟨j, y⟩ : 1
  by_cases h : x = y
  · subst h; simp [dag_apply, Matrix.kroneckerMap_apply]
  · simp [dag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

theorem dag_one_kron {N : ℕ} {ι κ : Type*} [DecidableEq ι] (X : Matrix κ κ (A N)) :
    dag ((1 : Matrix ι ι (A N)) ⊗ₖ X) = (1 : Matrix ι ι (A N)) ⊗ₖ dag X := by
  ext ⟨x, i⟩ ⟨y, j⟩ : 1
  by_cases h : x = y
  · subst h; simp [dag_apply, Matrix.kroneckerMap_apply]
  · simp [dag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

theorem poly_blocks {N n : ℕ} {ι : Type*} (P Q R S : ℕ → Matrix ι ι ℤ) :
    poly N n (fun s => Matrix.fromBlocks (P s) (Q s) (R s) (S s))
      = Matrix.fromBlocks (poly N n P) (poly N n Q) (poly N n R) (poly N n S) := by
  ext (i | i) (j | j) : 1 <;> simp [poly_apply]

theorem poly_neg {N n : ℕ} {ι : Type*} (V : ℕ → Matrix ι ι ℤ) :
    poly N n (fun s => -V s) = -poly N n V := by
  ext i j : 1
  simp [poly_apply]

/-- The coefficients of `E = C diag(T^((a+b) χ)) V`: support `[0, a)` and `[a+b, 2a+b)`. -/
def outC {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (a b : ℕ) (C : Matrix ι ι ℤ)
    (V : ℕ → Matrix ι ι ℤ) (s : ℕ) : Matrix ι ι ℤ :=
  if s < a then C * (proj χ false * V s)
  else if s < a + b then 0 else C * (proj χ true * V (s - (a + b)))

/-- The coefficients of `T^a W`: support `[a, a+b)`. -/
def midC {κ : Type*} (a b : ℕ) (W : ℕ → Matrix κ κ ℤ) (s : ℕ) : Matrix κ κ ℤ :=
  if s < a then 0 else if s < a + b then W (s - a) else 0

theorem poly_outC {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → Bool) (a b : ℕ)
    (C : Matrix ι ι ℤ) (V : ℕ → Matrix ι ι ℤ) :
    poly N (a + b + a) (outC χ a b C V)
      = lift N C * (del N χ ((a + b : ℕ) : ZMod N) * poly N a V) := by
  rw [poly_add, poly_add, del_mul_poly, Matrix.mul_add, Matrix.mul_smul, lift_mul_poly, lift_mul_poly]
  have h1 : poly N b (fun s => outC χ a b C V (a + s)) = 0 := poly_eq_zero fun s hs => by
    rw [outC, ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [h1, smul_zero, add_zero]
  congr 1
  · exact poly_congr fun s hs => ite_eq_left hs
  · congr 1
    refine poly_congr fun s _ => ?_
    rw [outC, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem poly_midC {N : ℕ} {κ : Type*} (a b : ℕ) (W : ℕ → Matrix κ κ ℤ) :
    poly N (a + b + a) (midC a b W) = mono ((a : ℕ) : ZMod N) • poly N b W := by
  rw [poly_add, poly_add]
  have h1 : poly N a (midC a b W) = 0 := poly_eq_zero fun s hs => ite_eq_left hs
  have h2 : poly N a (fun s => midC a b W (a + b + s)) = 0 := poly_eq_zero fun s _ => by
    rw [midC, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, h2, smul_zero, add_zero, zero_add]
  congr 1
  refine poly_congr fun s hs => ?_
  rw [midC, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The coefficients of `[[E ⊗ I, I ⊗ T^a W], [-(I ⊗ T^a W)#, (E ⊗ I)#]]`, with `X# = T^(2a+b-1) X*`. -/
def insC {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (χ : ι → Bool) (a b : ℕ)
    (C : Matrix ι ι ℤ) (V : ℕ → Matrix ι ι ℤ) (W : ℕ → Matrix κ κ ℤ) (s : ℕ) :
    Matrix ((ι × κ) ⊕ (ι × κ)) ((ι × κ) ⊕ (ι × κ)) ℤ :=
  Matrix.fromBlocks (outC χ a b C V s ⊗ₖ (1 : Matrix κ κ ℤ)) ((1 : Matrix ι ι ℤ) ⊗ₖ midC a b W s)
    (-((1 : Matrix ι ι ℤ) ⊗ₖ midC a b W (a + b + a - 1 - s))ᵀ)
    (outC χ a b C V (a + b + a - 1 - s) ⊗ₖ (1 : Matrix κ κ ℤ))ᵀ

/-- At each time only the diagonal blocks or only the off-diagonal blocks are active. -/
theorem insC_sparse {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {χ : ι → Bool}
    {ψ : κ → Bool} {a b : ℕ} {C : Matrix ι ι ℤ} {V : ℕ → Matrix ι ι ℤ} {W : ℕ → Matrix κ κ ℤ}
    (hC : Sparse χ C) (hV : ∀ s < a, Sparse χ (V s)) (hW : ∀ s < b, Sparse ψ (W s)) {s : ℕ}
    (hs : s < a + b + a) : Sparse (Sum.elim (xcol χ ψ) (xcol χ ψ)) (insC χ a b C V W s) := by
  have hout : ∀ t < a + b + a, ¬ (a ≤ t ∧ t < a + b) →
      Sparse χ (outC χ a b C V t) ∧ midC a b W t = 0 := by
    intro t ht hn
    by_cases h1 : t < a
    · rw [outC, midC, ite_eq_left h1, ite_eq_left h1]
      exact ⟨hC.mul (hV t h1) false, rfl⟩
    · have h2 : ¬ t < a + b := fun h => hn ⟨by omega, h⟩
      rw [outC, midC, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      exact ⟨hC.mul (hV _ (by omega)) true, rfl⟩
  have hmid : ∀ t, a ≤ t → t < a + b → outC χ a b C V t = 0 ∧ Sparse ψ (midC a b W t) := by
    intro t h1 h2
    have h1' : ¬ t < a := by omega
    rw [outC, midC, ite_eq_right h1', ite_eq_right h1', ite_eq_left h2, ite_eq_left h2]
    exact ⟨rfl, hW _ (by omega)⟩
  by_cases h : a ≤ s ∧ s < a + b
  · obtain ⟨e1, s1⟩ := hmid s h.1 h.2
    obtain ⟨e2, s2⟩ := hmid (a + b + a - 1 - s) (by omega) (by omega)
    rw [insC, e1, e2, Matrix.zero_kronecker, Matrix.transpose_zero]
    exact (s1.one_kron χ).blocks_anti (s2.one_kron χ).transpose.neg
  · obtain ⟨s1, e1⟩ := hout s hs h
    obtain ⟨s2, e2⟩ := hout (a + b + a - 1 - s) (by omega) (by omega)
    rw [insC, e1, e2, Matrix.kronecker_zero, Matrix.transpose_zero, neg_zero]
    exact (s1.kron_one ψ).blocks_diag (s2.kron_one ψ).transpose

theorem kron_one_gram {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X Y : Matrix ι ι (A N)} {c : A N} (h : X * Y = c • (1 : Matrix ι ι (A N))) :
    (X ⊗ₖ (1 : Matrix κ κ (A N))) * (Y ⊗ₖ (1 : Matrix κ κ (A N)))
      = c • (1 : Matrix (ι × κ) (ι × κ) (A N)) := by
  rw [← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.smul_kronecker, Matrix.one_kronecker_one]

theorem one_kron_gram {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X Y : Matrix κ κ (A N)} {c : A N} (h : X * Y = c • (1 : Matrix κ κ (A N))) :
    ((1 : Matrix ι ι (A N)) ⊗ₖ X) * ((1 : Matrix ι ι (A N)) ⊗ₖ Y)
      = c • (1 : Matrix (ι × κ) (ι × κ) (A N)) := by
  rw [← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- Insertion of a packet of length `b` between the two halves of a packet of length `a`. -/
theorem IsPacket.insert {N a b : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {χ : ι → Bool} {ψ : κ → Bool} {C : Matrix ι ι ℤ} {V : ℕ → Matrix ι ι ℤ}
    {W : ℕ → Matrix κ κ ℤ} (hC : Sparse χ C)
    (hCC : lift N C * dag (lift N C) = ((2 : ℕ) : A N) • (1 : Matrix ι ι (A N)))
    (hV : IsPacket N χ a V) (hW : IsPacket N ψ b W) :
    IsPacket N (Sum.elim (xcol χ ψ) (xcol χ ψ)) (a + b + a) (insC χ a b C V W) := by
  refine ⟨fun s hs => insC_sparse hC hV.1 hW.1 hs, ?_⟩
  set E := lift N C * (del N χ ((a + b : ℕ) : ZMod N) * poly N a V) with hE
  set F := mono ((a : ℕ) : ZMod N) • poly N b W with hF
  have hp : poly N (a + b + a) (insC χ a b C V W)
      = Matrix.fromBlocks (E ⊗ₖ (1 : Matrix κ κ (A N))) ((1 : Matrix ι ι (A N)) ⊗ₖ F)
          (-(mono (((a + b + a : ℕ) : ZMod N) - 1) • dag ((1 : Matrix ι ι (A N)) ⊗ₖ F)))
          (mono (((a + b + a : ℕ) : ZMod N) - 1) • dag (E ⊗ₖ (1 : Matrix κ κ (A N)))) := by
    rw [hE, hF, ← poly_outC, ← poly_midC, ← poly_kron_one, ← poly_one_kron, poly_reflect, poly_reflect,
      ← poly_neg, ← poly_blocks]
    rfl
  have hEE : E * dag E = ((4 * a : ℕ) : A N) • (1 : Matrix ι ι (A N)) := by
    rw [hE, gram_mul hCC (gram_mul (del_gram χ _) hV.2)]
    congr 1
    push_cast
    ring
  have hEE' : dag E * E = ((4 * a : ℕ) : A N) • (1 : Matrix ι ι (A N)) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [hE, poly_zero_len, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Nat.mul_zero, Nat.cast_zero,
        zero_smul]
    · exact gram_comm (isRegular_natCast (by omega)) hEE
  have hm := mono_mul_inv_mono ((a : ℕ) : ZMod N)
  have hFF : F * dag F = ((2 * b : ℕ) : A N) • (1 : Matrix κ κ (A N)) := by
    rw [hF, dag_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm, one_smul, hW.2]
  have hFF' : dag F * F = ((2 * b : ℕ) : A N) • (1 : Matrix κ κ (A N)) := by
    rw [hF, dag_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hm, one_smul, hW.gram']
  rw [hp, block_gram (ca := ((4 * a : ℕ) : A N)) (cb := ((2 * b : ℕ) : A N)) (mono_mul_inv_mono _)]
  · congr 1
    push_cast
    ring
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  · rw [dag_kron_one]; exact kron_one_gram hEE
  · rw [dag_kron_one]; exact kron_one_gram hEE'
  · rw [dag_one_kron]; exact one_kron_gram hFF
  · rw [dag_one_kron]; exact one_kron_gram hFF'

/-- **Kolpakov, Lemma 4 (ii).** Lengths `a` at width `2 ^ w` and `b` at width `2 ^ v` give the length `2 a + b` at
width `2 * 2 ^ w * 2 ^ v`. -/
theorem PLen.insert {w v a b : ℕ} (ha : PLen w a) (hb : PLen v b) : PLen (w + v + 1) (2 * a + b) := by
  obtain ⟨w, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by have := ha.pos; omega⟩
  intro N _ hN
  obtain ⟨V, hV⟩ := ha.exists_on (Fin (2 ^ w)) (Fintype.card_fin _) N (by omega)
  obtain ⟨κ, _, _, ψ, W, hc, -, hW⟩ := hb N (by omega)
  have hP := IsPacket.insert (hadC_sparse _) (hadC_gram N _) hV hW
  rw [show a + b + a = 2 * a + b by ring] at hP
  refine ⟨_, inferInstance, inferInstance, _, _, ?_, ?_, hP⟩
  · rw [Fintype.card_sum, Fintype.card_prod, hc, card_bool_prod (Fintype.card_fin _)]
    ring
  · let σ : (Bool × Fin (2 ^ w)) × κ ≃ (Bool × Fin (2 ^ w)) × κ :=
      Equiv.prodCongr (Equiv.prodCongr Equiv.boolNot (Equiv.refl _)) (Equiv.refl _)
    refine balanced_of_flip (Equiv.sumCongr σ σ) ?_
    rintro (⟨⟨p, x⟩, y⟩ | ⟨⟨p, x⟩, y⟩) <;>
      exact Bool.not_xor p (ψ y)

/-! ### Widening ("direct sums of copies of a packet") -/

theorem PLen.succ {w a : ℕ} (h : PLen w a) : PLen (w + 1) a := by
  intro N _ hN
  obtain ⟨ι, _, _, χ, V, hc, hb, hV⟩ := h N hN
  refine ⟨ι ⊕ ι, inferInstance, inferInstance, Sum.elim χ χ,
    fun s => Matrix.fromBlocks (V s) 0 0 (V s), ?_, ?_, fun s hs => (hV.1 s hs).blocks_diag (hV.1 s hs), ?_⟩
  · rw [Fintype.card_sum, hc, pow_succ, mul_two]
  · let e : {i // χ i = true} ≃ {i // χ i = false} := Fintype.equivOfCardEq hb
    have hcard : ∀ c, Fintype.card {i : ι ⊕ ι // Sum.elim χ χ i = c}
        = Fintype.card {i // χ i = c} + Fintype.card {i // χ i = c} := fun c => by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr Equiv.subtypeSum
    unfold Balanced at hb ⊢
    rw [hcard, hcard, hb]
  · have h0 : poly N a (fun _ => (0 : Matrix ι ι ℤ)) = 0 := poly_eq_zero fun _ _ => rfl
    rw [poly_blocks, h0, dag_fromBlocks, dag_zero, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, hV.2]
    simp

theorem PLen.of_le {w w' a : ℕ} (hw : w ≤ w') (h : PLen w a) : PLen w' a := by
  induction w', hw using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact ih.succ

/-! ### Base cases, examples, controls -/

theorem plen_one_one : PLen 1 1 := plen_one 0

/-- Length two at width two: the example printed in the source, `[[1+z, 1-z], [1-z, 1+z]]` (rows of the Golay pair of
length two), obtained as the product of two packets of length one. -/
theorem plen_one_two : PLen 1 2 := by simpa using plen_one_one.mul plen_one_one

/-- The product rule costs one factor `2` at every width: length `8 = 2 * 2 * 2` at width `2`. -/
example : PLen 1 8 := plen_one_two.mul plen_one_two

/-- The insertion: `3 = 2 * 1 + 1` at width `8`, hence a Hadamard matrix of order `24`. -/
example : HasOrder 24 := (plen_one_one.insert plen_one_one).hasOrder (by norm_num)

/-- `5 = 2 * 2 + 1` at width `8`, then `50 = 2 * 5 * 5` at the same width: a Hadamard matrix of order `400`. -/
example : HasOrder 400 :=
  ((plen_one_two.insert plen_one_one).mul (plen_one_two.insert plen_one_one)).hasOrder (by norm_num)

/-- Negative control: no packet has width one. -/
example (a : ℕ) : ¬ PLen 0 a := fun h => absurd h.pos (lt_irrefl 0)

/-- Negative control: the full sign matrix is not a packet coefficient. -/
example : ¬ RowSp (fun _ : Bool × Bool => true) (fun _ _ => 1 : Matrix Unit (Bool × Bool) ℤ) := by
  intro h
  obtain ⟨j, hj, -⟩ := h () false
  exact Bool.noConfusion hj

end

end Packet
end HC

/-- info: 'HC.Packet.PLen.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Packet.PLen.mul

/-- info: 'HC.Packet.PLen.toKLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HC.Packet.PLen.toKLen
