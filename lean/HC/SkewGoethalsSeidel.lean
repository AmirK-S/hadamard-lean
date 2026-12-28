/-
The skew form of the Goethals-Seidel theorem. No `sorry` in this file.






Content.
* Transfer lemmas (used again by Certificate.lean, Paley.lean, Williamson.lean):
  `isHadamard_of_pm`, `hasOrder_of_isHadamard`, `hasSkewOrder_of_isHadamard`.
* `GS.skew_pair`, `GS.gsMatrix_add_transpose`: if `a` is of skew type, `G + Gᵀ = 2I` for the GS matrix `G`.
  Only the first block matters: the off-diagonal blocks of the array are antisymmetric for every b, c, d
  (block (I,J) at (x,z) is minus block (J,I) at (z,x)), with the back-diagonal x + z = 0 of HC/GoethalsSeidel.lean.
* `GS.gsMatrix_isHadamard`: the GS matrix itself is Hadamard (the proof of `HC.goethalsSeidel` only exposes
  `HasOrder`, so this repeats its last step on the matrix).
* `skewGoethalsSeidel : SkewGoethalsSeidelStatement`, non-vacuity `hasSkewOrder_four_via_gs`.
-/
import HC.GoethalsSeidel

open Matrix

namespace HC

/-- Skew Goethals–Seidel: if moreover the first sequence is of skew type
(`a 0 = 1`, `a (-x) = -a x` for `x ≠ 0`), the GS matrix is skew Hadamard. -/
def SkewGoethalsSeidelStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b c d : ZMod n → ℤ),
    (∀ x, a x = 1 ∨ a x = -1) → (∀ x, b x = 1 ∨ b x = -1) →
    (∀ x, c x = 1 ∨ c x = -1) → (∀ x, d x = 1 ∨ d x = -1) →
    a 0 = 1 → (∀ x, x ≠ 0 → a (-x) = -a x) →
    (∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) →
    HasSkewOrder (4 * n)

section transfer
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A `±1` integer matrix with `H Hᵀ = |ι| I` is Hadamard. -/
theorem isHadamard_of_pm [Nonempty ι] (H : Matrix ι ι ℤ) (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hmul : H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)) : H.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; exact hpm i j
  · rw [conjTranspose_eq_transpose_of_trivial, hmul]
  · exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Move a Hadamard matrix on any index type of size `m` to `Fin m`. -/
theorem hasOrder_of_isHadamard {m : ℕ} {H : Matrix ι ι ℤ} (hH : H.IsHadamard)
    (hc : Fintype.card ι = m) : HasOrder m :=
  ⟨_, hH.reindex (Fintype.equivFinOfCardEq hc) (Fintype.equivFinOfCardEq hc)⟩

/-- Same for skew Hadamard matrices. -/
theorem hasSkewOrder_of_isHadamard {m : ℕ} {H : Matrix ι ι ℤ} (hH : H.IsHadamard)
    (hs : H + Hᵀ = (2 : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι = m) : HasSkewOrder m := by
  refine ⟨H.reindex (Fintype.equivFinOfCardEq hc) (Fintype.equivFinOfCardEq hc),
    hH.reindex _ _, ?_⟩
  ext i j
  have h := congrFun (congrFun hs ((Fintype.equivFinOfCardEq hc).symm i))
    ((Fintype.equivFinOfCardEq hc).symm j)
  -- both sides are entries of `H + Hᵀ` and of `2 • 1` at `(e.symm i, e.symm j)`;
  -- `Equiv.apply_eq_iff_eq` turns `e.symm i = e.symm j` into `i = j` inside the `if`.

  simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using h

end transfer

namespace GS

variable {n : ℕ} [NeZero n]

/-- A skew-type function: `a (z - x) + a (x - z) = 2` on the diagonal, `0` off it. -/
theorem skew_pair (a : ZMod n → ℤ) (h0 : a 0 = 1) (hs : ∀ x, x ≠ 0 → a (-x) = -a x)
    (x z : ZMod n) : a (z - x) + a (x - z) = if x = z then 2 else 0 := by
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, sub_self, h0]; norm_num
  · rw [if_neg hxz]
    have hne : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
    rw [← neg_sub z x, hs _ hne]; ring

/-- The GS matrix with a skew-type first block satisfies `G + Gᵀ = 2I`. -/
theorem gsMatrix_add_transpose (a b c d : ZMod n → ℤ) (h0 : a 0 = 1)
    (hs : ∀ x, x ≠ 0 → a (-x) = -a x) :
    gsMatrix a b c d + (gsMatrix a b c d)ᵀ = (2 : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext ⟨I, x⟩ ⟨J, z⟩
  -- the transposed entry is `entry J I z x`; its arguments are `-z - x`, `z + x` or `x - z`
  have e1 : -z - x = -x - z := by ring
  have e2 : z + x = x + z := add_comm z x
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, gsMatrix, smul_eq_mul]
  fin_cases I <;> fin_cases J <;>
    simp only [entry, e1, e2, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and,
      false_and, reduceCtorEq, ↓reduceIte, mul_zero, Fin.reduceEq, eq_self_iff_true] <;>
    first
    | (rw [skew_pair a h0 hs x z]; split_ifs <;> simp)
    | ring
    | simp

/-- The GS matrix itself is Hadamard (same steps as the end of `HC.goethalsSeidel`). -/
theorem gsMatrix_isHadamard (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    (gsMatrix a b c d).IsHadamard := by
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by simp [ZMod.card]
  refine isHadamard_of_pm _ (fun i j => ?_) ?_
  · obtain ⟨I, x⟩ := i; obtain ⟨J, z⟩ := j
    fin_cases I <;> fin_cases J <;> simp only [gsMatrix, entry] <;>
      first
      | exact ha _ | exact hb _ | exact hc _ | exact hd _
      | exact pm_neg (hb _) | exact pm_neg (hc _) | exact pm_neg (hd _)
  · rw [gsMatrix_mul_transpose a b c d ha hb hc hd h, hcard]

end GS

open GS in
/-- **Skew Goethals–Seidel.** -/
theorem skewGoethalsSeidel : SkewGoethalsSeidelStatement := by
  intro n _ a b c d ha hb hc hd h0 hs h
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by simp [ZMod.card]
  exact hasSkewOrder_of_isHadamard (gsMatrix_isHadamard a b c d ha hb hc hd h)
    (gsMatrix_add_transpose a b c d h0 hs) hcard

/-- Non-vacuity: n = 1, all sequences constant 1 (the skew condition at `x ≠ 0` is vacuous). -/
theorem hasSkewOrder_four_via_gs : HasSkewOrder 4 := by
  have := skewGoethalsSeidel 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    rfl (fun x hx => absurd (Subsingleton.elim x 0) hx)
    (fun s hs => absurd (Subsingleton.elim s 0) hs)
  simpa using this

end HC
