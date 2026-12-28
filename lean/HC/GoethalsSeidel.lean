/-
The Goethals–Seidel theorem: four ±1 sequences on `ZMod n` whose periodic
autocorrelations sum to zero at every non-zero shift give a Hadamard matrix of order `4n`.

Array (rows/columns indexed by `Fin 4 × ZMod n`; X is the circulant x ↦ f(y - x), R the back-diagonal x + y = 0):
    [  A    BR    CR    DR  ]
    [ -BR   A    DᵀR  -CᵀR  ]
    [ -CR  -DᵀR   A    BᵀR  ]
    [ -DR   CᵀR  -BᵀR   A   ]
Entrywise: A ↦ a(z - x), XR ↦ f(-x - z), XᵀR ↦ f(x + z).
Note: other texts use the back-diagonal x + y = -1 instead of x + y = 0. Both give Hadamard matrices; only the
statement `HasOrder (4 * n)` is claimed here.
-/
import HC.Statements

open Matrix

namespace HC
namespace GS

variable {n : ℕ} [NeZero n]

/-- `S f g e = ∑ w, f w * g (w + e)`; `S f f = paf f`. -/
def S (f g : ZMod n → ℤ) (e : ZMod n) : ℤ := ∑ w, f w * g (w + e)
/-- `T f g e = ∑ w, f w * g (e - w)`. -/
def T (f g : ZMod n → ℤ) (e : ZMod n) : ℤ := ∑ w, f w * g (e - w)

section forms
variable (f g : ZMod n → ℤ) (x y : ZMod n)

theorem f1 : ∑ z, f (z - x) * g (z - y) = S f g (x - y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> ring).symm
theorem f2 : ∑ z, f (z - x) * g (-y - z) = T f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> ring).symm
theorem f3 : ∑ z, f (z - x) * g (y + z) = S f g (x + y) :=
  (Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => by
    simp only [Equiv.coe_addRight]; congr 1 <;> congr 1 <;> ring).symm
theorem f4 : ∑ z, f (-x - z) * g (z - y) = T f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> ring).symm
theorem f5 : ∑ z, f (-x - z) * g (-y - z) = S f g (x - y) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> ring).symm
theorem f6 : ∑ z, f (-x - z) * g (y + z) = T f g (y - x) :=
  (Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun w => by
    simp only [Equiv.subLeft_apply]; congr 1 <;> congr 1 <;> ring).symm
theorem f7 : ∑ z, f (x + z) * g (z - y) = S f g (-x - y) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> ring).symm
theorem f8 : ∑ z, f (x + z) * g (-y - z) = T f g (x - y) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> ring).symm
theorem f9 : ∑ z, f (x + z) * g (y + z) = S f g (y - x) :=
  (Fintype.sum_equiv (Equiv.subRight x) _ _ fun w => by
    simp only [Equiv.subRight_apply]; congr 1 <;> congr 1 <;> ring).symm

theorem T_swap (e : ZMod n) : T f g e = T g f e :=
  Fintype.sum_equiv (Equiv.subLeft e) _ _ fun w => by
    simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring

theorem S_swap (e : ZMod n) : S f g e = S g f (-e) :=
  Fintype.sum_equiv (Equiv.addRight e) _ _ fun w => by
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

theorem S_self (e : ZMod n) : S f f e = paf f e := rfl

theorem paf_neg (e : ZMod n) : paf f (-e) = paf f e := by
  rw [← S_self, S_swap, S_self, neg_neg]

theorem paf_zero (hf : ∀ x, f x = 1 ∨ f x = -1) : paf f 0 = n := by
  unfold paf
  have : ∀ x, f x * f x = 1 := fun x => by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  simp only [add_zero, this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

theorem paf_yx (x y : ZMod n) : paf f (y - x) = paf f (x - y) := by
  rw [← paf_neg, neg_sub]

end forms

theorem pm_neg {v : ℤ} (h : v = 1 ∨ v = -1) : -v = 1 ∨ -v = -1 := by
  rcases h with h | h <;> simp [h]

/-- The Goethals–Seidel array as a function of block indices and group elements. -/
def entry (a b c d : ZMod n → ℤ) : Fin 4 → Fin 4 → ZMod n → ZMod n → ℤ
  | 0, 0, x, z => a (z - x)
  | 0, 1, x, z => b (-x - z)
  | 0, 2, x, z => c (-x - z)
  | 0, 3, x, z => d (-x - z)
  | 1, 0, x, z => -b (-x - z)
  | 1, 1, x, z => a (z - x)
  | 1, 2, x, z => d (x + z)
  | 1, 3, x, z => -c (x + z)
  | 2, 0, x, z => -c (-x - z)
  | 2, 1, x, z => -d (x + z)
  | 2, 2, x, z => a (z - x)
  | 2, 3, x, z => b (x + z)
  | 3, 0, x, z => -d (-x - z)
  | 3, 1, x, z => c (x + z)
  | 3, 2, x, z => -b (x + z)
  | 3, 3, x, z => a (z - x)

/-- The Goethals–Seidel matrix, indexed by `Fin 4 × ZMod n`. -/
def gsMatrix (a b c d : ZMod n → ℤ) : Matrix (Fin 4 × ZMod n) (Fin 4 × ZMod n) ℤ :=
  fun p q => entry a b c d p.1 q.1 p.2 q.2

theorem gsMatrix_mul_transpose (a b c d : ZMod n → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (h : ∀ s : ZMod n, s ≠ 0 → paf a s + paf b s + paf c s + paf d s = 0) :
    gsMatrix a b c d * (gsMatrix a b c d)ᵀ = ((4 * n : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  -- value of the four autocorrelations at x - y
  have key : ∀ x y : ZMod n, paf a (x - y) + paf b (x - y) + paf c (x - y) + paf d (x - y) =
      if x = y then ((4 * n : ℕ) : ℤ) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, paf_zero a ha, paf_zero b hb, paf_zero c hc, paf_zero d hd, ↓reduceIte]
      push_cast; ring
    · simp only [hxy, ↓reduceIte]; exact h _ (sub_ne_zero.mpr hxy)
  ext ⟨I, x⟩ ⟨J, y⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, gsMatrix, smul_eq_mul]
  fin_cases I <;> fin_cases J <;>
    simp only [entry, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, Fin.reduceFinMk, Fin.isValue, true_and, mul_ite, mul_one,
      mul_zero, reduceCtorEq, false_and, ↓reduceIte, Fin.zero_eta, Fin.mk_one] <;>
    (try simp only [S_self, paf_yx _ x y]) <;>
    (try simp only [T_swap b a, T_swap c a, T_swap d a, T_swap c b, T_swap d b, T_swap d c,
        S_swap b a, S_swap c a, S_swap d a, S_swap c b, S_swap d b, S_swap d c]) <;>
    (try simp only [Fin.isValue, Fin.reduceEq, eq_self_iff_true, false_and, true_and, ↓reduceIte]) <;>
    first
    | exact key x y
    | (rw [← key x y]; ring)
    | ring_nf

end GS

open GS in
/-- **Goethals–Seidel.** -/
theorem goethalsSeidel : GoethalsSeidelStatement := by
  intro n _ a b c d ha hb hc hd h
  have hmul := gsMatrix_mul_transpose a b c d ha hb hc hd h
  have hcard : Fintype.card (Fin 4 × ZMod n) = 4 * n := by simp [ZMod.card]
  have hH : (gsMatrix a b c d).IsHadamard := by
    refine IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
    · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
      obtain ⟨I, x⟩ := i; obtain ⟨J, z⟩ := j
      fin_cases I <;> fin_cases J <;> simp only [gsMatrix, entry] <;>
        first
        | exact ha _ | exact hb _ | exact hc _ | exact hd _
        | exact pm_neg (hb _) | exact pm_neg (hc _) | exact pm_neg (hd _)
    · rw [conjTranspose_eq_transpose_of_trivial, hmul, hcard]
    · rw [hcard]; exact IsRegular.of_ne_zero (by have := NeZero.ne n; positivity)
  let e : Fin 4 × ZMod n ≃ Fin (4 * n) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (ZMod.finEquiv n).toEquiv.symm).trans finProdFinEquiv
  exact ⟨_, hH.reindex e e⟩

end HC

namespace HC

/-- Non-vacuity check: the theorem produces an actual matrix (n = 1, all sequences constant 1). -/
theorem hasOrder_four_via_gs : HasOrder 4 := by
  have := goethalsSeidel 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    (fun s hs => absurd (Subsingleton.elim s 0) hs)
  simpa using this

end HC
