/-
The delayed product `σ(U) · Δ · V`.



The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Double.
-/
import HC.Sub.Double

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section




/-- The ring map `T^g ↦ T^(c g)` of `ℤ[ZMod N]` (dilation by `c`). -/
def dil (N c : ℕ) : A N →+* A N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := ZMod N) c)



/-- The dilation on a monomial.


-/
theorem dil_mono (N c : ℕ) (g : ZMod N) : dil N c (mono g) = mono (c • g) := by
  simp [dil, mono]

/-- (2.4 i) The dilation commutes with the involution.



-/
theorem dil_inv (N c : ℕ) (x : A N) : dil N c (inv x) = inv (dil N c x) := by
  have h : (dil N c).comp inv = inv.comp (dil N c) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_)
    · have hr : (AddMonoidAlgebra.single 0 r : A N) = ((r : ℤ) : A N) :=
        (AddMonoidAlgebra.intCast_def r).symm
      rw [hr, map_intCast, map_intCast]
    · change dil N c (inv (mono g)) = inv (dil N c (mono g))
      rw [inv_mono, dil_mono, dil_mono, inv_mono, smul_neg]
  exact RingHom.congr_fun h x

/-- (2.4 ii) Applying the dilation entrywise keeps a Gram identity with a natural scalar.


-/
theorem gram_map_dil {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι (A N)} {k : ℕ}
    (c : ℕ) (hU : U * dag U = ((k : ℕ) : A N) • (1 : Matrix ι ι (A N))) :
    U.map (dil N c) * dag (U.map (dil N c)) = ((k : ℕ) : A N) • (1 : Matrix ι ι (A N)) := by
  have h1 : dag (U.map (dil N c)) = (dag U).map (dil N c) := by
    ext p q : 2
    rw [dag_apply, Matrix.map_apply, Matrix.map_apply, dag_apply, dil_inv]
  rw [h1, ← Matrix.map_mul, hU]
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
    Matrix.one_apply, apply_ite (dil N c), map_one, map_zero]

/-- The diagonal delay matrix `diag(T^(j n))`, `j < D`. -/
def delay (N D n : ℕ) : Matrix (Fin D) (Fin D) (A N) :=
  Matrix.diagonal fun j : Fin D => mono (((j : ℕ) * n : ℕ) : ZMod N)

/-- (2.4 iii) `Δ Δ† = 1`.

-/
theorem delay_gram (N D n : ℕ) :
    delay N D n * dag (delay N D n) = (1 : A N) • (1 : Matrix (Fin D) (Fin D) (A N)) := by
  rw [delay, dag_diagonal, Matrix.diagonal_mul_diagonal, one_smul, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun j => mono_mul_inv_mono _)

/-- The delayed product of two `D × D` matrices; `n` is the length of `V`. -/
def prodMat {N D : ℕ} (U V : Matrix (Fin D) (Fin D) (A N)) (n : ℕ) : Matrix (Fin D) (Fin D) (A N) :=
  U.map (dil N (D * n)) * delay N D n * V

/-- (2.4 iv) Gram identity of the delayed product.

-/
theorem prodMat_gram {N D : ℕ} {U V : Matrix (Fin D) (Fin D) (A N)} {cu cv : ℕ} (n : ℕ)
    (hU : U * dag U = ((cu : ℕ) : A N) • (1 : Matrix (Fin D) (Fin D) (A N)))
    (hV : V * dag V = ((cv : ℕ) : A N) • (1 : Matrix (Fin D) (Fin D) (A N))) :
    prodMat U V n * dag (prodMat U V n)
      = ((cu * cv : ℕ) : A N) • (1 : Matrix (Fin D) (Fin D) (A N)) := by
  have h := gram_mul (gram_mul (gram_map_dil (D * n) hU) (delay_gram N D n)) hV
  rw [mul_one, ← Nat.cast_mul] at h
  exact h

/-- Entry of the delayed product.
 -/
theorem prodMat_apply {N D : ℕ} (U V : Matrix (Fin D) (Fin D) (A N)) (n : ℕ) (i k : Fin D) :
    prodMat U V n i k
      = ∑ p : Fin D, dil N (D * n) (U i p) * mono (((p : ℕ) * n : ℕ) : ZMod N) * V p k := by
  rw [prodMat, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [delay, Matrix.mul_diagonal, Matrix.map_apply]

/-- The dilation of an element signed on `[0, l)`: its `s`-th monomial moves to `s * c`.

-/
theorem dil_expand {N l : ℕ} {x : A N} (c : ℕ) (hx : Sig (arc l) x) (hl : l ≤ N) :
    dil N c x
      = ∑ s : Fin l, mono (((s : ℕ) * c : ℕ) : ZMod N) * ((x.coeff ((s : ℕ) : ZMod N) : ℤ) : A N) := by
  conv_lhs => rw [sig_expand hx hl]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, dil_mono, map_intCast, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm c]

/-- (2.4 v) Entry of the delayed product as `l` blocks of length `D * n`, each made of `D` blocks of
length `n`.


-/
theorem prodMat_entry {N D l : ℕ} {U : Matrix (Fin D) (Fin D) (A N)} (V : Matrix (Fin D) (Fin D) (A N))
    (n : ℕ) (i k : Fin D) (hU : ∀ p : Fin D, Sig (arc l) (U i p)) (hl : l ≤ N) :
    prodMat U V n i k
      = ∑ s : Fin l, mono (((s : ℕ) * (D * n) : ℕ) : ZMod N)
          * (∑ p : Fin D, mono (((p : ℕ) * n : ℕ) : ZMod N)
              * ((((U i p).coeff ((s : ℕ) : ZMod N) : ℤ) : A N) * V p k)) := by
  rw [prodMat_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dil_expand (D * n) (hU p) hl, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- (2.4 v) Every entry of the delayed product is signed on `[0, l * (D * n))`.


-/
theorem prodMat_sig {N D l n : ℕ} {U V : Matrix (Fin D) (Fin D) (A N)}
    (hU : ∀ p q : Fin D, Sig (arc l) (U p q)) (hV : ∀ p q : Fin D, Sig (arc n) (V p q))
    (hl : l ≤ N) (hDn : D * n ≤ N) (hN : l * (D * n) ≤ N) (i k : Fin D) :
    Sig (arc (l * (D * n))) (prodMat U V n i k) := by
  rw [prodMat_entry V n i k (hU i) hl]
  exact sig_cat (D * n) l _ (fun s => sig_cat n D _
    (fun p => sig_pm_mul (sig_coeff_pm (hU i p) s.isLt) (hV p k)) hDn) hN

/-- The three size conditions of the product follow from `D * l * n ≤ M` when all are positive.

-/
theorem prod_bounds {D l n M : ℕ} (hD : 0 < D) (hl : 0 < l) (hn : 0 < n) (h : D * l * n ≤ M) :
    l ≤ M ∧ D * n ≤ M ∧ l * (D * n) ≤ M := by
  have e : l * (D * n) = D * l * n := by ring
  refine ⟨le_trans ?_ h, le_trans ?_ h, e ▸ h⟩
  · exact Nat.le_of_dvd (by positivity) ⟨D * n, by ring⟩
  · exact Nat.le_of_dvd (by positivity) ⟨l, by ring⟩

/-- The delayed product of two witnesses of width `D` is a witness of length `D * l * n`.


-/
theorem Wit.prod {N D l n : ℕ} {U V : Matrix (Fin D) (Fin D) (A N)} (hU : Wit l U) (hV : Wit n V)
    (hl : l ≤ N) (hDn : D * n ≤ N) (hN : l * (D * n) ≤ N) : Wit (D * l * n) (prodMat U V n) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [show D * l * n = l * (D * n) by ring]
    exact prodMat_sig hU.1 hV.1 hl hDn hN i k
  · rw [prodMat_gram n hU.2 hV.2]
    congr 2
    rw [Fintype.card_fin]
    ring

/-- (C5) Product rule of the family, at fixed width.


-/
theorem KLen.mul {e l n : ℕ} (hl : KLen e l) (hn : KLen e n) : KLen e (2 ^ e * l * n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simpa using klen_zero e
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa using klen_zero e
  intro N _ hN
  have hD : 0 < 2 ^ e := Nat.two_pow_pos e
  obtain ⟨h1, h2, h3⟩ := prod_bounds hD hl0 hn0 hN
  obtain ⟨U, hU⟩ := hl.exists_on (Fin (2 ^ e)) (Fintype.card_fin _) N h1
  obtain ⟨V, hV⟩ := hn.exists_on (Fin (2 ^ e)) (Fintype.card_fin _) N
    (le_trans (Nat.le_mul_of_pos_left n hD) h2)
  exact ⟨Fin (2 ^ e), inferInstance, inferInstance, prodMat U V n, Fintype.card_fin _,
    Wit.prod hU hV h1 h2 h3⟩

/-- Non-vacuity: `4 = 2 * 1 * 2` at width `2`.
 -/
example : KLen 1 4 := by
  simpa using KLen.mul (klen_one 1) (klen_two_pow 0 1)

end

end Sub
end HC
