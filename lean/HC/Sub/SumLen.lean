/-
The sum construction `X = diag(F, F) · M · H₂` and the rule `KLen e a → KLen e b → KLen (2e+1) (a+b)`.





The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Double, HC.Sub.SumBlock, HC.Sub.Mix.
-/
import HC.Sub.Double
import HC.Sub.SumBlock
import HC.Sub.Mix

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

open scoped Matrix

namespace HC
namespace Sub

open Asym

noncomputable
section



/-- The matrix of the sum lemma. -/
def sumX {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ] (W : Matrix κ κ ℤ)
    (u v w : A N) (U V : Matrix κ κ (A N)) :
    Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N) :=
  diagF N W * sumM u v w U V * dblH (κ × κ) (1 : A N)

/-- Gram identity of the sum matrix: `|κ| · (ca + cb) · 2`.


-/
theorem sumX_gram {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    {W : Matrix κ κ ℤ} {u v w ca cb : A N} {U V : Matrix κ κ (A N)}
    (hW : W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
    (hu : u * inv u = 1) (hv : v * inv v = 1) (hw : w * inv w = 1)
    (huw : u * inv w = inv v) (hwu : w * inv u = v)
    (hU : U * dag U = ca • (1 : Matrix κ κ (A N))) (hU' : dag U * U = ca • (1 : Matrix κ κ (A N)))
    (hV : V * dag V = cb • (1 : Matrix κ κ (A N))) (hV' : dag V * V = cb • (1 : Matrix κ κ (A N))) :
    sumX W u v w U V * dag (sumX W u v w U V)
      = (((Fintype.card κ : ℕ) : A N) * (ca + cb) * 2)
          • (1 : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) (A N)) := by
  have h1 : (1 : A N) * inv 1 = 1 := by rw [map_one, mul_one]
  exact gram_mul (gram_mul (diagF_gram hW) (sumM_gram hu hv hw huw hwu hU hU' hV hV'))
    (dblH_gram (κ × κ) h1)

/-- The first two factors multiplied out.

-/
theorem sumX_eq {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ] (W : Matrix κ κ ℤ)
    (u v w : A N) (U V : Matrix κ κ (A N)) :
    sumX W u v w U V
      = Matrix.fromBlocks (mixF N W * tA U) (u • (mixF N W * tB V))
          (-(v • (mixF N W * tB (dag V)))) (w • (mixF N W * tA (dag U)))
        * dblH (κ × κ) (1 : A N) := by
  rw [sumX, diagF, sumM, Matrix.fromBlocks_multiply, dag_tA, dag_tB]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_neg, smul_zero, neg_zero]

/-- Upper left entries.

-/
theorem sumX_inl_inl {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (u v w : A N) (U V : Matrix κ κ (A N)) (c x p q : κ) :
    sumX W u v w U V (Sum.inl (c, x)) (Sum.inl (p, q))
      = ((W x (c - q) : ℤ) : A N) * U (c - q) p + u * (((W x p : ℤ) : A N) * V (c - p) q) := by
  rw [sumX_eq, mul_dblH_inl, one_mul, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.smul_apply, smul_eq_mul, mixF_mul_tA, mixF_mul_tB]

/-- Upper right entries.
 -/
theorem sumX_inl_inr {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (u v w : A N) (U V : Matrix κ κ (A N)) (c x p q : κ) :
    sumX W u v w U V (Sum.inl (c, x)) (Sum.inr (p, q))
      = ((W x (c - q) : ℤ) : A N) * U (c - q) p - u * (((W x p : ℤ) : A N) * V (c - p) q) := by
  rw [sumX_eq, mul_dblH_inr, one_mul, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.smul_apply, smul_eq_mul, mixF_mul_tA, mixF_mul_tB]

/-- Lower left entries.

-/
theorem sumX_inr_inl {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (u v w : A N) (U V : Matrix κ κ (A N)) (c x p q : κ) :
    sumX W u v w U V (Sum.inr (c, x)) (Sum.inl (p, q))
      = -(v * (((W x p : ℤ) : A N) * inv (V q (c - p))))
        + w * (((W x (c - q) : ℤ) : A N) * inv (U p (c - q))) := by
  rw [sumX_eq, mul_dblH_inl, one_mul, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mixF_mul_tA,
    mixF_mul_tB, dag_apply, dag_apply]

/-- Lower right entries.
 -/
theorem sumX_inr_inr {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    (W : Matrix κ κ ℤ) (u v w : A N) (U V : Matrix κ κ (A N)) (c x p q : κ) :
    sumX W u v w U V (Sum.inr (c, x)) (Sum.inr (p, q))
      = -(v * (((W x p : ℤ) : A N) * inv (V q (c - p))))
        - w * (((W x (c - q) : ℤ) : A N) * inv (U p (c - q))) := by
  rw [sumX_eq, mul_dblH_inr, one_mul, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mixF_mul_tA,
    mixF_mul_tB, dag_apply, dag_apply]

/-- With `u = T^a`, every entry of an upper row is signed on `[0, a + b)`.

-/
theorem sumX_sig_top {N a b : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    {W : Matrix κ κ ℤ} {U V : Matrix κ κ (A N)} (v w : A N)
    (hW : ∀ x i : κ, W x i = 1 ∨ W x i = -1)
    (hU : ∀ p q : κ, Sig (arc a) (U p q)) (hV : ∀ p q : κ, Sig (arc b) (V p q))
    (hab : a + b ≤ N) (r : κ × κ) (t : (κ × κ) ⊕ (κ × κ)) :
    Sig (arc (a + b)) (sumX W (mono ((a : ℕ) : ZMod N)) v w U V (Sum.inl r) t) := by
  obtain ⟨c, x⟩ := r
  rcases t with ⟨p, q⟩ | ⟨p, q⟩
  · rw [sumX_inl_inl]
    exact sig_join_add (sig_pm_mul (hW _ _) (hU _ _)) (sig_pm_mul (hW _ _) (hV _ _)) hab
  · rw [sumX_inl_inr]
    exact sig_join_sub (sig_pm_mul (hW _ _) (hU _ _)) (sig_pm_mul (hW _ _) (hV _ _)) hab

/-- With `v = T^(b-1)` and `w = T^(a+b-1)`, every entry of a lower row is signed on
`[0, a + b)`.



-/
theorem sumX_sig_bot {N a b : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    {W : Matrix κ κ ℤ} {U V : Matrix κ κ (A N)} (u : A N)
    (hW : ∀ x i : κ, W x i = 1 ∨ W x i = -1)
    (hU : ∀ p q : κ, Sig (arc a) (U p q)) (hV : ∀ p q : κ, Sig (arc b) (V p q))
    (hab : a + b ≤ N) (r : κ × κ) (t : (κ × κ) ⊕ (κ × κ)) :
    Sig (arc (a + b))
      (sumX W u (mono (((b : ℕ) : ZMod N) - 1)) (mono (((a : ℕ) : ZMod N) + ((b : ℕ) : ZMod N) - 1)) U V
        (Sum.inr r) t) := by
  obtain ⟨c, x⟩ := r
  have hba : b + a ≤ N := by omega
  rw [Nat.add_comm a b, phase_w_split]
  rcases t with ⟨p, q⟩ | ⟨p, q⟩
  · rw [sumX_inr_inl]
    have h := sig_join_add (sig_neg (sig_pm_mul (hW x p) (sig_reflect (hV q (c - p)))))
      (sig_pm_mul (hW x (c - q)) (sig_reflect (hU p (c - q)))) hba
    convert h using 1
    ring
  · rw [sumX_inr_inr]
    have h := sig_join_sub (sig_neg (sig_pm_mul (hW x p) (sig_reflect (hV q (c - p)))))
      (sig_pm_mul (hW x (c - q)) (sig_reflect (hU p (c - q)))) hba
    convert h using 1
    ring

/-- The sum matrix of two witnesses of lengths `a, b ≥ 1` on `κ` is a witness of length `a + b`
on `(κ × κ) ⊕ (κ × κ)`.





-/
theorem Wit.sum {N a b : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup κ]
    {W : Matrix κ κ ℤ} {U V : Matrix κ κ (A N)} (hU : Wit a U) (hV : Wit b V)
    (hW : ∀ x i : κ, W x i = 1 ∨ W x i = -1)
    (hWW : W * Wᵀ = ((Fintype.card κ : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≤ N) :
    Wit (a + b)
      (sumX W (mono ((a : ℕ) : ZMod N)) (mono (((b : ℕ) : ZMod N) - 1))
        (mono (((a : ℕ) : ZMod N) + ((b : ℕ) : ZMod N) - 1)) U V) := by
  have : Nonempty κ := ⟨0⟩
  have hc : Fintype.card κ ≠ 0 := Fintype.card_ne_zero
  have hU' := gram_comm (isRegular_natCast (Nat.mul_ne_zero hc ha)) hU.2
  have hV' := gram_comm (isRegular_natCast (Nat.mul_ne_zero hc hb)) hV.2
  refine ⟨?_, ?_⟩
  · rintro (r | r) t
    · exact sumX_sig_top _ _ hW hU.1 hV.1 hab r t
    · exact sumX_sig_bot _ hW hU.1 hV.1 hab r t
  · rw [sumX_gram hWW (mono_mul_inv_mono _) (mono_mul_inv_mono _) (mono_mul_inv_mono _)
      (phase_u_w _ _) (phase_w_u _ _) hU.2 hU' hV.2 hV']
    congr 1
    rw [Fintype.card_sum, Fintype.card_prod]
    push_cast
    ring

/-- (C4) Sum rule of the family: the width exponent goes from `e` to `2 * e + 1`.




-/
theorem KLen.add {e a b : ℕ} (ha : KLen e a) (hb : KLen e b) : KLen (2 * e + 1) (a + b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simpa using hb.of_le (by omega : e ≤ 2 * e + 1)
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simpa using ha.of_le (by omega : e ≤ 2 * e + 1)
  intro N _ hN
  have : NeZero (2 ^ e) := ⟨(Nat.two_pow_pos e).ne'⟩
  have hκ : Fintype.card (ZMod (2 ^ e)) = 2 ^ e := ZMod.card _
  obtain ⟨U, hU⟩ := ha.exists_on (ZMod (2 ^ e)) hκ N (by omega)
  obtain ⟨V, hV⟩ := hb.exists_on (ZMod (2 ^ e)) hκ N (by omega)
  obtain ⟨W, hW, hWW⟩ := exists_pm_orth (ZMod (2 ^ e)) hκ
  refine ⟨_, inferInstance, inferInstance, _, ?_, hU.sum hV hW hWW ha0.ne' hb0.ne' hN⟩
  rw [Fintype.card_sum, Fintype.card_prod, hκ]
  ring

/-- Non-vacuity: `3 = 1 + 2` at width `8`.
 -/
example : KLen 3 3 := by
  simpa using KLen.add (klen_one 1) (klen_two_pow 0 1)

/-- Non-vacuity: `2 = 1 + 1` at width `2`, from width `1`.
 -/
example : KLen 1 2 := by
  simpa using KLen.add klen_zero_one klen_zero_one

end

end Sub
end HC
