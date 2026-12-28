/-
A conference matrix of order `n + 1` and a Hadamard matrix of order `n - 1` give a Hadamard matrix of order `4 n`.
In particular order `4 q` for a prime power `q = 1 mod 4` when there is a Hadamard matrix of order `q - 1`.

Source. The theorem is due to M. Miyamoto, "A construction of Hadamard matrices", J. Combin. Theory Ser. A 57
(1991) 86-108. We did not read that paper. We read the statements in J. Seberry and M. Yamada, "Hadamard matrices,
sequences, and block designs", in Contemporary Design Theory (Wiley, 1992): Corollary 8.11, p. 506 (a symmetric
conference matrix of order `q + 1` and a Hadamard matrix of order `q - 1` give order `4 q`), and the appendix,
p. 540 (order `4 q` for a prime power `q = 1 mod 4` when a Hadamard matrix of order `q - 1` exists).
The proof here is not taken from these texts. It uses the construction already in `HC.Attack.Density.FourP`, which
follows C. Young, hexagonmath 2612.08633 v1, Lemma 3.3, p. 5, and the conference matrix of Paley in `HC.Paley`.

What is proved.
* `hasOrder_four_mul_of_conference`: the statement for any conference matrix of order `n + 1`.
* `exists_conference_primePow`: Paley's conference matrix of order `p ^ k + 1`, for `p ^ k` odd.
* `hasOrder_four_mul_primePow`: the statement for prime powers `p ^ k = 1 mod 4`.
* `hasOrder_four_mul_primePow_three`: the same for `p ^ k = 3 mod 4`, where only `p ^ k = 3` can occur.
* Three instances: orders 36, 100 and 196.

This is a port of a known result, nothing in it is new. The three orders are long known. We do not ask that the
conference matrix be symmetric, but this is not a real gain: a Hadamard matrix of order `n - 1 > 2` has
`n = 1 mod 4`, and it is known (not proved here) that a conference matrix of order `n + 1` can then be made
symmetric by sign changes.
The Hadamard matrix of order `n - 1` is a hypothesis; this file does not produce it.
-/
import HC.Attack.Density.FourP
import HC.T3.Table2

open Matrix

namespace HC.Density

/-- A conference matrix `C` of order `n + 1` (zero diagonal, `1` or `-1` elsewhere, `C Cᵀ = n I`) and a Hadamard
matrix of order `n - 1` give a Hadamard matrix of order `4 n`. No symmetry of `C` is asked. For `n = 0` the
subtraction gives `0 - 1 = 0` and the statement only speaks of the empty matrix. -/
theorem hasOrder_four_mul_of_conference (n : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hdiag : ∀ i, C i i = 0) (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hCC : C * Cᵀ = n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (h : HasOrder (n - 1)) :
    HasOrder (4 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h
  obtain ⟨J, hJ⟩ := h
  have hc : Fintype.card (Fin (n - 1)) + 1 = n := by
    rw [Fintype.card_fin]
    exact Nat.sub_add_cancel hn
  have hcard : Fintype.card (Fin (n - 1) ⊕ Bool) = Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    omega
  let e : Fin (n - 1) ⊕ Bool ≃ Fin (n + 1) := Fintype.equivOfCardEq hcard
  have hgram : C.submatrix e e * (C.submatrix e e)ᵀ
      = ((Fintype.card (Fin (n - 1)) + 1 : ℕ) : ℤ) •
        (1 : Matrix (Fin (n - 1) ⊕ Bool) (Fin (n - 1) ⊕ Bool) ℤ) := by
    rw [hc, transpose_submatrix, submatrix_mul_equiv, hCC, ← natCast_zsmul, smul_one_submatrix]
  have hR := FourP.hasR_of_conf (fun z => hdiag (e z))
    (fun z z' hz => hoff _ _ (e.injective.ne hz)) hgram hJ
  rw [hc] at hR
  have h4 : 4 * n = 2 * n * 2 := by ring
  rw [h4]
  exact hR.fill hasOrder_two

/-- Paley's conference matrix of order `q + 1` for an odd prime power `q = p ^ k`: zero diagonal, `1` or `-1`
elsewhere, `C Cᵀ = q I`. It is built from the quadratic character of the field with `q` elements. -/
theorem exists_conference_primePow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0)
    (hq : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3) :
    ∃ C : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = (p ^ k) • (1 : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℤ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk
  have h2 : ringChar (GaloisField p k) ≠ 2 := Paley.ringChar_ne_two (by rw [hc]; exact hq)
  have hcard : Fintype.card (Fin (p ^ k + 1)) = Fintype.card (Option (GaloisField p k)) := by
    rw [Fintype.card_fin, Fintype.card_option, hc]
  let e : Fin (p ^ k + 1) ≃ Option (GaloisField p k) := Fintype.equivOfCardEq hcard
  refine ⟨(Paley.conf (F := GaloisField p k)).submatrix e e, fun i => Paley.conf_diag _,
    fun i j hij => Paley.conf_pm (e.injective.ne hij), ?_⟩
  rw [transpose_submatrix, submatrix_mul_equiv, Paley.conf_mul_transpose h2, hc,
    smul_one_submatrix, natCast_zsmul]

/-- Miyamoto's theorem for prime powers: if `q = p ^ k` is a prime power with `q = 1 mod 4` and there is a Hadamard
matrix of order `q - 1`, then there is one of order `4 q`. -/
theorem hasOrder_four_mul_primePow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hq : p ^ k % 4 = 1)
    (h : HasOrder (p ^ k - 1)) : HasOrder (4 * p ^ k) := by
  obtain ⟨C, h0, h1, hCC⟩ := exists_conference_primePow p k hp hk (Or.inl hq)
  exact hasOrder_four_mul_of_conference _ C h0 h1 hCC h

/-- The same for `q = p ^ k = 3 mod 4`. This says very little: then `q - 1 = 2 mod 4`, and a Hadamard matrix of
order larger than 2 has order divisible by 4, so the hypothesis can hold only for `q = 3` (order 12). -/
theorem hasOrder_four_mul_primePow_three (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hq : p ^ k % 4 = 3)
    (h : HasOrder (p ^ k - 1)) : HasOrder (4 * p ^ k) := by
  obtain ⟨C, h0, h1, hCC⟩ := exists_conference_primePow p k hp hk (Or.inr hq)
  exact hasOrder_four_mul_of_conference _ C h0 h1 hCC h

/-! ### Instances

The Hadamard matrix of order `q - 1` comes from the table of the library. The orders 36, 100 and 196 are long
known (the table has them too). They only show that the theorem is not empty for proper prime powers. -/

/-- `q = 9`: order 8 gives order 36. -/
theorem hasOrder_36_of_nine : HasOrder 36 :=
  hasOrder_four_mul_primePow 3 2 (by norm_num) (by norm_num) (by norm_num)
    (T3.table_1000 2 (by norm_num) (by norm_num))

/-- `q = 25`: order 24 gives order 100. -/
theorem hasOrder_100_of_twentyfive : HasOrder 100 :=
  hasOrder_four_mul_primePow 5 2 (by norm_num) (by norm_num) (by norm_num)
    (T3.table_1000 6 (by norm_num) (by norm_num))

/-- `q = 49`: order 48 gives order 196. -/
theorem hasOrder_196_of_fortynine : HasOrder 196 :=
  hasOrder_four_mul_primePow 7 2 (by norm_num) (by norm_num) (by norm_num)
    (T3.table_1000 12 (by norm_num) (by norm_num))

end HC.Density
