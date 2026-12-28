/-
Lattice algebra II: the descent. Every form with `PD` takes only values that are sums of three squares.





In the comments a, u, v, w stand for `a11`, `m22`, `m23`, `m33`. No absolute value: `u < 2|v|` is written
`u < 2 * v ∨ u < -(2 * v)`.

Depends on: HC.ThreeSq.Form.
-/
import Mathlib
import HC.ThreeSq.Form

namespace HC.ThreeSq

namespace Tern

/-! ### A reduced form is the identity (Lemma A3) -/

/-- The six hypotheses (i) to (vi) of Lemma A3: `|2 m23| ≤ m22`, `|2 m23| ≤ m33`, `|2 a12| ≤ a11`,
`|2 a13| ≤ a11`, `a11 ≤ a22`, `a11 ≤ a33`, as ten inequalities. -/
def Reduced (B : Tern) : Prop :=
  -B.m22 ≤ 2 * B.m23 ∧ 2 * B.m23 ≤ B.m22 ∧ -B.m33 ≤ 2 * B.m23 ∧ 2 * B.m23 ≤ B.m33 ∧
  -B.a11 ≤ 2 * B.a12 ∧ 2 * B.a12 ≤ B.a11 ∧ -B.a11 ≤ 2 * B.a13 ∧ 2 * B.a13 ≤ B.a11 ∧
  B.a11 ≤ B.a22 ∧ B.a11 ≤ B.a33

/-- Lemma A3, Step 1: `PD`, (i) and (ii) give `3 m22 m33 ≤ 4 a11`.


-/
theorem three_mul_minors_le {B : Tern} (h : B.PD) (h1 : -B.m22 ≤ 2 * B.m23) (h2 : 2 * B.m23 ≤ B.m22)
    (h3 : -B.m33 ≤ 2 * B.m23) (h4 : 2 * B.m23 ≤ B.m33) : 3 * (B.m22 * B.m33) ≤ 4 * B.a11 := by
  have P₁ : 0 ≤ (B.m22 - 2 * B.m23) * (B.m33 + 2 * B.m23) :=
    mul_nonneg (by linarith) (by linarith)
  have P₂ : 0 ≤ (B.m22 + 2 * B.m23) * (B.m33 - 2 * B.m23) :=
    mul_nonneg (by linarith) (by linarith)
  have E := m22_mul_m33 B
  rw [h.det_eq] at E
  linarith [P₁, P₂, E]

/-- Lemma A3, Step 2, for plain integers: `0 < a`, `|2b| ≤ a`, `a ≤ c` give `3a² ≤ 4(ac - b²)`.
Used for `(a12, a22)` and for `(a13, a33)`.

-/
theorem three_mul_sq_le {a b c : ℤ} (ha : 0 < a) (h1 : -a ≤ 2 * b) (h2 : 2 * b ≤ a) (h3 : a ≤ c) :
    3 * a ^ 2 ≤ 4 * (a * c - b ^ 2) := by
  have P₁ : 0 ≤ (a - 2 * b) * (a + 2 * b) := mul_nonneg (by linarith) (by linarith)
  have P₂ : 0 ≤ a * (c - a) := mul_nonneg ha.le (by linarith)
  linarith [P₁, P₂]

/-- Lemma A3, Step 3: a reduced form with `PD` has `a11 = 1`.



-/
theorem a11_eq_one_of_reduced {B : Tern} (h : B.PD) (hr : B.Reduced) : B.a11 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have S₁ := three_mul_minors_le h h1 h2 h3 h4
  have S₂ : 3 * B.a11 ^ 2 ≤ 4 * B.m22 := three_mul_sq_le h.a11_pos h5 h6 h9
  have S₃ : 3 * B.a11 ^ 2 ≤ 4 * B.m33 := three_mul_sq_le h.a11_pos h7 h8 h10
  have ha := h.a11_pos
  have hu := h.m22_pos
  by_contra hne
  have h2a : 2 ≤ B.a11 := by omega
  have P₁ : 0 ≤ (B.a11 - 2) * B.a11 := mul_nonneg (by linarith) ha.le
  have hw : 3 ≤ B.m33 := by linarith
  have P₂ : 0 ≤ (B.m33 - 3) * B.m22 := mul_nonneg (by linarith) hu.le
  linarith [S₁, S₂, P₁, P₂, ha]

/-- Lemma A3, Step 4: a reduced form with `PD` is `x² + y² + z²`, so it has `Rep`.



-/
theorem rep_of_reduced {B : Tern} (h : B.PD) (hr : B.Reduced) : B.Rep := by
  have ha := a11_eq_one_of_reduced h hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have S₁ := three_mul_minors_le h h1 h2 h3 h4
  have E := m22_mul_m33 B
  rw [h.det_eq] at E
  have h12 : B.a12 = 0 := by omega
  have h13 : B.a13 = 0 := by omega
  have e22 : B.m22 = B.a22 := by simp only [m22, ha, h12]; ring
  have e23 : B.m23 = B.a23 := by simp only [m23, ha, h12]; ring
  have e33 : B.m33 = B.a33 := by simp only [m33, ha, h13]; ring
  rw [e22, e33, ha] at S₁
  rw [e22, e23, e33, ha] at E
  rw [ha] at h9 h10
  have P : 0 ≤ (B.a22 - 1) * (B.a33 - 1) := mul_nonneg (by linarith) (by linarith)
  have P' : B.a22 + B.a33 - 1 ≤ B.a22 * B.a33 := by linarith
  have h22 : B.a22 = 1 := by omega
  have h33 : B.a33 = 1 := by omega
  have h23 : B.a23 = 0 := by
    rw [h22, h33] at E
    exact sq_eq_zero_iff.mp (by linarith)
  intro x y z
  exact ⟨x, y, z, by simp only [eval, ha, h12, h13, h22, h23, h33]; ring⟩

/-! ### The steps of the descent -/

/-- Case 1 of Theorem A: if `m22 < 2 |m23|`, there is a form with `PD`, the same `a11`, a smaller
`m22 + m33`, whose `Rep` implies that of `A`.


-/
theorem step_shearY {A : Tern} (h : A.PD) (hv : A.m22 < 2 * A.m23 ∨ A.m22 < -(2 * A.m23)) :
    ∃ B : Tern, B.PD ∧ B.a11 = A.a11 ∧ B.m22 + B.m33 < A.m22 + A.m33 ∧ (B.Rep → A.Rep) := by
  rcases hv with hv | hv
  · exact ⟨A.shearY (-1), h.shearY (-1), rfl, by rw [m22_shearY, m33_shearY]; linarith,
      Rep.of_shearY⟩
  · exact ⟨A.shearY 1, h.shearY 1, rfl, by rw [m22_shearY, m33_shearY]; linarith,
      Rep.of_shearY⟩

/-- Case 2 of Theorem A: the same conclusion if `m33 < 2 |m23|`.


-/
theorem step_swapYZ {A : Tern} (h : A.PD) (hv : A.m33 < 2 * A.m23 ∨ A.m33 < -(2 * A.m23)) :
    ∃ B : Tern, B.PD ∧ B.a11 = A.a11 ∧ B.m22 + B.m33 < A.m22 + A.m33 ∧ (B.Rep → A.Rep) := by
  rw [← m22_swapYZ, ← m23_swapYZ] at hv
  obtain ⟨B, h1, h2, h3, h4⟩ := step_shearY h.swapYZ hv
  rw [m22_swapYZ, m33_swapYZ] at h3
  exact ⟨B, h1, h2, by linarith, fun hB => Rep.of_swapYZ (h4 hB)⟩

/-- Normalization of `a12` and `a13`: there is a form with `PD`, the same `a11` and the same three minors,
with `|2 a12| ≤ a11` and `|2 a13| ≤ a11`, whose `Rep` implies that of `A`.

-/
theorem exists_normalized {A : Tern} (h : A.PD) :
    ∃ B : Tern, B.PD ∧ B.a11 = A.a11 ∧ B.m22 = A.m22 ∧ B.m23 = A.m23 ∧ B.m33 = A.m33 ∧
      -B.a11 ≤ 2 * B.a12 ∧ 2 * B.a12 ≤ B.a11 ∧ -B.a11 ≤ 2 * B.a13 ∧ 2 * B.a13 ≤ B.a11 ∧
      (B.Rep → A.Rep) := by
  obtain ⟨r, hr1, hr2⟩ := exists_round A.a12 A.a11 h.a11_pos
  obtain ⟨s, hs1, hs2⟩ := exists_round A.a13 A.a11 h.a11_pos
  exact ⟨A.shearX r s, h.shearX r s, rfl, m22_shearX A r s, m23_shearX A r s, m33_shearX A r s,
    hr1, hr2, hs1, hs2, Rep.of_shearX⟩

/-- Case 3 of Theorem A: if `2 |m23| ≤ m22` and `2 |m23| ≤ m33`, then `A` has `Rep`, or there is a form with
`PD` and a smaller `a11` whose `Rep` implies that of `A`.


-/
theorem step_reduced {A : Tern} (h : A.PD) (h1 : -A.m22 ≤ 2 * A.m23) (h2 : 2 * A.m23 ≤ A.m22)
    (h3 : -A.m33 ≤ 2 * A.m23) (h4 : 2 * A.m23 ≤ A.m33) :
    A.Rep ∨ ∃ C : Tern, C.PD ∧ C.a11 < A.a11 ∧ (C.Rep → A.Rep) := by
  obtain ⟨B, hB, e11, e22, e23, e33, b1, b2, b3, b4, hrep⟩ := exists_normalized h
  by_cases c1 : B.a22 < B.a11
  · exact Or.inr ⟨B.swapXY, hB.swapXY, lt_of_lt_of_eq c1 e11, fun hC => hrep (Rep.of_swapXY hC)⟩
  by_cases c2 : B.a33 < B.a11
  · exact Or.inr ⟨B.swapYZ.swapXY, hB.swapYZ.swapXY, lt_of_lt_of_eq c2 e11,
      fun hC => hrep (Rep.of_swapYZ (Rep.of_swapXY hC))⟩
  refine Or.inl (hrep (rep_of_reduced hB ?_))
  rw [← e22, ← e23] at h1 h2
  rw [← e33, ← e23] at h3 h4
  exact ⟨h1, h2, h3, h4, b1, b2, b3, b4, not_lt.mp c1, not_lt.mp c2⟩

/-! ### Theorem A -/

/-- One step of the descent: if every form with `PD` and a smaller `a11` has `Rep`, and every form with
`PD`, the same `a11` and a smaller `m22 + m33` has `Rep`, then `A` has `Rep`.

-/
theorem rep_of_smaller {A : Tern} (h : A.PD)
    (ih₁ : ∀ C : Tern, C.PD → C.a11 < A.a11 → C.Rep)
    (ih₂ : ∀ B : Tern, B.PD → B.a11 = A.a11 → B.m22 + B.m33 < A.m22 + A.m33 → B.Rep) : A.Rep := by
  by_cases c1 : A.m22 < 2 * A.m23 ∨ A.m22 < -(2 * A.m23)
  · obtain ⟨B, h1, h2, h3, h4⟩ := step_shearY h c1
    exact h4 (ih₂ B h1 h2 h3)
  by_cases c2 : A.m33 < 2 * A.m23 ∨ A.m33 < -(2 * A.m23)
  · obtain ⟨B, h1, h2, h3, h4⟩ := step_swapYZ h c2
    exact h4 (ih₂ B h1 h2 h3)
  rw [not_or, not_lt, not_lt] at c1 c2
  rcases step_reduced h (by linarith [c1.2]) c1.1 (by linarith [c2.2]) c2.1 with hA | ⟨C, h1, h2, h3⟩
  · exact hA
  · exact h3 (ih₁ C h1 h2)

/-- Theorem A: a form with `a11 > 0`, `m22 > 0`, `det = 1` takes only values that are sums of three squares.



-/
theorem PD.rep {A : Tern} (h : A.PD) : A.Rep := by
  have outer : ∀ k : ℕ, ∀ A : Tern, A.PD → A.a11 ≤ k → A.Rep := by
    intro k
    induction k with
    | zero =>
      intro A hA hk
      have := hA.a11_pos
      omega
    | succ k ihk =>
      have inner : ∀ m : ℕ, ∀ A : Tern, A.PD → A.a11 ≤ k + 1 → A.m22 + A.m33 ≤ m → A.Rep := by
        intro m
        induction m with
        | zero =>
          intro A hA _ hm
          have := hA.m22_pos
          have := hA.m33_pos
          omega
        | succ m ihm =>
          intro A hA hk hm
          refine rep_of_smaller hA (fun C hC hlt => ihk C hC (by omega))
            (fun B hB he hlt => ihm B hB (by omega) (by omega))
      intro A hA hk
      exact inner (A.m22 + A.m33).toNat A hA (by omega) (by omega)
  exact outer A.a11.toNat A h (by omega)

/-! ### Checks -/

-- Non-vacuity of `Reduced`: the identity form (it also has `PD`, see Form.lean).
example : (⟨1, 0, 0, 1, 0, 1⟩ : Tern).Reduced := by norm_num [Reduced, m22, m23, m33]

-- Negative controls of `Reduced`. `(2, -1, 0, 1, 0, 1)` has `PD` and satisfies (i) to (iv), but a11 > a22 and a11 > a33;
-- `(1, 0, 0, 1, -20, 401)` has `PD` and fails only (i). Neither is the identity.
example : (⟨2, -1, 0, 1, 0, 1⟩ : Tern).PD ∧ ¬ (⟨2, -1, 0, 1, 0, 1⟩ : Tern).Reduced :=
  ⟨⟨by norm_num, by norm_num [m22], by norm_num [det]⟩, by norm_num [Reduced, m22, m23, m33]⟩

example : (⟨1, 0, 0, 1, -20, 401⟩ : Tern).PD ∧ ¬ (⟨1, 0, 0, 1, -20, 401⟩ : Tern).Reduced :=
  ⟨⟨by norm_num, by norm_num [m22], by norm_num [det]⟩, by norm_num [Reduced, m22, m23, m33]⟩

-- equality at `(2, 1, 2)`; the bound on `b` cannot be dropped, see `(2, 2, 2)`.
example : 3 * (2 : ℤ) ^ 2 = 4 * (2 * 2 - 1 ^ 2) := by norm_num

example : ¬ (3 * (2 : ℤ) ^ 2 ≤ 4 * (2 * 2 - 2 ^ 2)) := by norm_num

-- The two earlier steps can be used: the form of `n = 3` has m22 = 9 < 30 = -(2 m23), and its `swapYZ` has m33 = 9 < 30.
example : ∃ B : Tern, B.PD ∧ B.a11 = 9 ∧ B.m22 + B.m33 < 35 ∧ (B.Rep → (⟨9, 15, 1, 26, 0, 3⟩ : Tern).Rep) := by
  have h : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).PD := ⟨by norm_num, by norm_num [m22], by norm_num [det]⟩
  obtain ⟨B, h1, h2, h3, h4⟩ := step_shearY h (Or.inr (by norm_num [m22, m23]))
  have h5 : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).m22 + (⟨9, 15, 1, 26, 0, 3⟩ : Tern).m33 = 35 := by
    norm_num [m22, m33]
  exact ⟨B, h1, h2, lt_of_lt_of_eq h3 h5, h4⟩

-- Theorem A applied to the form of `n = 3` at `(0, 0, 1)`. (That `det = 1` cannot be dropped is shown in Main.lean.)
example : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 3 := by
  have h : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).PD := ⟨by norm_num, by norm_num [m22], by norm_num [det]⟩
  obtain ⟨u, v, w, e⟩ := h.rep 0 0 1
  exact ⟨u, v, w, by rw [e]; norm_num [eval]⟩

end Tern

end HC.ThreeSq
