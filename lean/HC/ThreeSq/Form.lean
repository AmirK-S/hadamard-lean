/-
Lattice algebra I.
An integral ternary quadratic form is six integers. Four moves act on it (two shears, two swaps). Each move keeps
the determinant and carries values exactly.




Names. Everything about forms lives in `HC.ThreeSq.Tern`.




In the comments a, u, v, w stand for `a11`, `m22`, `m23`, `m33`.
Depends on: Mathlib only.
-/
import Mathlib

namespace HC.ThreeSq

/-- An integral ternary quadratic form, by the six entries of its symmetric matrix
`(a11, a12, a13; a12, a22, a23; a13, a23, a33)`. -/
structure Tern where
  a11 : ℤ
  a12 : ℤ
  a13 : ℤ
  a22 : ℤ
  a23 : ℤ
  a33 : ℤ

namespace Tern

/-! ### Definitions -/

/-- The value `a11 x² + a22 y² + a33 z² + 2 a12 xy + 2 a13 xz + 2 a23 yz` of the form at `(x, y, z)`. -/
def eval (A : Tern) (x y z : ℤ) : ℤ :=
  A.a11 * x ^ 2 + A.a22 * y ^ 2 + A.a33 * z ^ 2
    + 2 * A.a12 * x * y + 2 * A.a13 * x * z + 2 * A.a23 * y * z

/-- The determinant of the symmetric matrix, expanded along the first row. -/
def det (A : Tern) : ℤ :=
  A.a11 * (A.a22 * A.a33 - A.a23 ^ 2) - A.a12 * (A.a12 * A.a33 - A.a13 * A.a23)
    + A.a13 * (A.a12 * A.a23 - A.a13 * A.a22)

/-- The minor `a11 a22 - a12²`. -/
def m22 (A : Tern) : ℤ := A.a11 * A.a22 - A.a12 ^ 2

/-- The minor `a11 a23 - a12 a13`. -/
def m23 (A : Tern) : ℤ := A.a11 * A.a23 - A.a12 * A.a13

/-- The minor `a11 a33 - a13²`. -/
def m33 (A : Tern) : ℤ := A.a11 * A.a33 - A.a13 ^ 2

/-- The three conditions used by the descent: `a11 > 0`, `m22 > 0`, `det = 1`. (Sylvester's conditions
for a positive definite form, plus determinant 1. Positive definiteness itself is never used.) -/
structure PD (A : Tern) : Prop where
  a11_pos : 0 < A.a11
  m22_pos : 0 < A.m22
  det_eq : A.det = 1

/-- Every value of the form is a sum of three squares of integers. -/
def Rep (A : Tern) : Prop := ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = A.eval x y z

/-- The move `x ↦ x + r y + s z`. -/
def shearX (A : Tern) (r s : ℤ) : Tern :=
  ⟨A.a11, A.a12 + r * A.a11, A.a13 + s * A.a11, A.a22 + 2 * r * A.a12 + r ^ 2 * A.a11,
    A.a23 + r * A.a13 + s * A.a12 + r * s * A.a11, A.a33 + 2 * s * A.a13 + s ^ 2 * A.a11⟩

/-- The move `y ↦ y + t z`. -/
def shearY (A : Tern) (t : ℤ) : Tern :=
  ⟨A.a11, A.a12, A.a13 + t * A.a12, A.a22, A.a23 + t * A.a22, A.a33 + 2 * t * A.a23 + t ^ 2 * A.a22⟩

/-- The move that exchanges the first two variables. -/
def swapXY (A : Tern) : Tern := ⟨A.a22, A.a12, A.a23, A.a11, A.a13, A.a33⟩

/-- The move that exchanges the last two variables. -/
def swapYZ (A : Tern) : Tern := ⟨A.a11, A.a13, A.a12, A.a33, A.a23, A.a22⟩

/-! ### The minor identity and Lemma A1 -/

/-- Identity (I2): `m22 m33 - m23² = a11 det`, for every form.
 -/
theorem m22_mul_m33 (A : Tern) : A.m22 * A.m33 - A.m23 ^ 2 = A.a11 * A.det := by
  simp only [m22, m33, m23, det]
  ring

/-- Lemma A1, first part: `m33 > 0` under `PD`.

-/
theorem PD.m33_pos {A : Tern} (h : A.PD) : 0 < A.m33 := by
  have e := m22_mul_m33 A
  rw [h.det_eq, mul_one] at e
  have h1 := h.a11_pos
  have h2 := sq_nonneg A.m23
  have h3 : 0 < A.m22 * A.m33 := by linarith
  exact pos_of_mul_pos_right h3 h.m22_pos.le

/-- Lemma A1, second part: `a22 > 0` under `PD`.
 -/
theorem PD.a22_pos {A : Tern} (h : A.PD) : 0 < A.a22 := by
  have e : A.a11 * A.a22 = A.m22 + A.a12 ^ 2 := by
    simp only [m22]
    ring
  have h1 := h.m22_pos
  have h2 := sq_nonneg A.a12
  have h3 : 0 < A.a11 * A.a22 := by linarith
  exact pos_of_mul_pos_right h3 h.a11_pos.le

/-- Lemma A1, third part: `a33 > 0` under `PD`.
 -/
theorem PD.a33_pos {A : Tern} (h : A.PD) : 0 < A.a33 := by
  have e : A.a11 * A.a33 = A.m33 + A.a13 ^ 2 := by
    simp only [m33]
    ring
  have h1 := h.m33_pos
  have h2 := sq_nonneg A.a13
  have h3 : 0 < A.a11 * A.a33 := by linarith
  exact pos_of_mul_pos_right h3 h.a11_pos.le

/-! ### The move `shearX`: value, determinant, minors, `PD`, `Rep` -/

/-- The new form at `(x, y, z)` is the old one at `(x + r y + s z, y, z)`.
 -/
theorem eval_shearX (A : Tern) (r s x y z : ℤ) :
    (A.shearX r s).eval x y z = A.eval (x + r * y + s * z) y z := by
  simp only [shearX, eval]
  ring


/-- `shearX` keeps the determinant.

-/
theorem det_shearX (A : Tern) (r s : ℤ) : (A.shearX r s).det = A.det := by
  simp only [shearX, det]
  ring

/-- `shearX` keeps `m22`. -/
theorem m22_shearX (A : Tern) (r s : ℤ) : (A.shearX r s).m22 = A.m22 := by
  simp only [shearX, m22]
  ring

/-- `shearX` keeps `m23`. -/
theorem m23_shearX (A : Tern) (r s : ℤ) : (A.shearX r s).m23 = A.m23 := by
  simp only [shearX, m23]
  ring

/-- `shearX` keeps `m33`. -/
theorem m33_shearX (A : Tern) (r s : ℤ) : (A.shearX r s).m33 = A.m33 := by
  simp only [shearX, m33]
  ring

/-- `shearX` keeps `PD`.

-/
theorem PD.shearX {A : Tern} (h : A.PD) (r s : ℤ) : (A.shearX r s).PD := by
  exact ⟨h.a11_pos, by rw [m22_shearX]; exact h.m22_pos, by rw [det_shearX]; exact h.det_eq⟩

/-- `Rep` can be pulled back along `shearX`.


-/
theorem Rep.of_shearX {A : Tern} {r s : ℤ} (h : (A.shearX r s).Rep) : A.Rep := by
  intro x y z
  obtain ⟨u, v, w, e⟩ := h (x - r * y - s * z) y z
  rw [eval_shearX, show x - r * y - s * z + r * y + s * z = x by ring] at e
  exact ⟨u, v, w, e⟩

/-! ### The move `shearY` -/

/-- The new form at `(x, y, z)` is the old one at `(x, y + t z, z)`.
 -/
theorem eval_shearY (A : Tern) (t x y z : ℤ) : (A.shearY t).eval x y z = A.eval x (y + t * z) z := by
  simp only [shearY, eval]
  ring

/-- `shearY` keeps the determinant. -/
theorem det_shearY (A : Tern) (t : ℤ) : (A.shearY t).det = A.det := by
  simp only [shearY, det]
  ring

/-- `shearY` keeps `m22`. -/
theorem m22_shearY (A : Tern) (t : ℤ) : (A.shearY t).m22 = A.m22 := by
  rfl

/-- `m23` becomes `m23 + t m22`. -/
theorem m23_shearY (A : Tern) (t : ℤ) : (A.shearY t).m23 = A.m23 + t * A.m22 := by
  simp only [shearY, m22, m23]
  ring

/-- `m33` becomes `m33 + 2 t m23 + t² m22`. -/
theorem m33_shearY (A : Tern) (t : ℤ) : (A.shearY t).m33 = A.m33 + 2 * t * A.m23 + t ^ 2 * A.m22 := by
  simp only [shearY, m22, m23, m33]
  ring

/-- `shearY` keeps `PD`.
 -/
theorem PD.shearY {A : Tern} (h : A.PD) (t : ℤ) : (A.shearY t).PD := by
  exact ⟨h.a11_pos, by rw [m22_shearY]; exact h.m22_pos, by rw [det_shearY]; exact h.det_eq⟩

/-- `Rep` can be pulled back along `shearY`.
 -/
theorem Rep.of_shearY {A : Tern} {t : ℤ} (h : (A.shearY t).Rep) : A.Rep := by
  intro x y z
  obtain ⟨u, v, w, e⟩ := h x (y - t * z) z
  rw [eval_shearY, show y - t * z + t * z = y by ring] at e
  exact ⟨u, v, w, e⟩

/-! ### The move `swapXY` -/

/-- The new form at `(x, y, z)` is the old one at `(y, x, z)`.
 -/
theorem eval_swapXY (A : Tern) (x y z : ℤ) : A.swapXY.eval x y z = A.eval y x z := by
  simp only [swapXY, eval]
  ring

/-- `swapXY` keeps the determinant. -/
theorem det_swapXY (A : Tern) : A.swapXY.det = A.det := by
  simp only [swapXY, det]
  ring

/-- `swapXY` keeps `m22`. -/
theorem m22_swapXY (A : Tern) : A.swapXY.m22 = A.m22 := by
  simp only [swapXY, m22]
  ring

/-- `swapXY` keeps `PD` (the new `a11` is `a22`).
 -/
theorem PD.swapXY {A : Tern} (h : A.PD) : A.swapXY.PD := by
  exact ⟨h.a22_pos, by rw [m22_swapXY]; exact h.m22_pos, by rw [det_swapXY]; exact h.det_eq⟩

/-- `Rep` can be pulled back along `swapXY`. -/
theorem Rep.of_swapXY {A : Tern} (h : A.swapXY.Rep) : A.Rep := by
  intro x y z
  obtain ⟨u, v, w, e⟩ := h y x z
  rw [eval_swapXY] at e
  exact ⟨u, v, w, e⟩

/-! ### The move `swapYZ` -/

/-- The new form at `(x, y, z)` is the old one at `(x, z, y)`.
 -/
theorem eval_swapYZ (A : Tern) (x y z : ℤ) : A.swapYZ.eval x y z = A.eval x z y := by
  simp only [swapYZ, eval]
  ring

/-- `swapYZ` keeps the determinant. -/
theorem det_swapYZ (A : Tern) : A.swapYZ.det = A.det := by
  simp only [swapYZ, det]
  ring

/-- The new `m22` is the old `m33`. -/
theorem m22_swapYZ (A : Tern) : A.swapYZ.m22 = A.m33 := by
  rfl

/-- `swapYZ` keeps `m23`. -/
theorem m23_swapYZ (A : Tern) : A.swapYZ.m23 = A.m23 := by
  simp only [swapYZ, m23]
  ring

/-- The new `m33` is the old `m22`. -/
theorem m33_swapYZ (A : Tern) : A.swapYZ.m33 = A.m22 := by
  rfl

/-- `swapYZ` keeps `PD`.
 -/
theorem PD.swapYZ {A : Tern} (h : A.PD) : A.swapYZ.PD := by
  exact ⟨h.a11_pos, by rw [m22_swapYZ]; exact h.m33_pos, by rw [det_swapYZ]; exact h.det_eq⟩

/-- `Rep` can be pulled back along `swapYZ`. -/
theorem Rep.of_swapYZ {A : Tern} (h : A.swapYZ.Rep) : A.Rep := by
  intro x y z
  obtain ⟨u, v, w, e⟩ := h x z y
  rw [eval_swapYZ] at e
  exact ⟨u, v, w, e⟩

/-! ### Rounding (Lemma A2) -/

/-- Lemma A2: for integers `k` and `m > 0` some translate `k + t m` satisfies `-m ≤ 2 (k + t m) ≤ m`.

-/
theorem exists_round (k m : ℤ) (hm : 0 < m) : ∃ t : ℤ, -m ≤ 2 * (k + t * m) ∧ 2 * (k + t * m) ≤ m := by
  have e := Int.emod_add_mul_ediv (2 * k + m) (2 * m)
  have h1 := Int.emod_nonneg (2 * k + m) (show 2 * m ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * k + m) (show 0 < 2 * m by omega)
  refine ⟨-((2 * k + m) / (2 * m)), ?_, ?_⟩ <;> linarith

/-! ### Checks of the definitions (no `sorry` lemma is used here)

`(9, 15, 1, 26, 0, 3)` is the form of `n = 3` in the worked example. -/



example : (⟨1, 0, 0, 1, 0, 1⟩ : Tern).PD := ⟨by norm_num, by norm_num [m22], by norm_num [det]⟩

example : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).PD := ⟨by norm_num, by norm_num [m22], by norm_num [det]⟩

-- The three minors and two values (the cross terms count: 70 at `(1, 1, 1)`).
example : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).m22 = 9 ∧ (⟨9, 15, 1, 26, 0, 3⟩ : Tern).m23 = -15 ∧
    (⟨9, 15, 1, 26, 0, 3⟩ : Tern).m33 = 26 := by
  norm_num [m22, m23, m33]

example : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).eval 0 0 1 = 3 ∧ (⟨9, 15, 1, 26, 0, 3⟩ : Tern).eval 1 1 1 = 70 := by
  norm_num [eval]

-- Steps 1, 3 (swap) and 4 of the worked example.
example : (⟨9, 15, 1, 26, 0, 3⟩ : Tern).shearY 1 = ⟨9, 15, 16, 26, 26, 29⟩ := by norm_num [shearY]

example : (⟨9, 15, 31, 26, 52, 107⟩ : Tern).swapYZ = ⟨9, 31, 15, 107, 52, 26⟩ := by norm_num [swapYZ]

example : (⟨9, 31, -16, 107, -55, 29⟩ : Tern).shearX (-3) 2 = ⟨9, 4, 2, 2, 1, 1⟩ := by norm_num [shearX]

example : (⟨9, 4, 2, 2, 1, 1⟩ : Tern).swapXY = ⟨2, 4, 1, 9, 2, 1⟩ := by norm_num [swapXY]

-- Negative controls of `PD`: determinant 2 is refused; determinant 1 with `a11 > 0` and `m22 < 0` is refused.
example : ¬ (⟨1, 0, 0, 1, 0, 2⟩ : Tern).PD := fun h => by
  have h1 := h.det_eq
  norm_num [det] at h1

example : (⟨1, 0, 0, -1, 0, -1⟩ : Tern).det = 1 ∧ ¬ (⟨1, 0, 0, -1, 0, -1⟩ : Tern).PD :=
  ⟨by norm_num [det], fun h => by
    have h1 := h.m22_pos
    norm_num [m22] at h1⟩

-- Negative control: `0 < m` cannot be weakened to `0 ≤ m`.
example : ¬ ∃ t : ℤ, -(0 : ℤ) ≤ 2 * (1 + t * 0) ∧ 2 * (1 + t * 0) ≤ (0 : ℤ) := by
  rintro ⟨t, _, h⟩
  omega

end Tern

end HC.ThreeSq
