/-
Turns the hypothesis `hT : ThreeSquares` of the obstruction theorems into a theorem, from
`HC.ThreeSq.sum_three_squares`: a caller passes `HC.Obst2.threeSquares` for `hT`.

Depends on: HC.Obst2.ExactTest (definition `HC.Obst2.ThreeSquares`), HC.ThreeSq.Main.





-/
import HC.Obst2.ExactTest
import HC.ThreeSq.Main

/-- The hypothesis `ThreeSquares` of the obstruction theorems holds.
 -/
theorem HC.Obst2.threeSquares : HC.Obst2.ThreeSquares :=
  HC.ThreeSq.sum_three_squares

/-! ### Checks (no `sorry` theorem is used in the first one) -/

-- `ThreeSquares` unfolds to exactly the statement of `HC.ThreeSq.sum_three_squares`.
example : HC.Obst2.ThreeSquares =
    (∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := rfl

-- The headline has the type `ThreeSquares`.
example : HC.Obst2.ThreeSquares := HC.ThreeSq.sum_three_squares
