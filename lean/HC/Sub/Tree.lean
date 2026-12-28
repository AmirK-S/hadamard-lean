/-
Lemma TR: a sum of at most `2 ^ h` members of `K e` is in `K (treeE h e)`.
Natural numbers only.




The mathematics is J. Kline's ("A subpower bound on the doublings needed for Hadamard orders").


Depends on: HC.Sub.Dense, HC.Asym.Main.
-/
import HC.Sub.Dense
import HC.Asym.Main

set_option autoImplicit false  -- stricter than the default, an unknown name is an error

namespace HC
namespace Sub

/-- Width exponent after a balanced tree of height `h`: `2 ^ h * (e + 1) - 1`, without subtraction. -/
def treeE : ℕ → ℕ → ℕ
  | 0, e => e
  | h + 1, e => 2 * treeE h e + 1

/-- Closed form of the exponent of the tree: `treeE h e + 1 = 2 ^ h * (e + 1)`.
 -/
theorem treeE_add_one (h e : ℕ) : treeE h e + 1 = 2 ^ h * (e + 1) := by
  induction h with
  | zero => simp [treeE]
  | succ h ih =>
    have h1 : 2 ^ (h + 1) * (e + 1) = 2 * (2 ^ h * (e + 1)) := by ring
    rw [h1, ← ih, treeE]
    ring

/-- Value: a tree of height `2` over width exponent `1` ends at `7 = 2 ^ 2 * 2 - 1`.
 -/
example : treeE 2 1 = 7 := by
  rfl

/-- (TR) A list of at most `2 ^ h` members of `K e` has its sum in `K (treeE h e)`.




-/
theorem tree_sum {K : ℕ → ℕ → Prop} (hK : Closed K) {e : ℕ} :
    ∀ (h : ℕ) (ws : List ℕ), ws.length ≤ 2 ^ h → (∀ w ∈ ws, K e w) → K (treeE h e) ws.sum := by
  intro h
  induction h with
  | zero =>
    intro ws hl hR
    match ws, hl, hR with
    | [], _, _ => simpa using hK.zero (treeE 0 e)
    | [w], _, hR => simpa [treeE] using hR w (by simp)
    | _ :: _ :: _, hl, _ => simp at hl
  | succ h ih =>
    intro ws hl hR
    have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have ha := ih (ws.take (2 ^ h)) (List.length_take_le _ _)
      (fun w hw => hR w (List.mem_of_mem_take hw))
    have hb := ih (ws.drop (2 ^ h)) (by rw [List.length_drop]; omega)
      (fun w hw => hR w (List.mem_of_mem_drop hw))
    rw [← List.sum_take_add_sum_drop ws (2 ^ h)]
    exact hK.add ha hb

/-- The same with `Asym.SumOf`.
 -/
theorem sumOf_tree {K : ℕ → ℕ → Prop} (hK : Closed K) {e h x : ℕ}
    (hx : Asym.SumOf (K e) (2 ^ h) x) : K (treeE h e) x := by
  obtain ⟨ws, hl, hs, hR⟩ := hx
  exact hs ▸ tree_sum hK h ws hl hR

end Sub
end HC
