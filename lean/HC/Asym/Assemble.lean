/-
Assembling the Golay pairs: `n = 4N` with `0 < N` (`[NeZero N]`). A list of Golay lengths `l_1, ..., l_k`
with sum `N` gives `2k` sequences on the parts `Q λ_i l_i` of `ZMod (4N)`, offsets `λ_1 = 0`,
`λ_(i+1) = λ_i + l_i`.

The main statement is for `ls = l :: rest` with exponent `2 * rest.length + 1` (no natural subtraction in
`2k - 1`).




Depends on: HC.Asym.Layout, HC.Asym.Combine.
-/
import HC.Asym.Layout
import HC.Asym.Combine

open Matrix

namespace HC
namespace Asym

noncomputable
section

variable {N : ℕ} [NeZero N]

/-- Helper: the facts about one pair `(E, F)` placed at offset `m`:
supports of `pa`, `pb` rewritten into the four `J`-sets of `Q m l`, their symmetry and disjointness. -/
theorem pair_facts {m l : ℕ} {E F : A (4 * N)} (hE : Sig (arc l) E) (hF : Sig (arc l) F)
    (hml : m + l ≤ N) :
    Disjoint (J N m l) (J N (4 * N - m - l) l) ∧
    J N m l ∪ J N (4 * N - m - l) l ⊆ Q N m l ∧
    J N (2 * N + m) l ∪ J N (2 * N - m - l) l ⊆ Q N m l ∧
    RhoSymm (J N m l ∪ J N (4 * N - m - l) l) ∧
    RhoSymm (J N (2 * N + m) l ∪ J N (2 * N - m - l) l) ∧
    Sig (J N m l ∪ J N (4 * N - m - l) l) (pa (m : ZMod (4 * N)) E F) ∧
    Sig (J N (2 * N + m) l ∪ J N (2 * N - m - l) l) (pb (m : ZMod (4 * N)) E F) ∧
    Disjoint (J N m l ∪ J N (4 * N - m - l) l) (J N (2 * N + m) l ∪ J N (2 * N - m - l) l) := by
  have hI : (arc l).image ((m : ZMod (4 * N)) + ·) = J N m l := arc_image_add_eq_J hml
  have hparts := Q_parts_disjoint (N := N) hml
  have hd0 : Disjoint ((arc l).image ((m : ZMod (4 * N)) + ·))
      (((arc l).image ((m : ZMod (4 * N)) + ·)).image rho) := by
    rw [hI, J_image_rho hml]
    exact hparts.1
  have ha := sig_pa hE hF hd0
  have hb := sig_pb hE hF hd0
  have hsymA : sym ((arc l).image ((m : ZMod (4 * N)) + ·)) = J N m l ∪ J N (4 * N - m - l) l := by
    rw [sym, hI, J_image_rho hml]
  have hsymB : (sym ((arc l).image ((m : ZMod (4 * N)) + ·))).image (half N + ·) =
      J N (2 * N + m) l ∪ J N (2 * N - m - l) l := by
    rw [hsymA, Finset.image_union, J_image_half hml, J_image_half_rho hml]
  have hrA : RhoSymm (J N m l ∪ J N (4 * N - m - l) l) := by
    rw [← hsymA]; exact rhoSymm_sym _
  have hrB : RhoSymm (J N (2 * N + m) l ∪ J N (2 * N - m - l) l) := by
    rw [← hsymB]; exact (rhoSymm_sym _).image_half
  rw [hsymA] at ha
  rw [hsymB] at hb
  refine ⟨hparts.1, ?_, ?_, hrA, hrB, ha, hb, hparts.2.2⟩
  · intro x hx
    unfold Q
    simp only [Finset.mem_union] at hx ⊢
    tauto
  · intro x hx
    unfold Q
    simp only [Finset.mem_union] at hx ⊢
    tauto

/-- Adding one pair: a stage on `W m` with constant `4m` and size `2^d`, plus a Golay pair
of length `l > 0` with `m + l ≤ N`, gives a stage on `W (m + l)` with constant `4(m + l)` and size
`2^(d+2)`.


-/
theorem Stage.addPair {m l d : ℕ} {E F : A (4 * N)}
    (h : Stage (W N m) ((4 * m : ℕ) : A (4 * N)) d) (hEF : IsGolay l E F) (hl : 0 < l)
    (hml : m + l ≤ N) :
    Stage (W N (m + l)) ((4 * (m + l) : ℕ) : A (4 * N)) (d + 2) := by
  obtain ⟨hE, hF, hEF'⟩ := hEF
  obtain ⟨hdA, hsA, hsB, hrA, hrB, ha, hb, hparts⟩ := pair_facts (N := N) hE hF hml
  have hQ := disjoint_Q (N := N) (o := 0) (l := m) (o' := m) (l' := l) (by omega) hml
  have s1 := h.step ha (Disjoint.mono_right hsA hQ) hrA
  have s2 := s1.step hb (Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right hsB hQ, hparts⟩) hrB
  have hW : W N m ∪ (J N m l ∪ J N (4 * N - m - l) l) ∪ (J N (2 * N + m) l ∪ J N (2 * N - m - l) l) =
      W N (m + l) := by
    rw [← W_union_Q hml, Q]
    simp only [Finset.union_assoc]
  have hc : ((4 * m : ℕ) : A (4 * N)) + pa (m : ZMod (4 * N)) E F * inv (pa (m : ZMod (4 * N)) E F) +
      pb (m : ZMod (4 * N)) E F * inv (pb (m : ZMod (4 * N)) E F) = ((4 * (m + l) : ℕ) : A (4 * N)) := by
    rw [add_assoc, pa_pb_sum hEF']
    push_cast
    ring
  rw [hW, hc] at s2
  exact s2

/-- First pair: a Golay pair of length `0 < l ≤ N` gives a stage on `W l` with constant
`4l` and size `2^1`. -/
theorem stage_firstPair {l : ℕ} {E F : A (4 * N)} (hEF : IsGolay l E F) (hl : 0 < l)
    (hlN : l ≤ N) :
    Stage (W N l) ((4 * l : ℕ) : A (4 * N)) 1 := by
  obtain ⟨hE, hF, hEF'⟩ := hEF
  obtain ⟨hdA, -, -, hrA, hrB, ha, hb, hparts⟩ := pair_facts (N := N) (m := 0) hE hF (by omega)
  have s1 := (Stage.base ha hrA).step hb hparts hrB
  have hW : (J N 0 l ∪ J N (4 * N - 0 - l) l) ∪ (J N (2 * N + 0) l ∪ J N (2 * N - 0 - l) l) = W N l := by
    rw [W, Q]
    simp only [Finset.union_assoc]
  rw [hW, pa_pb_sum hEF'] at s1
  exact s1

/-- Adding a list of positive Golay lengths: from a stage on `W m` (constant `4m`, size
`2^d`) with `m + sum ≤ N`, get a stage on `W (m + sum)` (constant `4(m + sum)`, size
`2^(d + 2·length)`).
-/
theorem Stage.addList (ls : List ℕ) (hls : ∀ l ∈ ls, 0 < l ∧ GolayLen l) {m d : ℕ}
    (h : Stage (W N m) ((4 * m : ℕ) : A (4 * N)) d) (hsum : m + ls.sum ≤ N) :
    Stage (W N (m + ls.sum)) ((4 * (m + ls.sum) : ℕ) : A (4 * N)) (d + 2 * ls.length) := by
  induction ls generalizing m d with
  | nil => simpa using h
  | cons l rest ih =>
    have hl := hls l (by simp)
    rw [List.sum_cons] at hsum
    obtain ⟨E, F, hEF⟩ := hl.2 (4 * N) (by omega)
    have h1 := h.addPair hEF hl.1 (by omega)
    have h2 := ih (fun x hx => hls x (by simp [hx])) h1 (by omega)
    have e1 : m + (l :: rest).sum = m + l + rest.sum := by rw [List.sum_cons, add_assoc]
    have e2 : d + 2 * (l :: rest).length = d + 2 + 2 * rest.length := by rw [List.length_cons]; ring
    rw [e1, e2]
    exact h2

/-- A nonempty list `l :: rest` of positive Golay lengths with sum `N` gives a
`2^(2·|rest|+1)`-square matrix `X` over `ℤ[ZMod (4N)]` whose coefficient matrices are all signed
permutation matrices and with `X X† = 4N·1`.
 -/
theorem exists_perfect (l : ℕ) (rest : List ℕ) (hls : ∀ x ∈ l :: rest, 0 < x ∧ GolayLen x)
    (hsum : (l :: rest).sum = N) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (X : Matrix ι ι (A (4 * N))),
      Fintype.card ι = 2 ^ (2 * rest.length + 1) ∧ (∀ g, IsSP (cm X g)) ∧
        X * dag X = ((4 * N : ℕ) : A (4 * N)) • (1 : Matrix ι ι (A (4 * N))) := by
  have hl := hls l (by simp)
  have hsum' : l + rest.sum = N := by simpa using hsum
  obtain ⟨E, F, hEF⟩ := hl.2 (4 * N) (by omega)
  have s0 := stage_firstPair hEF hl.1 (by omega)
  have s1 := s0.addList rest (fun x hx => hls x (by simp [hx])) (by omega)
  rw [hsum', W_self] at s1
  obtain ⟨ι, _, _, X, hc, hG, hP, -⟩ := s1
  refine ⟨ι, inferInstance, inferInstance, X, ?_, fun g => hG.1 g (Finset.mem_univ g), hP.1⟩
  rw [hc, add_comm]

end

/-- Non-vacuity: the pair `(1, 1)` of length 1 gives a stage on `W 1 1 = ZMod 4` (size 2). -/
example : Stage (W 1 1) ((4 * 1 : ℕ) : A (4 * 1)) 1 :=
  stage_firstPair isGolay_one Nat.one_pos le_rfl

end Asym
end HC
