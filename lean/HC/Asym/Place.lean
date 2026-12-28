/-
Placing one Golay pair (simplified Du-Jiang Theorem 5). Here `n = 4N` and `half N = 2N` in `ZMod (4N)`.
`half_add_half` and `rho_half_add` (which need `n = 4N`) are here; `rho` is in `GroupRing.lean`.





The lemmas of this file hold for every `N` (for `N = 0` they are statements about `ℤ[ℤ]`, still true), so
they carry no `[NeZero N]`; later files add it where `Fintype` or `ZMod.val` is used.

Depends on: HC.Asym.Golay.
-/
import HC.Asym.Golay

namespace HC
namespace Asym

noncomputable
section

/-! ### The half-turn `h = 2N` and the symmetrisation of a set -/

/-- `h = 2N` in `ZMod (4N)`. -/
def half (N : ℕ) : ZMod (4 * N) := ((2 * N : ℕ) : ZMod (4 * N))

/-- `S ∪ rho S`, the rho-symmetrisation of a set. -/
def sym {n : ℕ} (S : Finset (ZMod n)) : Finset (ZMod n) := S ∪ S.image rho

variable {N : ℕ}

/-- `h + h = 0` in `ZMod (4N)`.
-/
theorem half_add_half : half N + half N = 0 := by
  unfold half
  rw [← Nat.cast_add, show 2 * N + 2 * N = 4 * N by ring, ZMod.natCast_self]

/-- `rho (h + g) = h + rho g`. -/
theorem rho_half_add (g : ZMod (4 * N)) : rho (half N + g) = half N + rho g := by
  unfold rho
  linear_combination (-1 : ZMod (4 * N)) * half_add_half (N := N)

/-! ### The two sequences built from one pair -/

/-- `a = T^o E + T^(-1-o) F*`. -/
def pa (o : ZMod (4 * N)) (E F : A (4 * N)) : A (4 * N) :=
  mono o * E + mono (-1 - o) * inv F

/-- `b = T^h (T^o F - T^(-1-o) E*)`. -/
def pb (o : ZMod (4 * N)) (E F : A (4 * N)) : A (4 * N) :=
  mono (half N) * (mono o * F - mono (-1 - o) * inv E)

/-! ### The autocorrelation identity -/

/-- If `E E* + F F* = 2l`, then `a a* + b b* = 4l` for `a = pa o E F`, `b = pb o E F`.

-/
theorem pa_pb_sum {l : ℕ} {o : ZMod (4 * N)} {E F : A (4 * N)}
    (hEF : E * inv E + F * inv F = ((2 * l : ℕ) : A (4 * N))) :
    pa o E F * inv (pa o E F) + pb o E F * inv (pb o E F) = ((4 * l : ℕ) : A (4 * N)) := by
  have hu := mono_mul_inv_mono o
  have hv := mono_mul_inv_mono (-1 - o)
  have hw := mono_mul_inv_mono (half N)
  unfold pa pb
  simp only [map_add, map_sub, map_mul, inv_inv_apply]
  have h4 : ((4 * l : ℕ) : A (4 * N)) = 2 * ((2 * l : ℕ) : A (4 * N)) := by push_cast; ring
  rw [h4, ← hEF]
  linear_combination
    (E * inv E + mono (half N) * inv (mono (half N)) * F * inv F) * hu +
    (F * inv F + mono (half N) * inv (mono (half N)) * E * inv E) * hv +
    (F * inv F + E * inv E - (mono o * inv (mono (-1 - o)) * E * F +
      mono (-1 - o) * inv (mono o) * inv E * inv F)) * hw

/-! ### Supports -/

/-- Helper: `(-1-o) + (-(arc l)) = rho (o + arc l)`. -/
theorem image_neg_shift {n : ℕ} (l : ℕ) (o : ZMod n) :
    ((arc l).image Neg.neg).image ((-1 - o) + ·) = ((arc l).image (o + ·)).image rho := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp_apply, rho]
  ring

/-- With `I = o + arc l`: if `E, F` are signed on `arc l` and `I`, `rho I` are disjoint,
then `pa o E F` is signed on `I ∪ rho I`.

-/
theorem sig_pa {l : ℕ} {o : ZMod (4 * N)} {E F : A (4 * N)}
    (hE : Sig (arc l) E) (hF : Sig (arc l) F)
    (hd : Disjoint ((arc l).image (o + ·)) (((arc l).image (o + ·)).image rho)) :
    Sig (sym ((arc l).image (o + ·))) (pa o E F) := by
  have h2 := (hF.map_inv).mono_mul (-1 - o)
  rw [image_neg_shift] at h2
  exact (hE.mono_mul o).add h2 hd

/-- Same hypotheses: `pb o E F` is signed on `h + (I ∪ rho I)`.
 -/
theorem sig_pb {l : ℕ} {o : ZMod (4 * N)} {E F : A (4 * N)}
    (hE : Sig (arc l) E) (hF : Sig (arc l) F)
    (hd : Disjoint ((arc l).image (o + ·)) (((arc l).image (o + ·)).image rho)) :
    Sig ((sym ((arc l).image (o + ·))).image (half N + ·)) (pb o E F) := by
  have h2 := (hE.map_inv).mono_mul (-1 - o)
  rw [image_neg_shift] at h2
  exact ((hF.mono_mul o).sub h2 hd).mono_mul (half N)

/-! ### Symmetry of the supports -/

/-- `S ∪ rho S` is rho-symmetric. -/
theorem rhoSymm_sym {n : ℕ} (S : Finset (ZMod n)) : RhoSymm (sym S) := by
  intro g
  simp only [sym, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inr ⟨g, h, rfl⟩
    · exact Or.inl (by rw [rho_rho]; exact ha)
  · rintro (h | ⟨a, ha, hag⟩)
    · exact Or.inr ⟨rho g, h, rho_rho g⟩
    · left
      have h' := congrArg rho hag
      rw [rho_rho, rho_rho] at h'
      exact h' ▸ ha

/-- The shift by `h` of a rho-symmetric set is rho-symmetric.
-/
theorem RhoSymm.image_half {S : Finset (ZMod (4 * N))} (hS : RhoSymm S) :
    RhoSymm (S.image (half N + ·)) := by
  have hmem : ∀ x, x ∈ S.image (half N + ·) ↔ x - half N ∈ S := fun x => by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro h
      exact ⟨x - half N, h, by ring⟩
  intro g
  rw [hmem, hmem, hS (g - half N)]
  have h' : rho g - half N = rho (g - half N) := by
    unfold rho
    linear_combination (-1 : ZMod (4 * N)) * half_add_half (N := N)
  rw [h']

end

end Asym
end HC
