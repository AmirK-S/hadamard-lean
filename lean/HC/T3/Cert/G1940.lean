/-
Order 1940 = 4 * 485, n = 5 * 97. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(3,2), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 97 of R. J. Turyn (1972, q =
193). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1940 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 5): base sequences BS(3,2), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 97: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 193, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/485 read as x -> (x mod 5, x mod 97). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1940_gs : HasOrder 1940` (a Hadamard matrix of order 1940 exists).
Data: four sign sequences a, b, c, d on Z/485 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
75ac8b98ada1c40ec7539f856d2a7c4018860f32c67ceb9668270245cb056deb.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1940 : ℕ :=
  68771203538650551436006077101052640676288112449974965228203009717558897218968980336045378939091061438706465563531461150996751924662654607059258256
/-- Sequence b. -/
def mB1940 : ℕ :=
  65939168847996094585774854746156616117911412405645214206090794978117721096383440165745499376200560225946858643489624483617461199605111012320774131
/-- Sequence c. -/
def mC1940 : ℕ :=
  74450938847502081788174826395930152365387588285167580026162992334332182077790434413960913579661929761008540769066623292976298982098888761336966831
/-- Sequence d. -/
def mD1940 : ℕ :=
  35100158500487887402499869845914436798118238771239800150970839117801338441866862705597845057844942992853730585068649984948943812680976677551136050

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1940_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 485 mA1940 (lo + j + 1) + agree 485 mB1940 (lo + j + 1) + agree 485 mC1940 (lo + j + 1) + agree 485 mD1940 (lo + j + 1) == 2 * 485

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1940_join {lo len c : ℕ} (h : lagsOK 485 mA1940 mB1940 mC1940 mD1940 lo = true) (hp : g1940_piece lo len = true) (hc : c = lo + len) :
    lagsOK 485 mA1940 mB1940 mC1940 mD1940 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1940_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 485 mA1940 mB1940 mC1940 mD1940 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1940_lags0 : g1940_piece 0 69 = true := by decide +kernel
theorem g1940_lags1 : g1940_piece 69 69 = true := by decide +kernel
theorem g1940_lags2 : g1940_piece 138 69 = true := by decide +kernel
theorem g1940_lags3 : g1940_piece 207 35 = true := by decide +kernel
theorem g1940_upto0 : lagsOK 485 mA1940 mB1940 mC1940 mD1940 69 = true := g1940_join (lo := 0) rfl g1940_lags0 rfl
theorem g1940_upto1 : lagsOK 485 mA1940 mB1940 mC1940 mD1940 138 = true := g1940_join (lo := 69) g1940_upto0 g1940_lags1 rfl
theorem g1940_upto2 : lagsOK 485 mA1940 mB1940 mC1940 mD1940 207 = true := g1940_join (lo := 138) g1940_upto1 g1940_lags2 rfl
theorem g1940_upto3 : lagsOK 485 mA1940 mB1940 mC1940 mD1940 242 = true := g1940_join (lo := 207) g1940_upto2 g1940_lags3 rfl
theorem g1940_guard : ((485 != 0) && maskOK 485 mA1940 && maskOK 485 mB1940 && maskOK 485 mC1940 && maskOK 485 mD1940) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1940 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1940_gs : HasOrder 1940 :=
  gsCheck_sound 485 mA1940 mB1940 mC1940 mD1940 ((Bool.and_eq_true _ _).mpr ⟨g1940_guard, g1940_upto3⟩)

/-- Negative control: entry 1 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 485 (mA1940 ^^^ 2 ^ 1) mB1940 mC1940 mD1940 = false := by decide +kernel

end T3
end HC
