/-
Order 1892 = 4 * 473, n = 11 * 43. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(6,5) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and a
Williamson set of order 43 (known; whose it is was not settled here, see below), recomputed by a tiny search.
They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the Goethals-Seidel
array. Order 1892 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 11, from base sequences BS(6,5)): D. Z. Djokovic, Classification of base sequences
BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 5, item 1, printed code `016 ; 640`; the code is the one used for
order 836 (PDF p. 15). It was read again on the ar5iv page on 28 Dec 2026. Licence of the
paper: arXiv non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 43: found by our own tiny exact search, meet in the middle on symmetric circulants
constant on the orbits of <-1, 6> mod 43. Source for their existence: order 172 is credited to J. Williamson
(1944), with an automorphism of order 3, by Baumert, Golomb and Hall (Bull. AMS 68, 1962), as seen in a search
result, not opened; Bright, Kotsireas, Ganesh (arXiv:1804.01172) credit a set of order 43 to Holzmann, Kharaghani,
Tayfeh-Rezaie (2008). The two were not reconciled.
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/473 read as x -> (x mod 11, x mod 43). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1892_gs : HasOrder 1892` (a Hadamard matrix of order 1892 exists).
Data: four sign sequences a, b, c, d on Z/473 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
930d457bc0dbc646834f02a900fcd7e5e41e26d0a610d1f50fd6107d195f64e8.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1892 : ℕ :=
  19901449100638338716845664397906706628740668984692908237914963387480959185444131861032400973033508386175680165803134046935991611867141489847976
/-- Sequence b. -/
def mB1892 : ℕ :=
  7175124106694758553133824148120031306160731150999066291505848099722012347097163769757349183491970808092075238422828117258548711479872780572655
/-- Sequence c. -/
def mC1892 : ℕ :=
  20799699740037414687039559648345746293210869413432765531940685938557299260349653879052485362920340406950737651706829995201806578932280243740931
/-- Sequence d. -/
def mD1892 : ℕ :=
  6277839072232796254381339820391937926614896543871500114996828688643596687361924742858955721962388377730260889363732816261377294931962764597317

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1892_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 473 mA1892 (lo + j + 1) + agree 473 mB1892 (lo + j + 1) + agree 473 mC1892 (lo + j + 1) + agree 473 mD1892 (lo + j + 1) == 2 * 473

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1892_join {lo len c : ℕ} (h : lagsOK 473 mA1892 mB1892 mC1892 mD1892 lo = true) (hp : g1892_piece lo len = true) (hc : c = lo + len) :
    lagsOK 473 mA1892 mB1892 mC1892 mD1892 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1892_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 473 mA1892 mB1892 mC1892 mD1892 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1892_lags0 : g1892_piece 0 70 = true := by decide +kernel
theorem g1892_lags1 : g1892_piece 70 70 = true := by decide +kernel
theorem g1892_lags2 : g1892_piece 140 70 = true := by decide +kernel
theorem g1892_lags3 : g1892_piece 210 26 = true := by decide +kernel
theorem g1892_upto0 : lagsOK 473 mA1892 mB1892 mC1892 mD1892 70 = true := g1892_join (lo := 0) rfl g1892_lags0 rfl
theorem g1892_upto1 : lagsOK 473 mA1892 mB1892 mC1892 mD1892 140 = true := g1892_join (lo := 70) g1892_upto0 g1892_lags1 rfl
theorem g1892_upto2 : lagsOK 473 mA1892 mB1892 mC1892 mD1892 210 = true := g1892_join (lo := 140) g1892_upto1 g1892_lags2 rfl
theorem g1892_upto3 : lagsOK 473 mA1892 mB1892 mC1892 mD1892 236 = true := g1892_join (lo := 210) g1892_upto2 g1892_lags3 rfl
theorem g1892_guard : ((473 != 0) && maskOK 473 mA1892 && maskOK 473 mB1892 && maskOK 473 mC1892 && maskOK 473 mD1892) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1892 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1892_gs : HasOrder 1892 :=
  gsCheck_sound 473 mA1892 mB1892 mC1892 mD1892 ((Bool.and_eq_true _ _).mpr ⟨g1892_guard, g1892_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 473 (mA1892 ^^^ 2 ^ 3) mB1892 mC1892 mD1892 = false := by decide +kernel

end T3
end HC
