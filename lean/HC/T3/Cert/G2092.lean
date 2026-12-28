/-
Order 2092 = 4 * 523. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/2092/certificate.json, Apache License 2.0 as stated in
the README of the repository).
His README dates it 11 October 2026.
T. Cooley's repository has a matrix of order 2092, commit of 14 October 2026. Kumar's README marks this order "Concurrent".
The survey arXiv:2610.27175v3, Table 6, p. 20, credits Kumar and Cooley.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_2092_gs : HasOrder 2092` (a Hadamard matrix of order 2092 exists).
Data: four sign sequences a, b, c, d on Z/523 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 523; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
e0d961b15d93cb72ec846095eef1fd1917537dbdd1bac2d2bd7bab36a2a38fd6.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
33466cc80ff769c4682a30121fb736f0cc6075fbe6fcbf5b8f694e475e404655.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA2092 : ℕ :=
  25116333339484255283683739569139383766410439358220279652704702909829174086180697990799833129379263057469988774187115765556770239780596102497521152299705159720
/-- Sequence b. -/
def mB2092 : ℕ :=
  17472023300043383164251074490124265732066333272973900388539673492020705669175654323494048076668487079474956375828598793260268553796176077934420829375017751376
/-- Sequence c. -/
def mC2092 : ℕ :=
  1122521762213793921322400761722898755125555273166252628779400140766588005109724112723250561219961286315275533841427855435890092418629987653536617068042139852
/-- Sequence d. -/
def mD2092 : ℕ :=
  21280038644740808691943549993132830028701571557896238281495502499976928475102400329026044192396097832917281050339873133409235713507380304974081826208446067328

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g2092_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 523 mA2092 (lo + j + 1) + agree 523 mB2092 (lo + j + 1) + agree 523 mC2092 (lo + j + 1) + agree 523 mD2092 (lo + j + 1) == 2 * 523

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g2092_join {lo len c : ℕ} (h : lagsOK 523 mA2092 mB2092 mC2092 mD2092 lo = true) (hp : g2092_piece lo len = true) (hc : c = lo + len) :
    lagsOK 523 mA2092 mB2092 mC2092 mD2092 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g2092_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 523 mA2092 mB2092 mC2092 mD2092 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g2092_lags0 : g2092_piece 0 64 = true := by decide +kernel
theorem g2092_lags1 : g2092_piece 64 64 = true := by decide +kernel
theorem g2092_lags2 : g2092_piece 128 64 = true := by decide +kernel
theorem g2092_lags3 : g2092_piece 192 64 = true := by decide +kernel
theorem g2092_lags4 : g2092_piece 256 5 = true := by decide +kernel
theorem g2092_upto0 : lagsOK 523 mA2092 mB2092 mC2092 mD2092 64 = true := g2092_join (lo := 0) rfl g2092_lags0 rfl
theorem g2092_upto1 : lagsOK 523 mA2092 mB2092 mC2092 mD2092 128 = true := g2092_join (lo := 64) g2092_upto0 g2092_lags1 rfl
theorem g2092_upto2 : lagsOK 523 mA2092 mB2092 mC2092 mD2092 192 = true := g2092_join (lo := 128) g2092_upto1 g2092_lags2 rfl
theorem g2092_upto3 : lagsOK 523 mA2092 mB2092 mC2092 mD2092 256 = true := g2092_join (lo := 192) g2092_upto2 g2092_lags3 rfl
theorem g2092_upto4 : lagsOK 523 mA2092 mB2092 mC2092 mD2092 261 = true := g2092_join (lo := 256) g2092_upto3 g2092_lags4 rfl
theorem g2092_guard : ((523 != 0) && maskOK 523 mA2092 && maskOK 523 mB2092 && maskOK 523 mC2092 && maskOK 523 mD2092) = true := by decide +kernel

/-- There is a Hadamard matrix of order 2092 (the source's data, Goethals-Seidel array). -/
theorem cert_2092_gs : HasOrder 2092 :=
  gsCheck_sound 523 mA2092 mB2092 mC2092 mD2092 ((Bool.and_eq_true _ _).mpr ⟨g2092_guard, g2092_upto4⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 523 (mA2092 ^^^ 2 ^ 3) mB2092 mC2092 mD2092 = false := by decide +kernel

end T3
end HC
