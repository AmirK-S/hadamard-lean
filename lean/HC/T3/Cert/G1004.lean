/-
Order 1004 = 4 * 251. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, skew/1004/certificate.json, Apache License 2.0 as stated in
the README of the repository).
The order was settled before this matrix: Djokovic, Golubitsky and Kotsireas, arXiv:1301.3671, abstract, 2013.
His matrix is a skew one; the commit shown for the file is of 2 November 2026.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_1004_gs : HasOrder 1004` (a Hadamard matrix of order 1004 exists). That his matrix is skew is not proved here.
Data: four sign sequences a, b, c, d on Z/251 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 251; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
19436800c2b3b9be69226dbb3e2d14d9f2a5cece0359ef30af2aa754a16370a9.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
e4a7651a62ea59e1968a178fa5c72cff13ac8417e76d13899e5ea99130092edb.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1004 : ℕ :=
  980841963289099760117707917989875854385982037078632413407484287068694360762
/-- Sequence b. -/
def mB1004 : ℕ :=
  2046468245825051347322166498332149897986375010129229915503396908838124495575
/-- Sequence c. -/
def mC1004 : ℕ :=
  3174608621429969978505476328576804440355070689986520617574209957052242888715
/-- Sequence d. -/
def mD1004 : ℕ :=
  495023167076655704591738118678269459821129938870106651568258360442711049405

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1004_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 251 mA1004 (lo + j + 1) + agree 251 mB1004 (lo + j + 1) + agree 251 mC1004 (lo + j + 1) + agree 251 mD1004 (lo + j + 1) == 2 * 251

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1004_join {lo len c : ℕ} (h : lagsOK 251 mA1004 mB1004 mC1004 mD1004 lo = true) (hp : g1004_piece lo len = true) (hc : c = lo + len) :
    lagsOK 251 mA1004 mB1004 mC1004 mD1004 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1004_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 251 mA1004 mB1004 mC1004 mD1004 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1004_lags0 : g1004_piece 0 125 = true := by decide +kernel
theorem g1004_upto0 : lagsOK 251 mA1004 mB1004 mC1004 mD1004 125 = true := g1004_join (lo := 0) rfl g1004_lags0 rfl
theorem g1004_guard : ((251 != 0) && maskOK 251 mA1004 && maskOK 251 mB1004 && maskOK 251 mC1004 && maskOK 251 mD1004) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1004 (the source's data, Goethals-Seidel array). -/
theorem cert_1004_gs : HasOrder 1004 :=
  gsCheck_sound 251 mA1004 mB1004 mC1004 mD1004 ((Bool.and_eq_true _ _).mpr ⟨g1004_guard, g1004_upto0⟩)

/-- Negative control: entry 1 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 251 (mA1004 ^^^ 2 ^ 1) mB1004 mC1004 mD1004 = false := by decide +kernel

end T3
end HC
