/-
Order 3532 = 4 * 883. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/3532/certificate.json, Apache License 2.0 as stated in
the README of the repository).
The order was settled before this matrix: his page labels it "Known", and his page and T. Cooley's give Djokovic,
arXiv:1008.2043 (2010). We did not find the date of his matrix.
T. Cooley's repository also has a matrix of order 3532, 16 October 2026.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_3532_gs : HasOrder 3532` (a Hadamard matrix of order 3532 exists).
Data: four sign sequences a, b, c, d on Z/883 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 883; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
4aaa448f1887a559d57760343dc60617bd61b06580b2a756a39f671395e3d213.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
01a1b20a5c432463fa7b7b63a8294cdf03f75aa4bba2e16fac814bdb044845de.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA3532 : ℕ :=
  36432295499813528680693934547827291553590247408338848681793819917423846563501705924943801977821150123045743410212704532179424661057430532660375013001238978129408148897153543543972598426981321404269447715749215316575638794845154198311432009927979882224426939328713144
/-- Sequence b. -/
def mB3532 : ℕ :=
  59550394441314510351452776304462979940794442584477971736231759742600902251141845241414248311046493153389185859678870378470140483270450554265115719595897779797369377864236990543366116781781468123269219880837503888196628296744047360501213798413055337053267480961089960
/-- Sequence c. -/
def mC3532 : ℕ :=
  48217534527385780504978099681114505357235756407392228161205915032418040211467908950429827320021456462968897544968609834532038930413059651337989681748844229213079340694979225709531780537935401477005846794470211279196553302581950479054554881645778136882566005979963438
/-- Sequence d. -/
def mD3532 : ℕ :=
  27313646414814091496712840734803944526652536677613630413238698331520779469149972076854864909030970011587804418500295277343724865980728735074601750142942396676944760353118572784844301188535486930299449992115402870052022517062285443252994681535968799842316986043633644

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g3532_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 883 mA3532 (lo + j + 1) + agree 883 mB3532 (lo + j + 1) + agree 883 mC3532 (lo + j + 1) + agree 883 mD3532 (lo + j + 1) == 2 * 883

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g3532_join {lo len c : ℕ} (h : lagsOK 883 mA3532 mB3532 mC3532 mD3532 lo = true) (hp : g3532_piece lo len = true) (hc : c = lo + len) :
    lagsOK 883 mA3532 mB3532 mC3532 mD3532 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g3532_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 883 mA3532 mB3532 mC3532 mD3532 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g3532_lags0 : g3532_piece 0 37 = true := by decide +kernel
theorem g3532_lags1 : g3532_piece 37 37 = true := by decide +kernel
theorem g3532_lags2 : g3532_piece 74 37 = true := by decide +kernel
theorem g3532_lags3 : g3532_piece 111 37 = true := by decide +kernel
theorem g3532_lags4 : g3532_piece 148 37 = true := by decide +kernel
theorem g3532_lags5 : g3532_piece 185 37 = true := by decide +kernel
theorem g3532_lags6 : g3532_piece 222 37 = true := by decide +kernel
theorem g3532_lags7 : g3532_piece 259 37 = true := by decide +kernel
theorem g3532_lags8 : g3532_piece 296 37 = true := by decide +kernel
theorem g3532_lags9 : g3532_piece 333 37 = true := by decide +kernel
theorem g3532_lags10 : g3532_piece 370 37 = true := by decide +kernel
theorem g3532_lags11 : g3532_piece 407 34 = true := by decide +kernel
theorem g3532_upto0 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 37 = true := g3532_join (lo := 0) rfl g3532_lags0 rfl
theorem g3532_upto1 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 74 = true := g3532_join (lo := 37) g3532_upto0 g3532_lags1 rfl
theorem g3532_upto2 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 111 = true := g3532_join (lo := 74) g3532_upto1 g3532_lags2 rfl
theorem g3532_upto3 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 148 = true := g3532_join (lo := 111) g3532_upto2 g3532_lags3 rfl
theorem g3532_upto4 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 185 = true := g3532_join (lo := 148) g3532_upto3 g3532_lags4 rfl
theorem g3532_upto5 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 222 = true := g3532_join (lo := 185) g3532_upto4 g3532_lags5 rfl
theorem g3532_upto6 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 259 = true := g3532_join (lo := 222) g3532_upto5 g3532_lags6 rfl
theorem g3532_upto7 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 296 = true := g3532_join (lo := 259) g3532_upto6 g3532_lags7 rfl
theorem g3532_upto8 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 333 = true := g3532_join (lo := 296) g3532_upto7 g3532_lags8 rfl
theorem g3532_upto9 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 370 = true := g3532_join (lo := 333) g3532_upto8 g3532_lags9 rfl
theorem g3532_upto10 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 407 = true := g3532_join (lo := 370) g3532_upto9 g3532_lags10 rfl
theorem g3532_upto11 : lagsOK 883 mA3532 mB3532 mC3532 mD3532 441 = true := g3532_join (lo := 407) g3532_upto10 g3532_lags11 rfl
theorem g3532_guard : ((883 != 0) && maskOK 883 mA3532 && maskOK 883 mB3532 && maskOK 883 mC3532 && maskOK 883 mD3532) = true := by decide +kernel

/-- There is a Hadamard matrix of order 3532 (the source's data, Goethals-Seidel array). -/
theorem cert_3532_gs : HasOrder 3532 :=
  gsCheck_sound 883 mA3532 mB3532 mC3532 mD3532 ((Bool.and_eq_true _ _).mpr ⟨g3532_guard, g3532_upto11⟩)

/-- Negative control: entry 1 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 883 (mA3532 ^^^ 2 ^ 1) mB3532 mC3532 mD3532 = false := by decide +kernel

end T3
end HC
