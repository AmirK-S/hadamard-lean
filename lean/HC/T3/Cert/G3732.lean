/-
Order 3732 = 4 * 933. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/3732/certificate.json, Apache License 2.0 as stated in
the README of the repository).
His README dates it 13 October 2026. His README marks this order "Concurrent" and he claims no priority for it.
The other work: T. Cooley's repository (14 October 2026) and the survey of Egan, Kotsireas, London
and Ó Catháin (arXiv:2610.27175, 19 October 2026). Its version 3, Table 6, p. 20, credits its authors, Kumar and Cooley.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_3732_gs : HasOrder 3732` (a Hadamard matrix of order 3732 exists). His page calls his matrix skew; that is not proved here.
Data: four sign sequences a, b, c, d on Z/933 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 933; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
7d7e8753019d161121f53896e6a027f3d0603f403f4479c6feba5e587853edf5.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
fd0bf96e4fe3064d96326a339f7983344983f8bf08c55c8c888a10bc41142c2c.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA3732 : ℕ :=
  47251069374166438311414796289542447596143773359485833601174832334343486256477035697994392195936642365407336603349482329753368442716381904046618423259604208739885477357967890658173109031626257885578704691660180598912234267408032177820836306658350202406441085844857003679318678031668
/-- Sequence b. -/
def mB3732 : ℕ :=
  17336741377827098458900723232068957846581728181323693519878002359764715788970563324714120728551132604834846226128005301187539406996359844445625971917883680480614228668166288589876306895065159936885928139831281159179888576285350911453248971586618433579403626359702684059980696822195
/-- Sequence c. -/
def mC3732 : ℕ :=
  8335126762106319603875096818415342889263331721174297314282243688577493197615916854777443440192544491633868493994766367563889280890894149175621890273149442302800305205593517026428329136538066969967899972903170378738772994064469420260498624901551597262478345114020081015162674427834
/-- Sequence d. -/
def mD3732 : ℕ :=
  3882849626717450497976726792700153221059986983241543238569854405112964945558796155592588683063564711715471760707400228668185585230663985529523493693329829156396826198303556163731022094648038265621418968675060514438784542639814140219324263647255486438240736701279684443141718926478

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g3732_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 933 mA3732 (lo + j + 1) + agree 933 mB3732 (lo + j + 1) + agree 933 mC3732 (lo + j + 1) + agree 933 mD3732 (lo + j + 1) == 2 * 933

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g3732_join {lo len c : ℕ} (h : lagsOK 933 mA3732 mB3732 mC3732 mD3732 lo = true) (hp : g3732_piece lo len = true) (hc : c = lo + len) :
    lagsOK 933 mA3732 mB3732 mC3732 mD3732 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g3732_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 933 mA3732 mB3732 mC3732 mD3732 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g3732_lags0 : g3732_piece 0 35 = true := by decide +kernel
theorem g3732_lags1 : g3732_piece 35 35 = true := by decide +kernel
theorem g3732_lags2 : g3732_piece 70 35 = true := by decide +kernel
theorem g3732_lags3 : g3732_piece 105 35 = true := by decide +kernel
theorem g3732_lags4 : g3732_piece 140 35 = true := by decide +kernel
theorem g3732_lags5 : g3732_piece 175 35 = true := by decide +kernel
theorem g3732_lags6 : g3732_piece 210 35 = true := by decide +kernel
theorem g3732_lags7 : g3732_piece 245 35 = true := by decide +kernel
theorem g3732_lags8 : g3732_piece 280 35 = true := by decide +kernel
theorem g3732_lags9 : g3732_piece 315 35 = true := by decide +kernel
theorem g3732_lags10 : g3732_piece 350 35 = true := by decide +kernel
theorem g3732_lags11 : g3732_piece 385 35 = true := by decide +kernel
theorem g3732_lags12 : g3732_piece 420 35 = true := by decide +kernel
theorem g3732_lags13 : g3732_piece 455 11 = true := by decide +kernel
theorem g3732_upto0 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 35 = true := g3732_join (lo := 0) rfl g3732_lags0 rfl
theorem g3732_upto1 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 70 = true := g3732_join (lo := 35) g3732_upto0 g3732_lags1 rfl
theorem g3732_upto2 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 105 = true := g3732_join (lo := 70) g3732_upto1 g3732_lags2 rfl
theorem g3732_upto3 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 140 = true := g3732_join (lo := 105) g3732_upto2 g3732_lags3 rfl
theorem g3732_upto4 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 175 = true := g3732_join (lo := 140) g3732_upto3 g3732_lags4 rfl
theorem g3732_upto5 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 210 = true := g3732_join (lo := 175) g3732_upto4 g3732_lags5 rfl
theorem g3732_upto6 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 245 = true := g3732_join (lo := 210) g3732_upto5 g3732_lags6 rfl
theorem g3732_upto7 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 280 = true := g3732_join (lo := 245) g3732_upto6 g3732_lags7 rfl
theorem g3732_upto8 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 315 = true := g3732_join (lo := 280) g3732_upto7 g3732_lags8 rfl
theorem g3732_upto9 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 350 = true := g3732_join (lo := 315) g3732_upto8 g3732_lags9 rfl
theorem g3732_upto10 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 385 = true := g3732_join (lo := 350) g3732_upto9 g3732_lags10 rfl
theorem g3732_upto11 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 420 = true := g3732_join (lo := 385) g3732_upto10 g3732_lags11 rfl
theorem g3732_upto12 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 455 = true := g3732_join (lo := 420) g3732_upto11 g3732_lags12 rfl
theorem g3732_upto13 : lagsOK 933 mA3732 mB3732 mC3732 mD3732 466 = true := g3732_join (lo := 455) g3732_upto12 g3732_lags13 rfl
theorem g3732_guard : ((933 != 0) && maskOK 933 mA3732 && maskOK 933 mB3732 && maskOK 933 mC3732 && maskOK 933 mD3732) = true := by decide +kernel

/-- There is a Hadamard matrix of order 3732 (the source's data, Goethals-Seidel array). -/
theorem cert_3732_gs : HasOrder 3732 :=
  gsCheck_sound 933 mA3732 mB3732 mC3732 mD3732 ((Bool.and_eq_true _ _).mpr ⟨g3732_guard, g3732_upto13⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 933 (mA3732 ^^^ 2 ^ 3) mB3732 mC3732 mD3732 = false := by decide +kernel

end T3
end HC
