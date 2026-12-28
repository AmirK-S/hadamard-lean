/-
Order 3044 = 4 * 761. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, skew/3044/certificate.json, Apache License 2.0 as stated in
the README of the repository).
The order is classical: his NOVELTY.md says that Seberry (Wallis) listed it in 1971.
His matrix is a skew one; the commit shown for the file is of 2 November 2026.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_3044_gs : HasOrder 3044` (a Hadamard matrix of order 3044 exists). That his matrix is skew is not proved here.
Data: four sign sequences a, b, c, d on Z/761 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 761; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
c24e97fb94f22f4ca957ed771cbc577b7151371ef3a25a1d74be429fc2b73c10.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
751d175eb8a03dc995975e13f6169f485e6f0338f130e8cc4ba55314d6ed2965.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA3044 : ℕ :=
  6886143319793259005973956067680854271338666999125602021311409546042559889798455330894317393008499034845202734762535316852589952010545676827724140529506721316107153498670431495320563199604491439056304921104489009233532515309988588
/-- Sequence b. -/
def mB3044 : ℕ :=
  11666920682994681785845665764197267292982461543571467205271507969229723498673336299044173767113239611826882761215801476836869330308913123891461237171945409657804517619078335963088055236001217094886350826653759042695137515153960552
/-- Sequence c. -/
def mC3044 : ℕ :=
  7333258257669041616437388270569863047747662352747735623993497191980993503516308046902757361243917492309381317165917923269540594991506898562475872972584681954569029583419152531869508977349766830404360985991781191495976022443319982
/-- Sequence d. -/
def mD3044 : ℕ :=
  6933053150351133374888740119980527757239433997942732117351738473401067643218808722178550693197202029135529629149880469861725669909355891473911734784314176974693240933345503622335383664084138274563723407572343501641489011625777524

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g3044_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 761 mA3044 (lo + j + 1) + agree 761 mB3044 (lo + j + 1) + agree 761 mC3044 (lo + j + 1) + agree 761 mD3044 (lo + j + 1) == 2 * 761

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g3044_join {lo len c : ℕ} (h : lagsOK 761 mA3044 mB3044 mC3044 mD3044 lo = true) (hp : g3044_piece lo len = true) (hc : c = lo + len) :
    lagsOK 761 mA3044 mB3044 mC3044 mD3044 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g3044_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 761 mA3044 mB3044 mC3044 mD3044 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g3044_lags0 : g3044_piece 0 44 = true := by decide +kernel
theorem g3044_lags1 : g3044_piece 44 44 = true := by decide +kernel
theorem g3044_lags2 : g3044_piece 88 44 = true := by decide +kernel
theorem g3044_lags3 : g3044_piece 132 44 = true := by decide +kernel
theorem g3044_lags4 : g3044_piece 176 44 = true := by decide +kernel
theorem g3044_lags5 : g3044_piece 220 44 = true := by decide +kernel
theorem g3044_lags6 : g3044_piece 264 44 = true := by decide +kernel
theorem g3044_lags7 : g3044_piece 308 44 = true := by decide +kernel
theorem g3044_lags8 : g3044_piece 352 28 = true := by decide +kernel
theorem g3044_upto0 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 44 = true := g3044_join (lo := 0) rfl g3044_lags0 rfl
theorem g3044_upto1 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 88 = true := g3044_join (lo := 44) g3044_upto0 g3044_lags1 rfl
theorem g3044_upto2 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 132 = true := g3044_join (lo := 88) g3044_upto1 g3044_lags2 rfl
theorem g3044_upto3 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 176 = true := g3044_join (lo := 132) g3044_upto2 g3044_lags3 rfl
theorem g3044_upto4 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 220 = true := g3044_join (lo := 176) g3044_upto3 g3044_lags4 rfl
theorem g3044_upto5 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 264 = true := g3044_join (lo := 220) g3044_upto4 g3044_lags5 rfl
theorem g3044_upto6 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 308 = true := g3044_join (lo := 264) g3044_upto5 g3044_lags6 rfl
theorem g3044_upto7 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 352 = true := g3044_join (lo := 308) g3044_upto6 g3044_lags7 rfl
theorem g3044_upto8 : lagsOK 761 mA3044 mB3044 mC3044 mD3044 380 = true := g3044_join (lo := 352) g3044_upto7 g3044_lags8 rfl
theorem g3044_guard : ((761 != 0) && maskOK 761 mA3044 && maskOK 761 mB3044 && maskOK 761 mC3044 && maskOK 761 mD3044) = true := by decide +kernel

/-- There is a Hadamard matrix of order 3044 (the source's data, Goethals-Seidel array). -/
theorem cert_3044_gs : HasOrder 3044 :=
  gsCheck_sound 761 mA3044 mB3044 mC3044 mD3044 ((Bool.and_eq_true _ _).mpr ⟨g3044_guard, g3044_upto8⟩)

/-- Negative control: entry 4 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 761 (mA3044 ^^^ 2 ^ 4) mB3044 mC3044 mD3044 = false := by decide +kernel

end T3
end HC
