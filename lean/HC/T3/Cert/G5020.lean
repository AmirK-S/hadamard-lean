/-
Order 5020 = 4 * 1255. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/5020/certificate.json, Apache License 2.0 as stated in
the README of the repository).
His README dates it 13 October 2026. His README marks this order "Concurrent" and he claims no priority for it.
The other work: the survey of Egan, Kotsireas, London
and Ó Catháin (arXiv:2610.27175, 19 October 2026). Its version 3, Table 6, p. 20, credits its authors and Kumar.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_5020_gs : HasOrder 5020` (a Hadamard matrix of order 5020 exists).
Data: four sign sequences a, b, c, d on Z/1255 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 1255; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
22f12fbc4afdad1c951f1f03854d4ecda8fc243c9bc24813f4d17ef8766a3dda.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
71d4cb944767f77cf49fae68b9d164bd722eb36786df41a642d7c8a97428e8f7.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA5020 : ℕ :=
  188110555106492986571273202601454277151902613366286055974160800969847632869905364872623378324879269196457657520551556148107386393236967821792154287579797070616818665026300277861462831435811974164108314648206203761993869441560064309786534503386140399207187552827551824305820670106578891006862531200215131482471239939205864773855553051122614448833484323952476777312378015028116940
/-- Sequence b. -/
def mB5020 : ℕ :=
  447260526107118671491361010540555187834638910730712864718653471783970399547649637215958844172494508796090137474372229320818241738557465434579040018626236393366848237448623690466669925431387777965282936157403201762620365695882956224642348251294139269519836071664727225269754629603283981098563037791248867038425296071661814045873309789764680563200958837393172385702393976858506377
/-- Sequence c. -/
def mC5020 : ℕ :=
  30090648418666869139783550204351467962750272190171415548279068680925671235805514710062267006528947325374310425333325823816618415639625330515267781968090313654495964437632299700688655042619846278752072464842471075716255745892078605732073853321930093486799708227803116494150148387033690860627761123037605576198073260356071656047992847376825124542645820894457147830624142499999606
/-- Sequence d. -/
def mD5020 : ℕ :=
  441580098395816779296459509052059313312917867406559912002613044728111822876385959556349679758958202744842034661187233318256006139354663446349224684483432099786494909403957442995997156114230220614095962408662462460093104992265725408134431355410855357078361768241013807925294103311557976466782573527383928337672367778308223807545604939410585558480646709591975512347680996537508499

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g5020_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 1255 mA5020 (lo + j + 1) + agree 1255 mB5020 (lo + j + 1) + agree 1255 mC5020 (lo + j + 1) + agree 1255 mD5020 (lo + j + 1) == 2 * 1255

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g5020_join {lo len c : ℕ} (h : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 lo = true) (hp : g5020_piece lo len = true) (hc : c = lo + len) :
    lagsOK 1255 mA5020 mB5020 mC5020 mD5020 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g5020_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 1255 mA5020 mB5020 mC5020 mD5020 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g5020_lags0 : g5020_piece 0 26 = true := by decide +kernel
theorem g5020_lags1 : g5020_piece 26 26 = true := by decide +kernel
theorem g5020_lags2 : g5020_piece 52 26 = true := by decide +kernel
theorem g5020_lags3 : g5020_piece 78 26 = true := by decide +kernel
theorem g5020_lags4 : g5020_piece 104 26 = true := by decide +kernel
theorem g5020_lags5 : g5020_piece 130 26 = true := by decide +kernel
theorem g5020_lags6 : g5020_piece 156 26 = true := by decide +kernel
theorem g5020_lags7 : g5020_piece 182 26 = true := by decide +kernel
theorem g5020_lags8 : g5020_piece 208 26 = true := by decide +kernel
theorem g5020_lags9 : g5020_piece 234 26 = true := by decide +kernel
theorem g5020_lags10 : g5020_piece 260 26 = true := by decide +kernel
theorem g5020_lags11 : g5020_piece 286 26 = true := by decide +kernel
theorem g5020_lags12 : g5020_piece 312 26 = true := by decide +kernel
theorem g5020_lags13 : g5020_piece 338 26 = true := by decide +kernel
theorem g5020_lags14 : g5020_piece 364 26 = true := by decide +kernel
theorem g5020_lags15 : g5020_piece 390 26 = true := by decide +kernel
theorem g5020_lags16 : g5020_piece 416 26 = true := by decide +kernel
theorem g5020_lags17 : g5020_piece 442 26 = true := by decide +kernel
theorem g5020_lags18 : g5020_piece 468 26 = true := by decide +kernel
theorem g5020_lags19 : g5020_piece 494 26 = true := by decide +kernel
theorem g5020_lags20 : g5020_piece 520 26 = true := by decide +kernel
theorem g5020_lags21 : g5020_piece 546 26 = true := by decide +kernel
theorem g5020_lags22 : g5020_piece 572 26 = true := by decide +kernel
theorem g5020_lags23 : g5020_piece 598 26 = true := by decide +kernel
theorem g5020_lags24 : g5020_piece 624 3 = true := by decide +kernel
theorem g5020_upto0 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 26 = true := g5020_join (lo := 0) rfl g5020_lags0 rfl
theorem g5020_upto1 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 52 = true := g5020_join (lo := 26) g5020_upto0 g5020_lags1 rfl
theorem g5020_upto2 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 78 = true := g5020_join (lo := 52) g5020_upto1 g5020_lags2 rfl
theorem g5020_upto3 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 104 = true := g5020_join (lo := 78) g5020_upto2 g5020_lags3 rfl
theorem g5020_upto4 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 130 = true := g5020_join (lo := 104) g5020_upto3 g5020_lags4 rfl
theorem g5020_upto5 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 156 = true := g5020_join (lo := 130) g5020_upto4 g5020_lags5 rfl
theorem g5020_upto6 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 182 = true := g5020_join (lo := 156) g5020_upto5 g5020_lags6 rfl
theorem g5020_upto7 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 208 = true := g5020_join (lo := 182) g5020_upto6 g5020_lags7 rfl
theorem g5020_upto8 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 234 = true := g5020_join (lo := 208) g5020_upto7 g5020_lags8 rfl
theorem g5020_upto9 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 260 = true := g5020_join (lo := 234) g5020_upto8 g5020_lags9 rfl
theorem g5020_upto10 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 286 = true := g5020_join (lo := 260) g5020_upto9 g5020_lags10 rfl
theorem g5020_upto11 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 312 = true := g5020_join (lo := 286) g5020_upto10 g5020_lags11 rfl
theorem g5020_upto12 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 338 = true := g5020_join (lo := 312) g5020_upto11 g5020_lags12 rfl
theorem g5020_upto13 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 364 = true := g5020_join (lo := 338) g5020_upto12 g5020_lags13 rfl
theorem g5020_upto14 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 390 = true := g5020_join (lo := 364) g5020_upto13 g5020_lags14 rfl
theorem g5020_upto15 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 416 = true := g5020_join (lo := 390) g5020_upto14 g5020_lags15 rfl
theorem g5020_upto16 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 442 = true := g5020_join (lo := 416) g5020_upto15 g5020_lags16 rfl
theorem g5020_upto17 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 468 = true := g5020_join (lo := 442) g5020_upto16 g5020_lags17 rfl
theorem g5020_upto18 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 494 = true := g5020_join (lo := 468) g5020_upto17 g5020_lags18 rfl
theorem g5020_upto19 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 520 = true := g5020_join (lo := 494) g5020_upto18 g5020_lags19 rfl
theorem g5020_upto20 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 546 = true := g5020_join (lo := 520) g5020_upto19 g5020_lags20 rfl
theorem g5020_upto21 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 572 = true := g5020_join (lo := 546) g5020_upto20 g5020_lags21 rfl
theorem g5020_upto22 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 598 = true := g5020_join (lo := 572) g5020_upto21 g5020_lags22 rfl
theorem g5020_upto23 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 624 = true := g5020_join (lo := 598) g5020_upto22 g5020_lags23 rfl
theorem g5020_upto24 : lagsOK 1255 mA5020 mB5020 mC5020 mD5020 627 = true := g5020_join (lo := 624) g5020_upto23 g5020_lags24 rfl
theorem g5020_guard : ((1255 != 0) && maskOK 1255 mA5020 && maskOK 1255 mB5020 && maskOK 1255 mC5020 && maskOK 1255 mD5020) = true := by decide +kernel

/-- There is a Hadamard matrix of order 5020 (the source's data, Goethals-Seidel array). -/
theorem cert_5020_gs : HasOrder 5020 :=
  gsCheck_sound 1255 mA5020 mB5020 mC5020 mD5020 ((Bool.and_eq_true _ _).mpr ⟨g5020_guard, g5020_upto24⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 1255 (mA5020 ^^^ 2 ^ 0) mB5020 mC5020 mD5020 = false := by decide +kernel

end T3
end HC
