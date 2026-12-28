/-
Order 5932 = 4 * 1483. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/5932/certificate.json, Apache License 2.0 as stated in
the README of the repository).
His README dates it 11 October 2026. His README marks this order "Concurrent" and he claims no priority for it.
The other work: the survey of Egan, Kotsireas, London
and Ó Catháin (arXiv:2610.27175, 19 October 2026). Its version 3, Table 6, p. 20, credits its authors and Kumar.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_5932_gs : HasOrder 5932` (a Hadamard matrix of order 5932 exists).
Data: four sign sequences a, b, c, d on Z/1483 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 1483; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
c1fc63a5dd77e59289f94043b6136f88dd3ec2d32be6b1967933e352c75d5bb3.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
a30eaf309bf1c842f9da0b12f020a497e409f7807f03c4b3a043322cf291f940.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA5932 : ℕ :=
  170175523732817080090231148207381259950803510269150741026308557578614178251539431574172534189828654920955380737888432191964427030400580738178586694922187403611561885011598923347165017494258320954360440430029951905927362325262439821433943392198356836803305843444444528680626176928355698180493252332748519325835500845372304399206426525968405893229312946323423324067330176616959851201350162742235436767600690552017477649058748364605685153071513684420
/-- Sequence b. -/
def mB5932 : ℕ :=
  92344143720065177097307200227432575680039604815291124485775922038626826471788525510819706614809452572046031488328828533461710006891267796547984910713662765034669991074170575713871437216146452361477995402568423741507605762580123041557137358532833787860289276041281360277265750371280171019195042542539192295844930883259251019611015129423254873209684395014537163472817651092827384674309379797675596639290000466462542328286074937962615008392157565808
/-- Sequence c. -/
def mC5932 : ℕ :=
  10903814700843552340789524408828447160081535673532506962333371884102750336409842317928878153332603915899103022288985178909814326348241236100317982252428690224616151315278300381564214846817661801295889075140026204278547340585163649044631303426866821331916057304490302580217751406351052206571029354479817083082730214871689401130277663749126823333639224049391327453923657417754838315531050870242020641396128591626437980108475399442873497683667073432
/-- Sequence d. -/
def mD5932 : ℕ :=
  224496441197679746757927421593897180396445497634926523265630321035931003779580454410079482335125840735413789727921957973909839736339096530727323069987177718368602896037976218453649458610996431371359790896013299271485402731795879204828335597841833618762584148116799304797099916520558299740820427471394034909050755909653878965522296361597438952733897593721586982539956485341042071954391085340536984915322706040145793093132068101030378523539209063406

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g5932_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 1483 mA5932 (lo + j + 1) + agree 1483 mB5932 (lo + j + 1) + agree 1483 mC5932 (lo + j + 1) + agree 1483 mD5932 (lo + j + 1) == 2 * 1483

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g5932_join {lo len c : ℕ} (h : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 lo = true) (hp : g5932_piece lo len = true) (hc : c = lo + len) :
    lagsOK 1483 mA5932 mB5932 mC5932 mD5932 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g5932_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 1483 mA5932 mB5932 mC5932 mD5932 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g5932_lags0 : g5932_piece 0 22 = true := by decide +kernel
theorem g5932_lags1 : g5932_piece 22 22 = true := by decide +kernel
theorem g5932_lags2 : g5932_piece 44 22 = true := by decide +kernel
theorem g5932_lags3 : g5932_piece 66 22 = true := by decide +kernel
theorem g5932_lags4 : g5932_piece 88 22 = true := by decide +kernel
theorem g5932_lags5 : g5932_piece 110 22 = true := by decide +kernel
theorem g5932_lags6 : g5932_piece 132 22 = true := by decide +kernel
theorem g5932_lags7 : g5932_piece 154 22 = true := by decide +kernel
theorem g5932_lags8 : g5932_piece 176 22 = true := by decide +kernel
theorem g5932_lags9 : g5932_piece 198 22 = true := by decide +kernel
theorem g5932_lags10 : g5932_piece 220 22 = true := by decide +kernel
theorem g5932_lags11 : g5932_piece 242 22 = true := by decide +kernel
theorem g5932_lags12 : g5932_piece 264 22 = true := by decide +kernel
theorem g5932_lags13 : g5932_piece 286 22 = true := by decide +kernel
theorem g5932_lags14 : g5932_piece 308 22 = true := by decide +kernel
theorem g5932_lags15 : g5932_piece 330 22 = true := by decide +kernel
theorem g5932_lags16 : g5932_piece 352 22 = true := by decide +kernel
theorem g5932_lags17 : g5932_piece 374 22 = true := by decide +kernel
theorem g5932_lags18 : g5932_piece 396 22 = true := by decide +kernel
theorem g5932_lags19 : g5932_piece 418 22 = true := by decide +kernel
theorem g5932_lags20 : g5932_piece 440 22 = true := by decide +kernel
theorem g5932_lags21 : g5932_piece 462 22 = true := by decide +kernel
theorem g5932_lags22 : g5932_piece 484 22 = true := by decide +kernel
theorem g5932_lags23 : g5932_piece 506 22 = true := by decide +kernel
theorem g5932_lags24 : g5932_piece 528 22 = true := by decide +kernel
theorem g5932_lags25 : g5932_piece 550 22 = true := by decide +kernel
theorem g5932_lags26 : g5932_piece 572 22 = true := by decide +kernel
theorem g5932_lags27 : g5932_piece 594 22 = true := by decide +kernel
theorem g5932_lags28 : g5932_piece 616 22 = true := by decide +kernel
theorem g5932_lags29 : g5932_piece 638 22 = true := by decide +kernel
theorem g5932_lags30 : g5932_piece 660 22 = true := by decide +kernel
theorem g5932_lags31 : g5932_piece 682 22 = true := by decide +kernel
theorem g5932_lags32 : g5932_piece 704 22 = true := by decide +kernel
theorem g5932_lags33 : g5932_piece 726 15 = true := by decide +kernel
theorem g5932_upto0 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 22 = true := g5932_join (lo := 0) rfl g5932_lags0 rfl
theorem g5932_upto1 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 44 = true := g5932_join (lo := 22) g5932_upto0 g5932_lags1 rfl
theorem g5932_upto2 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 66 = true := g5932_join (lo := 44) g5932_upto1 g5932_lags2 rfl
theorem g5932_upto3 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 88 = true := g5932_join (lo := 66) g5932_upto2 g5932_lags3 rfl
theorem g5932_upto4 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 110 = true := g5932_join (lo := 88) g5932_upto3 g5932_lags4 rfl
theorem g5932_upto5 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 132 = true := g5932_join (lo := 110) g5932_upto4 g5932_lags5 rfl
theorem g5932_upto6 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 154 = true := g5932_join (lo := 132) g5932_upto5 g5932_lags6 rfl
theorem g5932_upto7 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 176 = true := g5932_join (lo := 154) g5932_upto6 g5932_lags7 rfl
theorem g5932_upto8 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 198 = true := g5932_join (lo := 176) g5932_upto7 g5932_lags8 rfl
theorem g5932_upto9 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 220 = true := g5932_join (lo := 198) g5932_upto8 g5932_lags9 rfl
theorem g5932_upto10 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 242 = true := g5932_join (lo := 220) g5932_upto9 g5932_lags10 rfl
theorem g5932_upto11 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 264 = true := g5932_join (lo := 242) g5932_upto10 g5932_lags11 rfl
theorem g5932_upto12 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 286 = true := g5932_join (lo := 264) g5932_upto11 g5932_lags12 rfl
theorem g5932_upto13 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 308 = true := g5932_join (lo := 286) g5932_upto12 g5932_lags13 rfl
theorem g5932_upto14 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 330 = true := g5932_join (lo := 308) g5932_upto13 g5932_lags14 rfl
theorem g5932_upto15 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 352 = true := g5932_join (lo := 330) g5932_upto14 g5932_lags15 rfl
theorem g5932_upto16 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 374 = true := g5932_join (lo := 352) g5932_upto15 g5932_lags16 rfl
theorem g5932_upto17 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 396 = true := g5932_join (lo := 374) g5932_upto16 g5932_lags17 rfl
theorem g5932_upto18 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 418 = true := g5932_join (lo := 396) g5932_upto17 g5932_lags18 rfl
theorem g5932_upto19 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 440 = true := g5932_join (lo := 418) g5932_upto18 g5932_lags19 rfl
theorem g5932_upto20 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 462 = true := g5932_join (lo := 440) g5932_upto19 g5932_lags20 rfl
theorem g5932_upto21 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 484 = true := g5932_join (lo := 462) g5932_upto20 g5932_lags21 rfl
theorem g5932_upto22 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 506 = true := g5932_join (lo := 484) g5932_upto21 g5932_lags22 rfl
theorem g5932_upto23 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 528 = true := g5932_join (lo := 506) g5932_upto22 g5932_lags23 rfl
theorem g5932_upto24 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 550 = true := g5932_join (lo := 528) g5932_upto23 g5932_lags24 rfl
theorem g5932_upto25 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 572 = true := g5932_join (lo := 550) g5932_upto24 g5932_lags25 rfl
theorem g5932_upto26 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 594 = true := g5932_join (lo := 572) g5932_upto25 g5932_lags26 rfl
theorem g5932_upto27 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 616 = true := g5932_join (lo := 594) g5932_upto26 g5932_lags27 rfl
theorem g5932_upto28 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 638 = true := g5932_join (lo := 616) g5932_upto27 g5932_lags28 rfl
theorem g5932_upto29 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 660 = true := g5932_join (lo := 638) g5932_upto28 g5932_lags29 rfl
theorem g5932_upto30 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 682 = true := g5932_join (lo := 660) g5932_upto29 g5932_lags30 rfl
theorem g5932_upto31 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 704 = true := g5932_join (lo := 682) g5932_upto30 g5932_lags31 rfl
theorem g5932_upto32 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 726 = true := g5932_join (lo := 704) g5932_upto31 g5932_lags32 rfl
theorem g5932_upto33 : lagsOK 1483 mA5932 mB5932 mC5932 mD5932 741 = true := g5932_join (lo := 726) g5932_upto32 g5932_lags33 rfl
theorem g5932_guard : ((1483 != 0) && maskOK 1483 mA5932 && maskOK 1483 mB5932 && maskOK 1483 mC5932 && maskOK 1483 mD5932) = true := by decide +kernel

/-- There is a Hadamard matrix of order 5932 (the source's data, Goethals-Seidel array). -/
theorem cert_5932_gs : HasOrder 5932 :=
  gsCheck_sound 1483 mA5932 mB5932 mC5932 mD5932 ((Bool.and_eq_true _ _).mpr ⟨g5932_guard, g5932_upto33⟩)

/-- Negative control: entry 2 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 1483 (mA5932 ^^^ 2 ^ 2) mB5932 mC5932 mD5932 = false := by decide +kernel

end T3
end HC
