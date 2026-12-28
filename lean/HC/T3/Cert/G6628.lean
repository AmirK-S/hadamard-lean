/-
Order 6628 = 4 * 1657. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, skew/6628/certificate.json, Apache License 2.0 as stated in
the README of the repository).
The order was known before: his NOVELTY.md says so and gives no name.
His matrix is a skew one; the commit shown for the file is of 6 November 2026.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_6628_gs : HasOrder 6628` (a Hadamard matrix of order 6628 exists). That his matrix is skew is not proved here.
Data: four sign sequences a, b, c, d on Z/1657 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 1657; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
97afa5a2cd082a11d784a2dcf462fe5093e7b34a5af5fcb419ec8012dc7cca2d.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
9aa1ed2f640a96eb45eea574a03258b639e1087ef0a9158ed238c7b6199d65fc.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA6628 : ℕ :=
  2362036881930488774146807031034310719410997898269793202422815339114097111717314813675485159125519368726538678431761083771337940486858850188750159336139258340339781715776366393237652698982586436389045719422826803382919631795922465057010485738966791573480853143081583808644360327784584753436682449573181883391193190415741012223177776875119068504981730166243987053268108588677945121650249762935825538149242786563850120177924154293577747779370561586316895887521773380666124440587792998335616565208615690
/-- Sequence b. -/
def mB6628 : ℕ :=
  1725765063198164126971007319324388577464992478020286233620098249010749481636946408161353170965433932803775938543970012831453562825882482876476294231324697863886253576813259240133863037940296986933886339299981118192105901351945813792074306005949400999012816081303667102014679034231278854577729582436747778039886430296481086490312301156441470481795324252911371223185848028817300775999420718859630102838408372506107476717163400465340871532226516622110973290439753218402498611124338019549508453732977064
/-- Sequence c. -/
def mC6628 : ℕ :=
  4472358086189977068265315904454985131147552440494970143071962848372160246875503276289981745331455357887444523928348284512714978971347256521517937062506849580035170121716909260060285625432397557335155752763519648636800247833776535078038539278900506427588558166684712212073289412126420114084406869421961306952801580257809234969288434490941368068998847232020908212485967642907815146629755800830461730657936122521245118008107811041140619996595423328972368113525835129686690078208917024059135842310492338
/-- Sequence d. -/
def mD6628 : ℕ :=
  5531642232446435246862090126977646443020967872639342323152798554048300163171596379993546373321326985336224009455808599719473964479301209835387856659040523799921032134628398221934220471870052087206727962079012906833822130508991342596195283134753204507004104814203245432863547708510196906158074951698508904190927537682465046882056054894901688286785692244639126147416938971935907389495393779839860411991297057796129855955860485349280412686938087460196038753112831417043601155108734508782280462699168250

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g6628_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 1657 mA6628 (lo + j + 1) + agree 1657 mB6628 (lo + j + 1) + agree 1657 mC6628 (lo + j + 1) + agree 1657 mD6628 (lo + j + 1) == 2 * 1657

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g6628_join {lo len c : ℕ} (h : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 lo = true) (hp : g6628_piece lo len = true) (hc : c = lo + len) :
    lagsOK 1657 mA6628 mB6628 mC6628 mD6628 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g6628_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 1657 mA6628 mB6628 mC6628 mD6628 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g6628_lags0 : g6628_piece 0 20 = true := by decide +kernel
theorem g6628_lags1 : g6628_piece 20 20 = true := by decide +kernel
theorem g6628_lags2 : g6628_piece 40 20 = true := by decide +kernel
theorem g6628_lags3 : g6628_piece 60 20 = true := by decide +kernel
theorem g6628_lags4 : g6628_piece 80 20 = true := by decide +kernel
theorem g6628_lags5 : g6628_piece 100 20 = true := by decide +kernel
theorem g6628_lags6 : g6628_piece 120 20 = true := by decide +kernel
theorem g6628_lags7 : g6628_piece 140 20 = true := by decide +kernel
theorem g6628_lags8 : g6628_piece 160 20 = true := by decide +kernel
theorem g6628_lags9 : g6628_piece 180 20 = true := by decide +kernel
theorem g6628_lags10 : g6628_piece 200 20 = true := by decide +kernel
theorem g6628_lags11 : g6628_piece 220 20 = true := by decide +kernel
theorem g6628_lags12 : g6628_piece 240 20 = true := by decide +kernel
theorem g6628_lags13 : g6628_piece 260 20 = true := by decide +kernel
theorem g6628_lags14 : g6628_piece 280 20 = true := by decide +kernel
theorem g6628_lags15 : g6628_piece 300 20 = true := by decide +kernel
theorem g6628_lags16 : g6628_piece 320 20 = true := by decide +kernel
theorem g6628_lags17 : g6628_piece 340 20 = true := by decide +kernel
theorem g6628_lags18 : g6628_piece 360 20 = true := by decide +kernel
theorem g6628_lags19 : g6628_piece 380 20 = true := by decide +kernel
theorem g6628_lags20 : g6628_piece 400 20 = true := by decide +kernel
theorem g6628_lags21 : g6628_piece 420 20 = true := by decide +kernel
theorem g6628_lags22 : g6628_piece 440 20 = true := by decide +kernel
theorem g6628_lags23 : g6628_piece 460 20 = true := by decide +kernel
theorem g6628_lags24 : g6628_piece 480 20 = true := by decide +kernel
theorem g6628_lags25 : g6628_piece 500 20 = true := by decide +kernel
theorem g6628_lags26 : g6628_piece 520 20 = true := by decide +kernel
theorem g6628_lags27 : g6628_piece 540 20 = true := by decide +kernel
theorem g6628_lags28 : g6628_piece 560 20 = true := by decide +kernel
theorem g6628_lags29 : g6628_piece 580 20 = true := by decide +kernel
theorem g6628_lags30 : g6628_piece 600 20 = true := by decide +kernel
theorem g6628_lags31 : g6628_piece 620 20 = true := by decide +kernel
theorem g6628_lags32 : g6628_piece 640 20 = true := by decide +kernel
theorem g6628_lags33 : g6628_piece 660 20 = true := by decide +kernel
theorem g6628_lags34 : g6628_piece 680 20 = true := by decide +kernel
theorem g6628_lags35 : g6628_piece 700 20 = true := by decide +kernel
theorem g6628_lags36 : g6628_piece 720 20 = true := by decide +kernel
theorem g6628_lags37 : g6628_piece 740 20 = true := by decide +kernel
theorem g6628_lags38 : g6628_piece 760 20 = true := by decide +kernel
theorem g6628_lags39 : g6628_piece 780 20 = true := by decide +kernel
theorem g6628_lags40 : g6628_piece 800 20 = true := by decide +kernel
theorem g6628_lags41 : g6628_piece 820 8 = true := by decide +kernel
theorem g6628_upto0 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 20 = true := g6628_join (lo := 0) rfl g6628_lags0 rfl
theorem g6628_upto1 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 40 = true := g6628_join (lo := 20) g6628_upto0 g6628_lags1 rfl
theorem g6628_upto2 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 60 = true := g6628_join (lo := 40) g6628_upto1 g6628_lags2 rfl
theorem g6628_upto3 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 80 = true := g6628_join (lo := 60) g6628_upto2 g6628_lags3 rfl
theorem g6628_upto4 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 100 = true := g6628_join (lo := 80) g6628_upto3 g6628_lags4 rfl
theorem g6628_upto5 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 120 = true := g6628_join (lo := 100) g6628_upto4 g6628_lags5 rfl
theorem g6628_upto6 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 140 = true := g6628_join (lo := 120) g6628_upto5 g6628_lags6 rfl
theorem g6628_upto7 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 160 = true := g6628_join (lo := 140) g6628_upto6 g6628_lags7 rfl
theorem g6628_upto8 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 180 = true := g6628_join (lo := 160) g6628_upto7 g6628_lags8 rfl
theorem g6628_upto9 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 200 = true := g6628_join (lo := 180) g6628_upto8 g6628_lags9 rfl
theorem g6628_upto10 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 220 = true := g6628_join (lo := 200) g6628_upto9 g6628_lags10 rfl
theorem g6628_upto11 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 240 = true := g6628_join (lo := 220) g6628_upto10 g6628_lags11 rfl
theorem g6628_upto12 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 260 = true := g6628_join (lo := 240) g6628_upto11 g6628_lags12 rfl
theorem g6628_upto13 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 280 = true := g6628_join (lo := 260) g6628_upto12 g6628_lags13 rfl
theorem g6628_upto14 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 300 = true := g6628_join (lo := 280) g6628_upto13 g6628_lags14 rfl
theorem g6628_upto15 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 320 = true := g6628_join (lo := 300) g6628_upto14 g6628_lags15 rfl
theorem g6628_upto16 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 340 = true := g6628_join (lo := 320) g6628_upto15 g6628_lags16 rfl
theorem g6628_upto17 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 360 = true := g6628_join (lo := 340) g6628_upto16 g6628_lags17 rfl
theorem g6628_upto18 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 380 = true := g6628_join (lo := 360) g6628_upto17 g6628_lags18 rfl
theorem g6628_upto19 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 400 = true := g6628_join (lo := 380) g6628_upto18 g6628_lags19 rfl
theorem g6628_upto20 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 420 = true := g6628_join (lo := 400) g6628_upto19 g6628_lags20 rfl
theorem g6628_upto21 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 440 = true := g6628_join (lo := 420) g6628_upto20 g6628_lags21 rfl
theorem g6628_upto22 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 460 = true := g6628_join (lo := 440) g6628_upto21 g6628_lags22 rfl
theorem g6628_upto23 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 480 = true := g6628_join (lo := 460) g6628_upto22 g6628_lags23 rfl
theorem g6628_upto24 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 500 = true := g6628_join (lo := 480) g6628_upto23 g6628_lags24 rfl
theorem g6628_upto25 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 520 = true := g6628_join (lo := 500) g6628_upto24 g6628_lags25 rfl
theorem g6628_upto26 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 540 = true := g6628_join (lo := 520) g6628_upto25 g6628_lags26 rfl
theorem g6628_upto27 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 560 = true := g6628_join (lo := 540) g6628_upto26 g6628_lags27 rfl
theorem g6628_upto28 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 580 = true := g6628_join (lo := 560) g6628_upto27 g6628_lags28 rfl
theorem g6628_upto29 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 600 = true := g6628_join (lo := 580) g6628_upto28 g6628_lags29 rfl
theorem g6628_upto30 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 620 = true := g6628_join (lo := 600) g6628_upto29 g6628_lags30 rfl
theorem g6628_upto31 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 640 = true := g6628_join (lo := 620) g6628_upto30 g6628_lags31 rfl
theorem g6628_upto32 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 660 = true := g6628_join (lo := 640) g6628_upto31 g6628_lags32 rfl
theorem g6628_upto33 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 680 = true := g6628_join (lo := 660) g6628_upto32 g6628_lags33 rfl
theorem g6628_upto34 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 700 = true := g6628_join (lo := 680) g6628_upto33 g6628_lags34 rfl
theorem g6628_upto35 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 720 = true := g6628_join (lo := 700) g6628_upto34 g6628_lags35 rfl
theorem g6628_upto36 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 740 = true := g6628_join (lo := 720) g6628_upto35 g6628_lags36 rfl
theorem g6628_upto37 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 760 = true := g6628_join (lo := 740) g6628_upto36 g6628_lags37 rfl
theorem g6628_upto38 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 780 = true := g6628_join (lo := 760) g6628_upto37 g6628_lags38 rfl
theorem g6628_upto39 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 800 = true := g6628_join (lo := 780) g6628_upto38 g6628_lags39 rfl
theorem g6628_upto40 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 820 = true := g6628_join (lo := 800) g6628_upto39 g6628_lags40 rfl
theorem g6628_upto41 : lagsOK 1657 mA6628 mB6628 mC6628 mD6628 828 = true := g6628_join (lo := 820) g6628_upto40 g6628_lags41 rfl
theorem g6628_guard : ((1657 != 0) && maskOK 1657 mA6628 && maskOK 1657 mB6628 && maskOK 1657 mC6628 && maskOK 1657 mD6628) = true := by decide +kernel

/-- There is a Hadamard matrix of order 6628 (the source's data, Goethals-Seidel array). -/
theorem cert_6628_gs : HasOrder 6628 :=
  gsCheck_sound 1657 mA6628 mB6628 mC6628 mD6628 ((Bool.and_eq_true _ _).mpr ⟨g6628_guard, g6628_upto41⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 1657 (mA6628 ^^^ 2 ^ 3) mB6628 mC6628 mD6628 = false := by decide +kernel

end T3
end HC
