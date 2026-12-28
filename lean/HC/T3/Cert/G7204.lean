/-
Order 7204 = 4 * 1801. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, skew/7204/certificate.json, Apache License 2.0 as stated in
the README of the repository).
The order was known before: his NOVELTY.md says so and gives no name.
His matrix is a skew one; the commit shown for the file is of 6 November 2026.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_7204_gs : HasOrder 7204` (a Hadamard matrix of order 7204 exists). That his matrix is skew is not proved here.
Data: four sign sequences a, b, c, d on Z/1801 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 1801; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
dc3930a3a4034ac2141917c3843609ad547ecbba56db5b02c689982894414b3c.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
e73658c79c88839461fb178131b716fa85a21e090e2ed8d635e36c4959a19094.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA7204 : ℕ :=
  141697424474564561472476633365703292831385290215358086607271694644540241236524130647894837305339277210442593421625765075236344757471145332254914513796560027540232966898297885457352910060436113960743908745040453873805569768036672085979100696001196405847220895971794279377454506025348938710496103866565501194385980643213405248280767673004452447405363842867844346731716596179133999527900883071232826452712640103290994196317718093142464164758644367240201561613677989134587055207405644220449058561522682695238182543368901288202198690858409069168768
/-- Sequence b. -/
def mB7204 : ℕ :=
  6098293317161879476368343167748589966736363907363808039592906435477015872797041703634675812989738935199210948186484053523227809671534790543551954943033354772051796115247414455578375265474593617389658477384570414205702575100454053077996570924258413195428762148475370237114676192531762892682404382637770868975908552837149888737258902394265606259077483147868219226979557314899733469948186756477092303516350663507536742666960675025641835230008960888704372773534133321554032850911620761467129049865928186434750942205780860006691629750994658584225
/-- Sequence c. -/
def mC7204 : ℕ :=
  298193324029823507116973092014077037975064786130528854784575999071821023888086543586913461521923060988015848858932808507044098630987175216150309358004050050134531508407118115996513811864096419071789013689122670167341031084938274679966424547930041019520978042993968574228042087576901547004989236373683426122269238448921852806590574557728151139521231947430073027690495359974104017931938425042908786179784753651179415372541733344904774178277336978263548714080744469173034099387706930520641502439023935613016309382502730939276664478180037479863
/-- Sequence d. -/
def mD7204 : ℕ :=
  6009965581407485607207001777609222873774888854268059153276597089733774789417695594377072722658253541602856642066334856495563351316426869920359166989009784646954943576396936159904937336984666620361360764062534595753527280692014799456752793720930245389364795267859058874643621696324517000439431068911857550644359502531149604546036200440324819344964755645631860418801569685218580649147341672446845312533118875680268936951480343129166565536619006907899548779513638037274190852210630454764827564976592349251887000149009936695368138782747751500417

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g7204_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 1801 mA7204 (lo + j + 1) + agree 1801 mB7204 (lo + j + 1) + agree 1801 mC7204 (lo + j + 1) + agree 1801 mD7204 (lo + j + 1) == 2 * 1801

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g7204_join {lo len c : ℕ} (h : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 lo = true) (hp : g7204_piece lo len = true) (hc : c = lo + len) :
    lagsOK 1801 mA7204 mB7204 mC7204 mD7204 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g7204_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 1801 mA7204 mB7204 mC7204 mD7204 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g7204_lags0 : g7204_piece 0 18 = true := by decide +kernel
theorem g7204_lags1 : g7204_piece 18 18 = true := by decide +kernel
theorem g7204_lags2 : g7204_piece 36 18 = true := by decide +kernel
theorem g7204_lags3 : g7204_piece 54 18 = true := by decide +kernel
theorem g7204_lags4 : g7204_piece 72 18 = true := by decide +kernel
theorem g7204_lags5 : g7204_piece 90 18 = true := by decide +kernel
theorem g7204_lags6 : g7204_piece 108 18 = true := by decide +kernel
theorem g7204_lags7 : g7204_piece 126 18 = true := by decide +kernel
theorem g7204_lags8 : g7204_piece 144 18 = true := by decide +kernel
theorem g7204_lags9 : g7204_piece 162 18 = true := by decide +kernel
theorem g7204_lags10 : g7204_piece 180 18 = true := by decide +kernel
theorem g7204_lags11 : g7204_piece 198 18 = true := by decide +kernel
theorem g7204_lags12 : g7204_piece 216 18 = true := by decide +kernel
theorem g7204_lags13 : g7204_piece 234 18 = true := by decide +kernel
theorem g7204_lags14 : g7204_piece 252 18 = true := by decide +kernel
theorem g7204_lags15 : g7204_piece 270 18 = true := by decide +kernel
theorem g7204_lags16 : g7204_piece 288 18 = true := by decide +kernel
theorem g7204_lags17 : g7204_piece 306 18 = true := by decide +kernel
theorem g7204_lags18 : g7204_piece 324 18 = true := by decide +kernel
theorem g7204_lags19 : g7204_piece 342 18 = true := by decide +kernel
theorem g7204_lags20 : g7204_piece 360 18 = true := by decide +kernel
theorem g7204_lags21 : g7204_piece 378 18 = true := by decide +kernel
theorem g7204_lags22 : g7204_piece 396 18 = true := by decide +kernel
theorem g7204_lags23 : g7204_piece 414 18 = true := by decide +kernel
theorem g7204_lags24 : g7204_piece 432 18 = true := by decide +kernel
theorem g7204_lags25 : g7204_piece 450 18 = true := by decide +kernel
theorem g7204_lags26 : g7204_piece 468 18 = true := by decide +kernel
theorem g7204_lags27 : g7204_piece 486 18 = true := by decide +kernel
theorem g7204_lags28 : g7204_piece 504 18 = true := by decide +kernel
theorem g7204_lags29 : g7204_piece 522 18 = true := by decide +kernel
theorem g7204_lags30 : g7204_piece 540 18 = true := by decide +kernel
theorem g7204_lags31 : g7204_piece 558 18 = true := by decide +kernel
theorem g7204_lags32 : g7204_piece 576 18 = true := by decide +kernel
theorem g7204_lags33 : g7204_piece 594 18 = true := by decide +kernel
theorem g7204_lags34 : g7204_piece 612 18 = true := by decide +kernel
theorem g7204_lags35 : g7204_piece 630 18 = true := by decide +kernel
theorem g7204_lags36 : g7204_piece 648 18 = true := by decide +kernel
theorem g7204_lags37 : g7204_piece 666 18 = true := by decide +kernel
theorem g7204_lags38 : g7204_piece 684 18 = true := by decide +kernel
theorem g7204_lags39 : g7204_piece 702 18 = true := by decide +kernel
theorem g7204_lags40 : g7204_piece 720 18 = true := by decide +kernel
theorem g7204_lags41 : g7204_piece 738 18 = true := by decide +kernel
theorem g7204_lags42 : g7204_piece 756 18 = true := by decide +kernel
theorem g7204_lags43 : g7204_piece 774 18 = true := by decide +kernel
theorem g7204_lags44 : g7204_piece 792 18 = true := by decide +kernel
theorem g7204_lags45 : g7204_piece 810 18 = true := by decide +kernel
theorem g7204_lags46 : g7204_piece 828 18 = true := by decide +kernel
theorem g7204_lags47 : g7204_piece 846 18 = true := by decide +kernel
theorem g7204_lags48 : g7204_piece 864 18 = true := by decide +kernel
theorem g7204_lags49 : g7204_piece 882 18 = true := by decide +kernel
theorem g7204_upto0 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 18 = true := g7204_join (lo := 0) rfl g7204_lags0 rfl
theorem g7204_upto1 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 36 = true := g7204_join (lo := 18) g7204_upto0 g7204_lags1 rfl
theorem g7204_upto2 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 54 = true := g7204_join (lo := 36) g7204_upto1 g7204_lags2 rfl
theorem g7204_upto3 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 72 = true := g7204_join (lo := 54) g7204_upto2 g7204_lags3 rfl
theorem g7204_upto4 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 90 = true := g7204_join (lo := 72) g7204_upto3 g7204_lags4 rfl
theorem g7204_upto5 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 108 = true := g7204_join (lo := 90) g7204_upto4 g7204_lags5 rfl
theorem g7204_upto6 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 126 = true := g7204_join (lo := 108) g7204_upto5 g7204_lags6 rfl
theorem g7204_upto7 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 144 = true := g7204_join (lo := 126) g7204_upto6 g7204_lags7 rfl
theorem g7204_upto8 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 162 = true := g7204_join (lo := 144) g7204_upto7 g7204_lags8 rfl
theorem g7204_upto9 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 180 = true := g7204_join (lo := 162) g7204_upto8 g7204_lags9 rfl
theorem g7204_upto10 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 198 = true := g7204_join (lo := 180) g7204_upto9 g7204_lags10 rfl
theorem g7204_upto11 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 216 = true := g7204_join (lo := 198) g7204_upto10 g7204_lags11 rfl
theorem g7204_upto12 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 234 = true := g7204_join (lo := 216) g7204_upto11 g7204_lags12 rfl
theorem g7204_upto13 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 252 = true := g7204_join (lo := 234) g7204_upto12 g7204_lags13 rfl
theorem g7204_upto14 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 270 = true := g7204_join (lo := 252) g7204_upto13 g7204_lags14 rfl
theorem g7204_upto15 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 288 = true := g7204_join (lo := 270) g7204_upto14 g7204_lags15 rfl
theorem g7204_upto16 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 306 = true := g7204_join (lo := 288) g7204_upto15 g7204_lags16 rfl
theorem g7204_upto17 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 324 = true := g7204_join (lo := 306) g7204_upto16 g7204_lags17 rfl
theorem g7204_upto18 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 342 = true := g7204_join (lo := 324) g7204_upto17 g7204_lags18 rfl
theorem g7204_upto19 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 360 = true := g7204_join (lo := 342) g7204_upto18 g7204_lags19 rfl
theorem g7204_upto20 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 378 = true := g7204_join (lo := 360) g7204_upto19 g7204_lags20 rfl
theorem g7204_upto21 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 396 = true := g7204_join (lo := 378) g7204_upto20 g7204_lags21 rfl
theorem g7204_upto22 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 414 = true := g7204_join (lo := 396) g7204_upto21 g7204_lags22 rfl
theorem g7204_upto23 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 432 = true := g7204_join (lo := 414) g7204_upto22 g7204_lags23 rfl
theorem g7204_upto24 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 450 = true := g7204_join (lo := 432) g7204_upto23 g7204_lags24 rfl
theorem g7204_upto25 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 468 = true := g7204_join (lo := 450) g7204_upto24 g7204_lags25 rfl
theorem g7204_upto26 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 486 = true := g7204_join (lo := 468) g7204_upto25 g7204_lags26 rfl
theorem g7204_upto27 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 504 = true := g7204_join (lo := 486) g7204_upto26 g7204_lags27 rfl
theorem g7204_upto28 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 522 = true := g7204_join (lo := 504) g7204_upto27 g7204_lags28 rfl
theorem g7204_upto29 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 540 = true := g7204_join (lo := 522) g7204_upto28 g7204_lags29 rfl
theorem g7204_upto30 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 558 = true := g7204_join (lo := 540) g7204_upto29 g7204_lags30 rfl
theorem g7204_upto31 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 576 = true := g7204_join (lo := 558) g7204_upto30 g7204_lags31 rfl
theorem g7204_upto32 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 594 = true := g7204_join (lo := 576) g7204_upto31 g7204_lags32 rfl
theorem g7204_upto33 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 612 = true := g7204_join (lo := 594) g7204_upto32 g7204_lags33 rfl
theorem g7204_upto34 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 630 = true := g7204_join (lo := 612) g7204_upto33 g7204_lags34 rfl
theorem g7204_upto35 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 648 = true := g7204_join (lo := 630) g7204_upto34 g7204_lags35 rfl
theorem g7204_upto36 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 666 = true := g7204_join (lo := 648) g7204_upto35 g7204_lags36 rfl
theorem g7204_upto37 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 684 = true := g7204_join (lo := 666) g7204_upto36 g7204_lags37 rfl
theorem g7204_upto38 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 702 = true := g7204_join (lo := 684) g7204_upto37 g7204_lags38 rfl
theorem g7204_upto39 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 720 = true := g7204_join (lo := 702) g7204_upto38 g7204_lags39 rfl
theorem g7204_upto40 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 738 = true := g7204_join (lo := 720) g7204_upto39 g7204_lags40 rfl
theorem g7204_upto41 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 756 = true := g7204_join (lo := 738) g7204_upto40 g7204_lags41 rfl
theorem g7204_upto42 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 774 = true := g7204_join (lo := 756) g7204_upto41 g7204_lags42 rfl
theorem g7204_upto43 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 792 = true := g7204_join (lo := 774) g7204_upto42 g7204_lags43 rfl
theorem g7204_upto44 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 810 = true := g7204_join (lo := 792) g7204_upto43 g7204_lags44 rfl
theorem g7204_upto45 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 828 = true := g7204_join (lo := 810) g7204_upto44 g7204_lags45 rfl
theorem g7204_upto46 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 846 = true := g7204_join (lo := 828) g7204_upto45 g7204_lags46 rfl
theorem g7204_upto47 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 864 = true := g7204_join (lo := 846) g7204_upto46 g7204_lags47 rfl
theorem g7204_upto48 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 882 = true := g7204_join (lo := 864) g7204_upto47 g7204_lags48 rfl
theorem g7204_upto49 : lagsOK 1801 mA7204 mB7204 mC7204 mD7204 900 = true := g7204_join (lo := 882) g7204_upto48 g7204_lags49 rfl
theorem g7204_guard : ((1801 != 0) && maskOK 1801 mA7204 && maskOK 1801 mB7204 && maskOK 1801 mC7204 && maskOK 1801 mD7204) = true := by decide +kernel

/-- There is a Hadamard matrix of order 7204 (the source's data, Goethals-Seidel array). -/
theorem cert_7204_gs : HasOrder 7204 :=
  gsCheck_sound 1801 mA7204 mB7204 mC7204 mD7204 ((Bool.and_eq_true _ _).mpr ⟨g7204_guard, g7204_upto49⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 1801 (mA7204 ^^^ 2 ^ 3) mB7204 mC7204 mD7204 = false := by decide +kernel

end T3
end HC
