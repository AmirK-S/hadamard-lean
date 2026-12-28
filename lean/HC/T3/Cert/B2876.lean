/-
Order 2876 = 4 * 714 + 4 * (6 - 1). The matrix is Robert John Hanson's (Zenodo record 25078556, 11 December 2026, CC-BY-4.0; paper dated
10 December 2026, appendices A and B).
The numbers were typed from the author's public page (the paper of that record).
The theorem used is a port of Theorem 5 of Hasani, Nellore, Ward, hexagon:2611.00637v1 (HC/Bordered.lean,
`HC.Bordered.frame_cyclic`), through the checker of HC/T3/BorderCheck.lean.
The theorem is known: the order is in Hanson's paper cited above. Nothing here is ours except the check.

Theorem `HC.T3.cert_2876_bordered : HasOrder 2876` (a Hadamard matrix of order 2876 exists).
Data: four sign sequences X, Y, Z, W on Z/714 as masks (bit x set iff entry x is -1), 20 columns of the left border and
20 rows of the top border on 4 blocks of Z/6 (bit 6*I + x set iff entry (I, x) is -1).
Conventions: the author's group Z2 x Z3 x Z7 x Z17 is read as Z/714 by t -> (t mod 2, t mod 3, t mod 7, t mod 17). His
subgroup is the set of multiples of 6. He numbers the coset of (a, b, c, d) by 3a + b, we use t mod 6, so the entries of E
are permuted inside each block. The left border is his F = -(1/20) Mbar E^T K; it is not printed, we computed it by his
formula. The corner is computed by the checker; it is his K (a script's comparison).
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
545f41c2585cd3d1d46d8c9dd419220d5a3dbee4ecb62969f2aa308fd8a16975.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
80085484315433ba8d3ec5f913254d9ba803d5ee74c20e292b7f0c533dc5b7d2.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.BorderCheck

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA2876 : ℕ :=
  67720138079312826957271108267544458949582346403258339902734372024960268613553927890104317616203819122089313824022247245169226743615597112140477675545937066075618264254625983541052802747452876357352818639587135397834
/-- Sequence b. -/
def mB2876 : ℕ :=
  19768162244951229838828489790206188443847057490451980745583407129378913867879849097691294722008760972040931540157640866376670862287519418075235841056994144974338769429837626767025227231808338894027719750285204359521
/-- Sequence c. -/
def mC2876 : ℕ :=
  75371003894969827898427899407714574474763038538358094714564378240551555981987690344954562875560514046514413868825784797481337259169792464886197275957152184444423634083700165504072182486629108722396951796871142324249
/-- Sequence d. -/
def mD2876 : ℕ :=
  52572199161697254570792451582540412253554286732326379940101558613080107427963223924503342826597631337283466824191855873063954239852680075846909629349790490696105531150933358830098109147898731939458414143240354771886
/-- Columns of the left border. -/
def dL2876 : List ℕ := [
  10919028, 3462054, 10118964, 13846758, 6875500, 11592922, 14759596, 14834458, 3750514, 12952406,
  7046578, 5012630, 5935836, 3615132, 3098190, 10067214, 5623352, 9261560, 5649770, 9349802]
/-- Rows of the top border. -/
def eL2876 : List ℕ := [
  7546484, 9265894, 5798324, 13339942, 9854508, 5062170, 6656940, 13845402, 14735986, 2003798,
  10892722, 3525782, 3099000, 10065144, 11614542, 6968526, 12903772, 11184796, 3729194, 5679338]

theorem b2876_small : borderSmall 714 6 mA2876 mB2876 mC2876 mD2876 dL2876 eL2876 = true := by decide +kernel

theorem b2876_lags0 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 46 = true := by decide +kernel
theorem b2876_lags1 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 47 46 = true := by decide +kernel
theorem b2876_lags2 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 93 46 = true := by decide +kernel
theorem b2876_lags3 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 139 46 = true := by decide +kernel
theorem b2876_lags4 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 185 46 = true := by decide +kernel
theorem b2876_lags5 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 231 46 = true := by decide +kernel
theorem b2876_lags6 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 277 46 = true := by decide +kernel
theorem b2876_lags7 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 323 35 = true := by decide +kernel
theorem b2876_upto1 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 92 = true := lagsB_join b2876_lags0 b2876_lags1 rfl rfl
theorem b2876_upto2 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 138 = true := lagsB_join b2876_upto1 b2876_lags2 rfl rfl
theorem b2876_upto3 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 184 = true := lagsB_join b2876_upto2 b2876_lags3 rfl rfl
theorem b2876_upto4 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 230 = true := lagsB_join b2876_upto3 b2876_lags4 rfl rfl
theorem b2876_upto5 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 276 = true := lagsB_join b2876_upto4 b2876_lags5 rfl rfl
theorem b2876_upto6 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 322 = true := lagsB_join b2876_upto5 b2876_lags6 rfl rfl
theorem b2876_upto7 : lagsB 714 6 mA2876 mB2876 mC2876 mD2876 1 357 = true := lagsB_join b2876_upto6 b2876_lags7 rfl rfl

/-- There is a Hadamard matrix of order 2876 (R. J. Hanson's data, bordered theorem). -/
theorem cert_2876_bordered : HasOrder 2876 :=
  borderCheck_sound 714 6 mA2876 mB2876 mC2876 mD2876 dL2876 eL2876 (borderCheck_intro b2876_small b2876_upto7)

/-- Negative control: entry 3 of the sequence `a` flipped; the lag loop rejects it at lag 1. -/
example : lagsB 714 6 (mA2876 ^^^ 2 ^ 3) mB2876 mC2876 mD2876 1 1 = false := by decide +kernel

end T3
end HC
