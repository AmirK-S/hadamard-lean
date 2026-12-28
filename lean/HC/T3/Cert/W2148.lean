/-
Order 2148 = 4 * 534 + 12. The four sequences are K. Kumar's (github.com/vatskishan03/Hadamard, folder
hadamard/2148, October 2026, Apache License 2.0). The survey arXiv:2610.27175v3 (Table 6, p. 20) and
hexagon:2611.00637v1 (p. 19) credit him with this order. The strings were typed from
his public file sequences.txt.
The border (12 columns of F, 12 rows of E) is NOT his: his printed frames were not matched to our layout, so we
made another one by a small search of ours. That a border exists for each pattern of coset sums with m = 3 and an
even kernel is in his notes (file NOTES.md of the folder "search", section 18), found there by computer.
The four autocorrelations sum to -12 at the non-zero multiples of 3 and to 0 at the other shifts. This is the case
W of HC/BorderedGen.lean with m = 3 and a kernel of even size 178.
The theorem used is `HC.BorderedGen.full_hasOrder`, a port of known mathematics, through the checker of
HC/T3/WCheck.lean (credits there). The order was known before this file. Nothing here is ours except the check and that small
border.
The papers and pages named above were not opened again for this file.

Theorem `HC.T3.cert_2148_w : HasOrder 2148` (a Hadamard matrix of order 2148 exists).
Data: four sign sequences a, b, c, d on Z/534 as masks (bit x set iff entry x is -1), in the order of the source;
the columns of F and the rows of E as masks of 12 bits (bit 3*I + x set iff entry (I, x) is -1).
Conventions: his string on Z3 x Z178 has the entry at (u, v) in place 178 u + v; t in Z/534 goes to (t mod 3, t mod
178); - is -1.
A script of ours built the matrix of the library's theorem from these numbers and compared all pairs of rows. Its
text form (one + or - per entry, one row per line) has sha256
4891e75b846944da35338d604c90160c87bb69d29a29f3a336c67f5385782ae7.
This is a script's result, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.WCheck

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def wmA2148 : ℕ :=
  4555684167968943568349808490523082970770186427561143316320920120325819245883164050544181584697865246911405074413712795835251059783355303749607385591167080952954
/-- Sequence b. -/
def wmB2148 : ℕ :=
  50006913909288227677727922182256403101274903268562953831827928372974579388388754202083471470142506686253859335050091225335554267781038790135626425445298024114722
/-- Sequence c. -/
def wmC2148 : ℕ :=
  10990080948963190270524739989500056919738004494239758170790657901095023908853856011393531469199413417883136697417852029272938082591019073545020935689968809846564
/-- Sequence d. -/
def wmD2148 : ℕ :=
  33005328224827328040904817427302538314448703992672085495796938717148575690830258211637611902873553143183754966185513933790567898707870533821348135639654256901583
/-- Columns of the left border. -/
def wF2148 : List ℕ := [3852, 898, 1492, 2254, 2327, 2640, 1607, 4059, 1050, 669, 3201, 329]
/-- Rows of the top border. -/
def wE2148 : List ℕ := [3520, 1568, 2712, 84, 2348, 2044, 434, 842, 3194, 2790, 3862, 1166]

theorem w2148_lags0 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 1 62 = true := by decide +kernel
theorem w2148_lags1 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 63 62 = true := by decide +kernel
theorem w2148_lags2 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 125 62 = true := by decide +kernel
theorem w2148_lags3 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 187 62 = true := by decide +kernel
theorem w2148_lags4 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 249 19 = true := by decide +kernel
theorem w2148_upto1 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 1 124 = true := lagsW_join w2148_lags0 w2148_lags1 rfl rfl
theorem w2148_upto2 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 1 186 = true := lagsW_join w2148_upto1 w2148_lags2 rfl rfl
theorem w2148_upto3 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 1 248 = true := lagsW_join w2148_upto2 w2148_lags3 rfl rfl
theorem w2148_upto4 : lagsW 534 3 wmA2148 wmB2148 wmC2148 wmD2148 1 267 = true := lagsW_join w2148_upto3 w2148_lags4 rfl rfl
theorem w2148_small : wSmall 534 3 wmA2148 wmB2148 wmC2148 wmD2148 wF2148 wE2148 = true := by decide +kernel

/-- There is a Hadamard matrix of order 2148 (the source's sequences, a border of width 12). -/
theorem cert_2148_w : HasOrder 2148 :=
  wCheck_sound 534 3 wmA2148 wmB2148 wmC2148 wmD2148 wF2148 wE2148 (wCheck_intro w2148_small w2148_upto4)

/-- Negative control: entry 4 of the sequence `a` flipped; lag 1 already fails and the checker rejects it. -/
example : lagW 534 3 (wmA2148 ^^^ 2 ^ 4) wmB2148 wmC2148 wmD2148 1 = false ∧
    wCheck 534 3 (wmA2148 ^^^ 2 ^ 4) wmB2148 wmC2148 wmD2148 wF2148 wE2148 = false := by decide +kernel

/-- Negative control: one sign of the left border flipped; the small part of the checker rejects it. -/
example : wSmall 534 3 wmA2148 wmB2148 wmC2148 wmD2148 [3853, 898, 1492, 2254, 2327, 2640, 1607, 4059, 1050, 669, 3201, 329] wE2148 = false := by decide +kernel

end T3
end HC
