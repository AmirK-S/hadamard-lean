/-
Order 3452 = 4 * 858 + 4 * (6 - 1), second route. The matrix is D. H. Silver's (Zenodo record 25674816 v1.0.1,
27 December 2026, MIT licence). Copyright (c) 2026 David H. Silver. The licence notice is in CREDITS.md.
The data below come from the numbers of his certificate, read on his public pages and typed.
The theorem used is a port of Theorem 5 of Hasani, Nellore, Ward, hexagon:2611.00637v1 (HC/Bordered.lean,
`HC.Bordered.frame_cyclic`), through the checker of HC/T3/BorderCheck.lean.
Nothing here is ours except the check. This is a second route, next to the direct check of the rows in
HC/T3/Cert/F3452.lean.

Theorem `HC.T3.cert_3452_bordered : HasOrder 3452` (a Hadamard matrix of order 3452 exists).
Data: four sign sequences on Z/858 as masks (bit x set iff entry x is -1), 20 columns of the left border and 20 rows of
the top border on 4 blocks of Z/6 (bit 6*I + x set iff entry (I, x) is -1). The corner is computed by the checker.
This file was written by a script of ours from the typed numbers. The same script builds from them the bordered matrix of
`HC.Bordered.frame_isHadamard`. The text form of that matrix (one + or - per entry, a line feed after each row) has sha256
45d381ae315ef710c76819a8b53c83008f6bc9cd8b04371a08017710606424bd,
the same as that of the rows of F3452.lean. This comparison is a script, not a theorem. The rows of F3452.lean come from
the same typed numbers: two proofs, one source of data. Checked with `decide +kernel` (no native_decide), the lag loop in pieces.
-/
import HC.T3.BorderCheck

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA3452 : ℕ :=
  433314519159410411655576196086749578366671902888702964966328531194777699321568636296299098174069174741589983537943186568609260497559675005911361350187728089017301128858222720376312279224626284271049008509697869033561687487353789511328820767550179469019692227
/-- Sequence b. -/
def mB3452 : ℕ :=
  714937562840116858994266908070833974003080328682707086176680477670453251857327746124236413132559334915750633265870305025486435310878624889298307684420334142490355736187189630767828282935852988298512513271536200994466965451935574921925087189187133294938161654
/-- Sequence c. -/
def mC3452 : ℕ :=
  840776920856723032083637626459168845282885396912745526148811099443086206689641819974943867774420826465898699335810305009956110371889039394032092184016307252734251613527822120821937792178387295963707707210960089756615724794785050845690113433772378152998925731
/-- Sequence d. -/
def mD3452 : ℕ :=
  403144194552700724131131884184151498521986722593998921396017001173517882012019401297872983693550490389288238869208796220442683556325660972204415784105725403789729155279593239610399102290496828824467019679135822019401010842448496125423674636972602431365448475
/-- Columns of the left border. -/
def dL3452 : List ℕ := [
  7372337, 7573006, 2038883, 1895516, 5551526, 11115700, 3725707, 13016345, 2963226, 6662355,
  3058469, 6642028, 3576568, 10802759, 3622293, 10906794, 5097129, 6960333, 5134998, 6997362]
/-- Rows of the top border. -/
def eL3452 : List ℕ := [
  7541646, 2064867, 2067996, 7543921, 5552742, 11113332, 3037861, 6735212, 3498744, 10954311,
  3724875, 13013721, 5060393, 6924493, 3454357, 10853546, 5067990, 6989490, 3029338, 6671123]

theorem b3452_small : borderSmall 858 6 mA3452 mB3452 mC3452 mD3452 dL3452 eL3452 = true := by decide +kernel

theorem b3452_lags0 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 39 = true := by decide +kernel
theorem b3452_lags1 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 40 39 = true := by decide +kernel
theorem b3452_lags2 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 79 39 = true := by decide +kernel
theorem b3452_lags3 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 118 39 = true := by decide +kernel
theorem b3452_lags4 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 157 39 = true := by decide +kernel
theorem b3452_lags5 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 196 39 = true := by decide +kernel
theorem b3452_lags6 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 235 39 = true := by decide +kernel
theorem b3452_lags7 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 274 39 = true := by decide +kernel
theorem b3452_lags8 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 313 39 = true := by decide +kernel
theorem b3452_lags9 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 352 39 = true := by decide +kernel
theorem b3452_lags10 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 391 39 = true := by decide +kernel
theorem b3452_upto1 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 78 = true := lagsB_join b3452_lags0 b3452_lags1 rfl rfl
theorem b3452_upto2 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 117 = true := lagsB_join b3452_upto1 b3452_lags2 rfl rfl
theorem b3452_upto3 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 156 = true := lagsB_join b3452_upto2 b3452_lags3 rfl rfl
theorem b3452_upto4 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 195 = true := lagsB_join b3452_upto3 b3452_lags4 rfl rfl
theorem b3452_upto5 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 234 = true := lagsB_join b3452_upto4 b3452_lags5 rfl rfl
theorem b3452_upto6 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 273 = true := lagsB_join b3452_upto5 b3452_lags6 rfl rfl
theorem b3452_upto7 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 312 = true := lagsB_join b3452_upto6 b3452_lags7 rfl rfl
theorem b3452_upto8 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 351 = true := lagsB_join b3452_upto7 b3452_lags8 rfl rfl
theorem b3452_upto9 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 390 = true := lagsB_join b3452_upto8 b3452_lags9 rfl rfl
theorem b3452_upto10 : lagsB 858 6 mA3452 mB3452 mC3452 mD3452 1 429 = true := lagsB_join b3452_upto9 b3452_lags10 rfl rfl

/-- There is a Hadamard matrix of order 3452 (D. H. Silver's data, bordered theorem). -/
theorem cert_3452_bordered : HasOrder 3452 :=
  borderCheck_sound 858 6 mA3452 mB3452 mC3452 mD3452 dL3452 eL3452 (borderCheck_intro b3452_small b3452_upto10)

/-- Negative control: entry 3 of the sequence `a` flipped; the lag loop rejects it at lag 1. -/
example : lagsB 858 6 (mA3452 ^^^ 2 ^ 3) mB3452 mC3452 mD3452 1 1 = false := by decide +kernel

end T3
end HC
