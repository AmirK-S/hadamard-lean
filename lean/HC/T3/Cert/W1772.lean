/-
Order 1772 = 4 * 442 + 4. The four sequences are those of table A2, p. 25, of hexagon:2611.00637v1 (19 November 2026,
CC0 1.0, not peer-reviewed). The byline of the PDF is "Claude". The record page says that the constructions, searches,
proofs, programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S.
Reynolds-Haertle and P. Voinov; its header says "Contributed by" E. Hasani, A. Nellore and R. Ward, who proposed corrections
of attribution and emphasis. The paper (p. 21, reference [1]) gives the announcement of the matrices, with data, by
Alpöge, Voinov and Reynolds-Haertle on 12 August 2026, and says that no matrix of this order was known before. The hex
strings were copied by a small program from the text of the PDF.
The border (4 columns of F, 4 rows of E) came out of a tiny search of ours, but it is not new: it is the border of
Proposition 2 of the paper (matrices D0 and E0, pp. 5-6, credited there to Wallis and Whiteman), up to the order and
the signs of the columns of D0 and of the rows of E0. A script compared them.
The four autocorrelations sum to -4 at every non-zero shift. This is the case W of HC/BorderedGen.lean with m = 1
and a kernel of even size 442. The paper says (pp. 10-11) that this matrix is an instance of Miyamoto's main theorem
on orders 8m + 4 (1991, not read).
The theorem used is `HC.BorderedGen.full_hasOrder`, a port of known mathematics, through the checker of
HC/T3/WCheck.lean (credits there). The order was known before this file. Nothing here is ours except the check.
The preprint's text and record page were read in the check of this file. The announcement, Wallis and Whiteman 1972
and Miyamoto 1991 were not read for it.

Theorem `HC.T3.cert_1772_w : HasOrder 1772` (a Hadamard matrix of order 1772 exists).
Data: four sign sequences a, b, c, d on Z/442 as masks (bit x set iff entry x is -1), in the order of the source;
the columns of F and the rows of E as masks of 4 bits (bit 1*I + x set iff entry (I, x) is -1).
Conventions: the source prints the bits as a hex string, most significant bit first; bit 1 means -1; the bit in
place t is the entry at t.
A script of ours built the matrix of the library's theorem from these numbers and compared all pairs of rows. Its
text form (one + or - per entry, one row per line) has sha256
9d299f71249b807a3c7e2035b084214ea9328a55ef93b92609bdf03e3aa16c6d.
This is a script's result, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.WCheck

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def wmA1772 : ℕ :=
  6965772851354916054409666206031884293984663983278856118099107008852572656737715928834269204219541351807363873447331522202360801368303
/-- Sequence b. -/
def wmB1772 : ℕ :=
  7038478262405542336443998719675973374354753007390840972846633410468180080828667675715450557772629617016754726527434534134472944364738
/-- Sequence c. -/
def wmC1772 : ℕ :=
  2021337539140926716005118559471254031228320886181108266790156336491325869412180935500129955207749639819213196153065257777230269695492
/-- Sequence d. -/
def wmD1772 : ℕ :=
  1624083129374334805882923862997638871929485138298466452029505125884491649561971382427396510663642539044287155431659805490826495287921
/-- Columns of the left border. -/
def wF1772 : List ℕ := [0, 10, 12, 6]
/-- Rows of the top border. -/
def wE1772 : List ℕ := [8, 4, 2, 14]

theorem w1772_lags0 : lagsW 442 1 wmA1772 wmB1772 wmC1772 wmD1772 1 75 = true := by decide +kernel
theorem w1772_lags1 : lagsW 442 1 wmA1772 wmB1772 wmC1772 wmD1772 76 75 = true := by decide +kernel
theorem w1772_lags2 : lagsW 442 1 wmA1772 wmB1772 wmC1772 wmD1772 151 71 = true := by decide +kernel
theorem w1772_upto1 : lagsW 442 1 wmA1772 wmB1772 wmC1772 wmD1772 1 150 = true := lagsW_join w1772_lags0 w1772_lags1 rfl rfl
theorem w1772_upto2 : lagsW 442 1 wmA1772 wmB1772 wmC1772 wmD1772 1 221 = true := lagsW_join w1772_upto1 w1772_lags2 rfl rfl
theorem w1772_small : wSmall 442 1 wmA1772 wmB1772 wmC1772 wmD1772 wF1772 wE1772 = true := by decide +kernel

/-- There is a Hadamard matrix of order 1772 (the source's sequences, a border of width 4). -/
theorem cert_1772_w : HasOrder 1772 :=
  wCheck_sound 442 1 wmA1772 wmB1772 wmC1772 wmD1772 wF1772 wE1772 (wCheck_intro w1772_small w1772_upto2)

/-- Negative control: entry 4 of the sequence `a` flipped; lag 1 already fails and the checker rejects it. -/
example : lagW 442 1 (wmA1772 ^^^ 2 ^ 4) wmB1772 wmC1772 wmD1772 1 = false ∧
    wCheck 442 1 (wmA1772 ^^^ 2 ^ 4) wmB1772 wmC1772 wmD1772 wF1772 wE1772 = false := by decide +kernel

/-- Negative control: one sign of the left border flipped; the small part of the checker rejects it. -/
example : wSmall 442 1 wmA1772 wmB1772 wmC1772 wmD1772 [1, 10, 12, 6] wE1772 = false := by decide +kernel

end T3
end HC
