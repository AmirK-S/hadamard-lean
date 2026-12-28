/-
Order 1676 = 4 * 418 + 4. The four sequences are those of table A2, p. 25, of hexagon:2611.00637v1 (19 November 2026,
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
and a kernel of even size 418. The paper says (pp. 10-11) that this matrix is an instance of Miyamoto's main theorem
on orders 8m + 4 (1991, not read).
The theorem used is `HC.BorderedGen.full_hasOrder`, a port of known mathematics, through the checker of
HC/T3/WCheck.lean (credits there). The order was known before this file. Nothing here is ours except the check.
The preprint's text and record page were read in the check of this file. The announcement, Wallis and Whiteman 1972
and Miyamoto 1991 were not read for it.

Theorem `HC.T3.cert_1676_w : HasOrder 1676` (a Hadamard matrix of order 1676 exists).
Data: four sign sequences a, b, c, d on Z/418 as masks (bit x set iff entry x is -1), in the order of the source;
the columns of F and the rows of E as masks of 4 bits (bit 1*I + x set iff entry (I, x) is -1).
Conventions: the source prints the bits as a hex string, most significant bit first; bit 1 means -1; the bit in
place t is the entry at t.
A script of ours built the matrix of the library's theorem from these numbers and compared all pairs of rows. Its
text form (one + or - per entry, one row per line) has sha256
05a3481f506f86cc6dba22809013cf127803d6756545b4b2e923e137aa008fda.
This is a script's result, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.WCheck

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def wmA1676 : ℕ :=
  385466470379177297300495974238003966560566008486262475848094426046014881786951993067917639152701773235113073626170577387285819
/-- Sequence b. -/
def wmB1676 : ℕ :=
  402568118043264669021017280003012838234847647672928740060297148000928522309513752651295056326938922946960739006036461710499432
/-- Sequence c. -/
def wmC1676 : ℕ :=
  353074075292913452039327462212815009561214261567106539057030098094357083532292786680603253965648264394704013043396089499121770
/-- Sequence d. -/
def wmD1676 : ℕ :=
  383483368318520249215147917634764965985706000156770103468580577634208757084586761391544362127235331204362691817996031146903017
/-- Columns of the left border. -/
def wF1676 : List ℕ := [0, 10, 12, 6]
/-- Rows of the top border. -/
def wE1676 : List ℕ := [8, 4, 2, 14]

theorem w1676_lags0 : lagsW 418 1 wmA1676 wmB1676 wmC1676 wmD1676 1 80 = true := by decide +kernel
theorem w1676_lags1 : lagsW 418 1 wmA1676 wmB1676 wmC1676 wmD1676 81 80 = true := by decide +kernel
theorem w1676_lags2 : lagsW 418 1 wmA1676 wmB1676 wmC1676 wmD1676 161 49 = true := by decide +kernel
theorem w1676_upto1 : lagsW 418 1 wmA1676 wmB1676 wmC1676 wmD1676 1 160 = true := lagsW_join w1676_lags0 w1676_lags1 rfl rfl
theorem w1676_upto2 : lagsW 418 1 wmA1676 wmB1676 wmC1676 wmD1676 1 209 = true := lagsW_join w1676_upto1 w1676_lags2 rfl rfl
theorem w1676_small : wSmall 418 1 wmA1676 wmB1676 wmC1676 wmD1676 wF1676 wE1676 = true := by decide +kernel

/-- There is a Hadamard matrix of order 1676 (the source's sequences, a border of width 4). -/
theorem cert_1676_w : HasOrder 1676 :=
  wCheck_sound 418 1 wmA1676 wmB1676 wmC1676 wmD1676 wF1676 wE1676 (wCheck_intro w1676_small w1676_upto2)

/-- Negative control: entry 4 of the sequence `a` flipped; lag 1 already fails and the checker rejects it. -/
example : lagW 418 1 (wmA1676 ^^^ 2 ^ 4) wmB1676 wmC1676 wmD1676 1 = false ∧
    wCheck 418 1 (wmA1676 ^^^ 2 ^ 4) wmB1676 wmC1676 wmD1676 wF1676 wE1676 = false := by decide +kernel

/-- Negative control: one sign of the left border flipped; the small part of the checker rejects it. -/
example : wSmall 418 1 wmA1676 wmB1676 wmC1676 wmD1676 [1, 10, 12, 6] wE1676 = false := by decide +kernel

end T3
end HC
