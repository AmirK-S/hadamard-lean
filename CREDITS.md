# Credits

This file says where the matrices, sequences and theorems come from. It is not legal advice.
"Terms" repeats what we saw stated at the source, as noted on 24 December 2026 (28 December for order 532, for skew order 356 and for the orders above 1000). It is not a reading of
what those terms allow. The Lean kernel checks a proof for every order, so the truth of a result does not rest
on a source being right. Skew orders are marked "s". Many sources give a construction or the data we used
without being the people who settled that order; this list is credit for data and constructions, not a
statement of who came earlier.
`hexagonmath` and `hexagon:` before a number both mean the preprint server hexagonmath.org.

## Data behind the table up to 1000 and the skew table

The table up to 2000 uses these too. Its certificates above 1000 have their own sections below. There are two skew tables, up to 352
and up to 400. The library also has skew certificates of six orders above 400: 436, 508, 652, 956, 964 and 988. Each has its own
theorem, and the tables do not use them.

| Orders | Source | Terms as found |
|---|---|---|
| 92, 116, 156 (and inside 932) | N. A. Balonin, Y. N. Balonin, D. Z. Djokovic, D. A. Karbovskiy, M. B. Sergeev, arXiv:1708.05098 | arXiv non-exclusive 1.0 (no reuse grant) |
| 268, 412, 604 | N. A. Balonin, D. Z. Djokovic, arXiv:1803.08787 | arXiv non-exclusive 1.0 |
| 236, 260, 356, 404, 428, 452, 476, 852, 940, 996 | D. Best, D. Z. Djokovic, H. Kharaghani, H. Ramp, Turyn-type sequences, arXiv:1206.4107 | arXiv non-exclusive 1.0 |
| 404 (the sequence TT(34)) | built by S. Kounias and K. Sotirakoglou (2001), as Best et al. state | none seen |
| 428 (the sequence TT(36)) | H. Kharaghani, B. Tayfeh-Rezaie, J. Combin. Designs 13 (2005) | none seen |
| 172, 148s, 172s | D. Z. Djokovic, I. S. Kotsireas, arXiv:1802.00556 | arXiv non-exclusive 1.0 |
| 956, 316s, 956s | D. Z. Djokovic, I. S. Kotsireas, arXiv:1511.08734 | arXiv non-exclusive 1.0; journal version CC BY-NC-ND |
| 188, 188s, 388s | D. Z. Djokovic, arXiv:0704.0640 | arXiv 1991-2003 licence assumed (no reuse grant) |
| 436, 988, 436s, 988s | D. Z. Djokovic, arXiv:0706.1973 | arXiv 1991-2003 licence assumed |
| 764 | D. Z. Djokovic, arXiv:math/0703312 | arXiv 1991-2003 licence assumed |
| 508, 148s, 508s | D. Z. Djokovic, arXiv:0903.5053 | arXiv non-exclusive 1.0 |
| 292, 372, 276s, 292s | D. Z. Djokovic, arXiv:2301.02751v3 | CC BY 4.0 |
| 756, 836 (base sequences) | D. Z. Djokovic, arXiv:1002.1414 | arXiv non-exclusive 1.0; journal version CC BY 3.0 |
| 652, 964, 268s, 652s, 964s | D. Z. Djokovic, Bull. Austral. Math. Soc. 45 (1992) | copyright Australian Mathematical Society; no open licence seen |
| 356s | V. Russo and T. Vincent, "Hunting Hadamards", https://hadamards.com, 2026; not refereed. See "Skew order 356" below | CC BY 4.0 |
| 324s | D. Z. Djokovic, Australas. J. Combin. 10 (1994) | journal allows any lawful use; no named licence |
| 532 = 4 x 19 x 7 | put together by a script of ours: base sequences BS(10,9) printed by D. Z. Djokovic, arXiv:1002.1414, Table 3; Williamson matrices of order 7 of R. J. Turyn (1972, not read; as E. Spence states his construction), recomputed by us; theorem of J. Cooper and J. Wallis (1972), as the survey arXiv:2610.27175v3 states it. The order was known before. The paper of H. Kharaghani, A. Mohammadian, B. Tayfeh-Rezaie and V. Zaitsev, arXiv:2605.08661, has its own quadruple for this order, which this library does not use | arXiv non-exclusive 1.0 for the base sequences (journal version CC BY 3.0); for Turyn and for Cooper and Wallis see "Computed by us" below |
| 668, 716, 892 | preprint hexagon:2611.00637v1, not peer reviewed. Byline: Claude. Contributed by E. Hasani, A. Nellore, R. Ward. See "The preprint hexagon:2611.00637v1" below | CC0 1.0 |
| 876 | K. Kumar, "New Hadamard matrices", github.com/vatskishan03/Hadamard, commit 919e73d46c62 | Apache-2.0 |

Orders 292, 372, 276s and 292s: D. Z. Djokovic, "Hadamard matrices: skew of orders 276, 292 and symmetric 372", arXiv:2301.02751v3,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). We changed the form of the data: the sets are written as bit masks.

Order 652: in the paper the first of the four sets is of skew type, and `lean/HC/T3/Cert/C652.lean` proves that the matrix built from
these data is skew. We did not check whether the paper itself presents its matrix of this order as skew.

## Skew order 356

The four sequences of `lean/HC/T3/Cert/S356.lean` were found by Vincent Russo and Trevor Vincent. Our Lean proof checks that these
four sequences give a skew Hadamard matrix of order 356. Their result is not refereed: the page of the entry says that it has not
been reviewed and that they do not claim priority.

- Citation they ask for: V. Russo and T. Vincent, "Hunting Hadamards", https://hadamards.com, 2026, doi 10.5281/zenodo.25724353.
- Entry: n89-eec2e43c042090883c04, https://hadamards.com/entries/n89-eec2e43c042090883c04.html. The page names "vxvware" as the finder
  and `vprusso` as the submitter (22 November 2026). As source of the rows it names their own run, a "three-pool join with a fixed skew
  block" at n = 89, 21 to 22 November 2026. For what was known about the order it names D. Z. Djokovic, arXiv:2301.02751, and M. Cati
  and D. V. Pasechnik, arXiv:2411.18897, among others. It says that these two papers are not the source of the rows.
- File we read: `evidence/participants/pool-join/skew-89.txt` of github.com/vxvware/goethals-seidel-challenge, commit
  6c110dba8d70cdc348f544c3443e5c5ea775402d.
- Copyright 2026 Vincent Russo and Trevor Vincent. Licensed under the Creative Commons Attribution 4.0 International licence (CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/), as the file `LICENSE-DATA` of their repository states since commit 92b528654b42 of
  28 December 2026. We do not offer these data under the Apache License. Our notice is in `LICENSES/CC-BY-4.0-NOTICE.txt`.
- What we changed: the four rows are written as four integers, nothing else. The rows are those of the file above, which are also the
  submitted rows of the entry. The page shows first an equivalent canonical form, which differs. That these are their rows was compared
  outside Lean. They have not reviewed or endorsed this.

## The preprint hexagon:2611.00637v1

It is dated 19 November 2026 and is not peer reviewed. The byline of the PDF is "Claude". This is what its record page says, read on
28 December 2026. The header says "Contributed by" E. Hasani, A. Nellore, R. Ward, and the citation entry gives these three as
authors. That is why we cite it under their names. The provenance statement says that the constructions, searches, proofs,
programs and text are the work of Claude, an AI system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and
P. Voinov. It says that the text was edited by Claude working with Hasani, Nellore and Ward, who proposed corrections of attribution
and emphasis and did not repeat the searches. The licence is CC0 1.0. This holds wherever this file names the preprint.
The preprint says that its matrices of orders 668 and 716, like those of orders 1676 and 1772, use the array of width 4 of Wallis and
Whiteman and are instances of M. Miyamoto's main theorem (1991, not read).

## Numbers read from SageMath

The SageMath files that we read are distributed under the GNU General Public License, version 2 or later
(https://www.sagemath.org). SageMath credits the original authors as follows. We did not read their papers.

| Orders | Credited to | Terms as found |
|---|---|---|
| 36s, 52s, 76s, 92s, 100s, 116s, 124s | G. Szekeres (1988), via `hadamard_matrix.py`, commit 275362593c1e | GPL v2 or later |
| 236s (four rows copied unchanged) | R. J. Fletcher, C. Koukouvinos, J. Seberry (2004), via the same file, which names D. Joyner and M. Cati as authors | GPL v2 or later |
| 156s, 196s, 260s, 372s | D. Z. Djokovic (1992), via `difference_family.py`, commit cd5739da71d8, Copyright (C) 2014 Vincent Delecroix | GPL v2 or later |

`hadamard_matrix.py` carries a GPL notice and no copyright line; it names D. Joyner and M. Cati as authors. We changed the form of the
data: the sequences and sets are written as bit masks (December 2026).

The files of this library that hold these data are:
- `lean/HC/T3/Cert/S36.lean`
- `lean/HC/T3/Cert/S52.lean`
- `lean/HC/T3/Cert/S76.lean`
- `lean/HC/T3/Cert/S92.lean`
- `lean/HC/T3/Cert/S100.lean`
- `lean/HC/T3/Cert/S116.lean`
- `lean/HC/T3/Cert/S124.lean`
- `lean/HC/T3/Cert/S156.lean`
- `lean/HC/T3/Cert/S196.lean`
- `lean/HC/T3/Cert/S236.lean`
- `lean/HC/T3/Cert/S260.lean`
- `lean/HC/T3/Cert/S372.lean`

`lean/HC/T3/Cert/R1852.lean` is built from the data of `lean/HC/T3/Cert/S116.lean` (see order 1852 below). We do not offer the data in
these thirteen files under the Apache License: they stay under the terms they came with, the GPL, version 2 or later. The text of
the GPL is in `LICENSES/GPL-2.0-or-later.txt`.

## Computed by us from a published construction

| Orders | Construction | Terms as found |
|---|---|---|
| 204s, 220s, 300s, 364s, 396s | E. Spence, Discrete Math. 18 (1977), as described in arXiv:0903.5053, one rule corrected | Elsevier user licence listed; arXiv non-exclusive 1.0 |
| 340s | A. L. Whiteman, Pacific J. Math. 38 (1971); array of D. Blatt and G. Szekeres (1969) | all rights reserved; copyright Canadian Mathematical Society |
| 596 | M. Miyamoto (1991), statement adapted with a sign correction from M. Cati and D. V. Pasechnik, arXiv:2306.16812 | Elsevier user licence; CC BY-SA 4.0 |
| 532, 612, 732, 756, 836, 940, 980 | Williamson matrices of R. J. Turyn (1972) and E. Spence (1977); A. L. Whiteman (1976) for 732, 980 | publisher copyrights; no open licence seen |
| 476, 532, 732, 756, 836, 852, 940, 980, 996 | theorem of J. Cooper and J. Wallis (1972). For 980 the small sets are those of their table for t = 5, which they credit to Welch (unpublished) | copyright Australian Mathematical Society |
| 772, 932 | M. Yamada, J. Austral. Math. Soc. A 46 (1989) | copyright Australian Mathematical Society |
| 324 | Golay pairs (M. J. E. Golay, 1961) and the Turyn product (R. J. Turyn, 1974), credit taken from the survey arXiv:2610.27175; seed pairs found by us | survey CC BY 4.0 |

Orders reached by Paley's constructions or by doubling have no row, and neither have the 16 orders above 1000 that the table up to
2000 gets from Miyamoto's theorem. We read no Paley or Sylvester source for this list.

## Other data

- Real Golay pairs in `HC/Asym5`: explicit sign lists, checked in the kernel. The pair of length 10 is used by the
  exponent bound. The pair of length 26 is there but not used.
  The pairs of lengths 10 and 26 were compared with C. Du and Y. Jiang, arXiv:2401.15381v1, licence CC BY 4.0.
- From our own searches: Williamson matrices of order 7 (inside 476), Golay seeds (inside 324), the
  matrices of orders 16 and 8 in `HC/Attack/Skew` and `HC/Attack/SkewLinear` (except the matrix `V` of order 8, which is
  built from the squares modulo 7), the sign arrays of the width 4 packets in `HC/Attack/Packet/Width4Data.lean`. Others
  may have found them earlier.
- Full packets of width 4: Gu, Zhou, Adhikary, Feng, Fan, "Asymptotically optimal Golay-ZCZ sequence sets
  with flexible length", arXiv:2112.08678v1, Table III, p. 22, gives such objects at lengths 3, 5, 7, 11 and 13, found by
  computer search. Our arrays (lengths 3 to 7, 9 and 11) are not copied from it.
  Phoong and Chang, "Antipodal paraunitary matrices and their application to OFDM systems", IEEE Trans.
  Signal Process. 53(4), 2005, Table I, lists methods that give even lengths, powers of 2 included. We have not
  traced a source that lists lengths 6 and 9. Length 6 may well follow from length 3 by its doubling methods (our
  reading, not a stated result).

## The matrix of order 3452

The matrix behind `HC.T3.cert_3452` (`lean/HC/T3/Cert/F3452.lean`) was found by David H. Silver: "A Hadamard matrix of
order 3452", version 1.0.1, 27 December 2026, Zenodo record 25674816, github.com/silverdavi/hadamard-3452, MIT licence.
Ours is only the check. Our script rebuilt the rows from the numbers of his certificate, read on his public pages. The
sha256 of the rows in text form equals the one he publishes. We did not check his paper's proof or run his code.
The second route, `HC.T3.cert_3452_bordered` (`lean/HC/T3/Cert/B3452.lean`), uses the same numbers of his certificate, as
four sequences and one small border in two parts (20 columns and 20 rows). The theorem behind it is known (the bordered
construction, credited below). Ours are the checker `lean/HC/T3/BorderCheck.lean` and its soundness proof.

His licence asks that this notice go with copies. This is the text of the LICENSE file of his repository (tag v1.0.1). We
opened that file on 28 December 2026 with a web reading tool. We did not download it or compare it byte for byte.

--- begin notice for the matrix of order 3452 ---

    MIT License

    Copyright (c) 2026 David H. Silver

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.

--- end notice for the matrix of order 3452 ---

## Fifteen other orders above 1000

Every one of these orders was announced or known before, and every matrix is its author's. Ours is only the check
(`lean/HC/T3/Cert/G1004.lean` and the `G` files of the orders below, and `B2876.lean`). Lean proves that a Hadamard matrix of the order
exists. That the numbers are those of the authors was tested by scripts, not in Lean.

| Orders | Data used | The order itself, and other work | Terms as found |
|---|---|---|---|
| 1132, 1244, 1948, 1964 | table A1 (p. 24) of the preprint hexagon:2611.00637v1, 19 November 2026; byline: Claude; contributed by E. Hasani, A. Nellore, R. Ward, who proposed corrections (see above) | announced with data on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint says (p. 21, reference [1]) | CC0 1.0 |
| 1004 | K. Kumar, `skew/1004`, commit of 2 November 2026 | known before: D. Z. Djokovic, O. Golubitsky, I. S. Kotsireas, arXiv:1301.3671, 2013 | Apache-2.0 |
| 3044 | K. Kumar, `skew/3044`, commit of 2 November 2026 | known before: his NOVELTY.md says that Seberry (Wallis) listed it in 1971 | Apache-2.0 |
| 6628, 7204 | K. Kumar, `skew/6628` and `skew/7204`, commits of 6 November 2026 | known before, as his NOVELTY.md says; it gives no name | Apache-2.0 |
| 3532 | K. Kumar, `hadamard/3532`; we did not find the date of his matrix | known before: his page for this order gives D. Z. Djokovic, arXiv:1008.2043, 2010. The main README of his repository says that a symmetric Hadamard matrix of this order follows from Corollary 1 of Seberry and Balonin; his NOVELTY.md gives arXiv:1512.01732 and Australas. J. Combin. 69 (2017) for that corollary. T. Cooley's repository also has a matrix, 16 October 2026 | Apache-2.0 |
| 2092 | K. Kumar, `hadamard/2092`, 11 October 2026 | concurrent: T. Cooley's repository, 14 October 2026. The survey credits both | Apache-2.0 |
| 2284 | K. Kumar, `hadamard/2284`, 11 October 2026 | concurrent: V. Zaitsev, a quaternary matrix of order 1142, page updated on 14 October 2026. The survey credits H. Kharaghani, A. Mohammadian, B. Tayfeh-Rezaie and V. Zaitsev, and Kumar | Apache-2.0 |
| 3732 | K. Kumar, `hadamard/3732`, 13 October 2026 | concurrent: T. Cooley's repository, 14 October 2026, and the survey, 19 October 2026. The survey credits its authors, Kumar and Cooley | Apache-2.0 |
| 5020, 5932 | K. Kumar, `hadamard/5020`, 13 October 2026, and `hadamard/5932`, 11 October 2026 | concurrent: the survey, 19 October 2026. It credits its authors and Kumar | Apache-2.0 |
| 2876 | R. J. Hanson, "Hadamard matrices of orders 2396, 2876 and 2956", appendices A and B, paper dated 10 December 2026; Zenodo record 25078556, 11 December 2026 | published by him; the survey credits Hanson | CC BY 4.0 |

"The survey" is R. Egan, I. Kotsireas, S. London, P. Ó Catháin, arXiv:2610.27175. The dates of 19 October are those of its
version 1, as Kumar's README gives them. Who is credited is read in version 3, Table 6, p. 20. For this list we did not
read Seberry (Wallis) 1971 or the corollary of Seberry and Balonin, and of arXiv:1301.3671 and arXiv:1008.2043 we read only
the abstracts. The second abstract does not name order 3532; Kumar's page points to its Proposition 3.1.
T. Cooley's repository is github.com/Middletownbooks/Hadamard.

Kumar presents his matrices of orders 1004, 3044, 3732, 6628 and 7204 as skew. We prove only the plain existence statement for them.

Three of these orders also follow from general theorems of this library. Orders 3044 = 4 x 761 and 7204 = 4 x 1801 follow from
`HC.Density.hasOrder_four_mul_primePow` and Hadamard matrices of orders 760 (in the table) and 1800 = 2 x 900. Order
6628 = 2 x (3313 + 1) follows from `HC.Public.paley_two`. The library does not write these three derivations out.

What we took and what we changed:
- K. Kumar (the CITATION file of the repository gives the name "Kishan"), "New Hadamard matrices",
  github.com/vatskishan03/Hadamard, Apache License 2.0 as stated in the README and the CITATION file. From each
  `certificate.json` we took the lists of cosets for the four sequences. We expanded them into sequences and wrote these
  as bit masks. The array of the library is laid out differently from his files. For each of the ten orders a script
  finds the checksum that he publishes for his matrix.
  For order 876 the three sequences of `symmetric/876` were written as bit masks, one of them used twice. The text of the
  licence is at https://www.apache.org/licenses/LICENSE-2.0.
- Table A1 of hexagon:2611.00637v1, CC0 1.0 as stated on the record page. We expanded the signs of the orbits into
  sequences and wrote these as bit masks. We found no published checksum. A second agent compared the signs with the
  page.
- Robert John Hanson, "Hadamard matrices of orders 2396, 2876 and 2956", December 2026, in the Zenodo record "Hadamard
  Matrix of Order 2876", https://doi.org/10.5281/zenodo.25078556. The paper and its data are licensed under the Creative
  Commons Attribution 4.0 International licence (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), as the README
  of the record states. The record page also lists the MIT licence, without saying there what it covers. We used none of
  his code. We changed the form of the data: his group Z2 x Z3 x Z7 x Z17 is read as Z/714, the cosets are
  numbered in another order, the sequences and the border are written as bit masks. The left border is not printed in
  his paper; we computed it by his formula. He has not reviewed or endorsed this. A script finds the checksum that he
  publishes for his matrix.

## Six more orders with data of other people

Every one of these orders was announced or known before. Ours is only the check and, for 2148, a border.

| Orders | Data used | The order itself | Terms as found |
|---|---|---|---|
| 1676, 1772 (`W1676.lean`, `W1772.lean`) | the four sequences of table A2, p. 25, of the preprint hexagon:2611.00637v1 | announced with data on 12 August 2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint says (p. 21, reference [1]) | CC0 1.0 |
| 1388, 1436, 1916 (`R1388.lean`, `R1436.lean`, `R1916.lean`) | table A2, p. 25, and the construction of Theorem 5 (p. 7; recipe of section 6.1, p. 18) of the same preprint | the same announcement of 12 August 2026 | CC0 1.0 |
| 2148 (`W2148.lean`) | K. Kumar, github.com/vatskishan03/Hadamard, `hadamard/2148`, October 2026: the four sequences | credited to K. Kumar by the survey (version 3, Table 6, p. 20) and by the preprint hexagon:2611.00637v1 (p. 19) | Apache-2.0 |

- Table A2. The strings were copied by a small program from a text copy of the PDF. We did not open the announcement of 12 August
  or its files, and we compared nothing with the authors' own matrix files. The preprint says that no matrix of the orders 1676 and
  1772 was known before that announcement, and (pp. 10-11) that these two matrices are instances of M. Miyamoto's main theorem on
  orders 8m + 4 (1991, not read).
- The border of 1676 and 1772 came out of a small search of ours, but it is not new. It is the border of Proposition 2 of the
  preprint (pp. 5-6, credited there to Wallis and Whiteman), up to the order and the signs of rows and columns. A script compared
  them.
- For 1388, 1436 and 1916 a script built the full matrix on the groups Z/6 x Z/57, Z/2 x Z/2 x Z/8 x Z/11 and Z/2 x Z/2 x Z/119,
  with borders of width 20, 28 and 12. That the rows come from this construction is shown by scripts, not by Lean. The preprint says
  that Egan, Kotsireas, London and Ó Catháin state the same theorem.
- Order 2148. What we changed: his strings, typed from his public file, are read on Z/534 and written as bit masks. The border is
  not his: we made another one by a small search and did not compare the two. That a border exists for such sums is in his
  research notes, found there by computer.

## Thirty-two orders put together from published ingredients

None of these orders is ours, and none of the ingredients. The survey says (p. 2) that Hadamard matrices are
known at every order below 2000 divisible by 4. We did not trace who settled each order; for 1212 see below. Ours is the assembly by
script, the small recomputations named here and the check. The header of each file gives the exact source, table and printed code.

Orders 4 t w, by the theorem of J. Cooper and J. Wallis (Bull. Austral. Math. Soc. 7, 1972, 269-277; not opened for these orders,
taken as the survey states it on p. 7). It combines T-sequences of length t with Williamson matrices of order w. The four
sequences go into the array of Goethals and Seidel. The T-sequences are made from base sequences, by a map that the survey (p. 7)
credits to Cooper and Wallis (1972) and to R. J. Turyn (J. Combin. Theory Ser. A 16, 1974, 313-333, not read). Turyn-type
sequences give base sequences by a map that it credits to Turyn (1974). The same maps are used below 1000.

| T-sequences of length t | Source | Orders | Terms as found |
|---|---|---|---|
| 11, 13, 17 | base sequences, D. Z. Djokovic, arXiv:1002.1414, Table 2 | 1100, 1364, 1804, 1892 (t = 11); 1300, 1612 (13); 1836 (17) | arXiv non-exclusive 1.0 |
| 19 | the same paper, Table 3 | 1900 | the same |
| 23 | the same paper, Table 5 | 1012, 1196, 1564 | the same |
| 67 | base sequences, D. Z. Djokovic, arXiv:1003.1454, Table 7 | 1340 | arXiv non-exclusive 1.0 |
| 29 | Turyn-type sequences, D. Best, D. Z. Djokovic, H. Kharaghani, H. Ramp, arXiv:1206.4107, Table 2 | 1276, 1508, 1972 | arXiv non-exclusive 1.0 |
| 47, 59, 89 | the same paper, Table 3 | 1316, 1692 (47); 1180, 1652 (59); 1068, 1780 (89) | the same |
| 101 | the same paper, section 4; it says that S. Kounias and K. Sotirakoglou (2001, in Greek, not read) constructed the sequences TT(n) for n = 26 to 34 | 1212 | the same |
| 3, 5, 7, 9 | base sequences recomputed by a tiny search of ours; that they exist is classical (arXiv:1002.1414, Table 1) | 1380, 1740 (3); 1220, 1820, 1940 (5); 1036, 1148, 1372 (7); 1476 (9) | nothing copied |

| Williamson matrices of order w | Source | Terms as found |
|---|---|---|
| all orders of the table above except the five of the next two rows | R. J. Turyn (J. Combin. Theory Ser. A 12, 1972, 319-321, not read), as E. Spence states his construction (J. Austral. Math. Soc. A 24, 1977, p. 254), with the symmetric circulants of J.-M. Goethals and J. J. Seidel (1967, not read). Spence credits the class to Turyn (1972) and A. L. Whiteman (1973). Recomputed by us | publisher copyrights; no open licence seen |
| w = 11 (orders 1012, 1276) and w = 17 (1564, 1972) | found by a tiny search of ours. Baumert and Hall (1965, not read) enumerated such matrices, as Bright, Kotsireas and Ganesh say in arXiv:1804.01172 | nothing copied |
| w = 43 (order 1892) | found by a tiny search of ours. Whose it is was not settled: a note of 1962 by Baumert, Golomb and Hall, seen in a search result and not opened, is said to credit order 172 to J. Williamson (1944); arXiv:1804.01172 credits Holzmann, Kharaghani and Tayfeh-Rezaie (2008) | nothing copied |

- Order 1212: as we noted from M. Cati and D. V. Pasechnik (arXiv:2411.18897), they credit it to D. Z. Djokovic and I. S. Kotsireas
  and cite "A class of cyclic (v; k1, k2, k3; lambda) difference families with v = 3 (mod 4) a prime", Special Matrices 4 (2016),
  317-325, which we did not read. 303 is not a prime, so that title does not by itself explain the order.
- Order 1372 = 4 x 7 x 49 uses the group Z/7 x Z/49, and its file holds the full matrix.
- Order 1852: M. Yamada, "Some new series of Hadamard matrices", J. Austral. Math. Soc. Ser. A 46 (1989), 371-383, Theorem 4 with
  q = 461. She says (p. 378) that Z. Kiyasu announced and proved it in a private communication. We read the parts of the paper that
  are used; copyright Australian Mathematical Society. The construction needs a skew Hadamard matrix of order 232. Ours is the
  classical doubling of the skew matrix of order 116 of this library, whose four sequences were copied from the SageMath file named
  above (GPL v2 or later), which cites G. Szekeres (1988). Our script built the full matrix.
- Who settled the orders 1340, 1372 and 1852 was not traced.

## Theorems formalised

- J. J. Sylvester, R. Paley, J.-M. Goethals and J. J. Seidel, J. Williamson: classical constructions.
- A.-M. Legendre and C. F. Gauss: sums of three squares (proof route of Dirichlet).
- J. Seberry Wallis (J. Combin. Theory Ser. A 21, 1976) and R. Craigen (same journal, 71, 1995): bounds on t for
  orders 2^t m, of the kind of `HC.Public.order_two_pow_mul_of_two_log` and `order_two_pow_mul_of_log_five`. Known
  results. We read the 1976 paper (its proof is disputed in arXiv:0706.1720; the Lean proof here does not rest on it).
  We did not read Craigen's; we know its bound from arXiv:2401.15381.
- J. Kline, "A subpower bound on the doublings needed for Hadamard orders", v0.2.1,
  github.com/jeff-kline/hadamard-subpower-doublings, not peer reviewed. Our Lean proof was written from the
  mathematics, not from his Lean files.
- A. Kolpakov, hexagonmath 2612.00445v3, Section 2 (definition of a packet, Lemmas 4 and 5). Preprint, not peer reviewed
  as far as we know.
- Puniru, "Real Hadamard orders with a prescribed odd part", v1.0, github.com/Puniru01/aim-026-hadamard. Working paper,
  not peer reviewed; it says that it was made with AI assistance.
- Verma, arXiv:2612.27940. Preprint, not peer reviewed as far as we know.
- C. Young, hexagonmath 2612.08633v1. Preprint, not peer reviewed as far as we know; it says that it was made with AI
  assistance. Its definition of R(t, b), its Lemmas 2.1, 3.1, 3.2 and 3.3, the construction of its Lemma 2.2 (not its
  bound on the packet width) and one algebraic step are formalised here. Nothing in them is ours. Below, "the paper cites"
  means a citation next to the lemma, on pages 3 to 6.
  - Lemma 3.1 (`HC.Density.hasR_compose`). For its proof the paper uses the Paley construction (its reference [5])
    and Hall's theorem on matchings: cited in the paper; not read by us.
  - Lemma 3.2 (`HC.Density.QuatBlocks.quatBlocks`). It rests on the Williamson matrices of order (q + 1)/2 of
    R. J. Turyn (J. Combin. Theory Ser. A 12, 1972), see also A. L. Whiteman (same journal, 14, 1973), and on Paley's
    construction. We read these statements in later sources, not in the two originals. After a light search we found
    no source for the pair of commuting families itself. The paper we port cites no one next to this lemma.
  - Lemma 3.3 (`HC.Density.hasOrder_four_mul_prime`). For p = 1 mod 4 this is a case of the theorem of M. Miyamoto
    named below; p = 3 gives order 12, long known; no other p can occur. The paper we port does not cite Miyamoto.
  - The algebraic step of its sections 4.3 and 7.2 that combines them, conditional
    (`HC.Density.hasOrder_sixtyfour_mul`).
- M. Miyamoto (J. Combin. Theory Ser. A 57, 1991): order 4n from a conference matrix of order n + 1 and a Hadamard
  matrix of order n - 1 (`HC.Density.hasOrder_four_mul_of_conference`), and the case of prime powers 1 mod 4
  (`HC.Density.hasOrder_four_mul_primePow`). Known; nothing in it is ours. We did not read Miyamoto's paper. We read the
  survey of J. Seberry and M. Yamada, "Hadamard matrices, sequences, and block designs" (1992), where Corollary 8.11
  has the form with a symmetric conference matrix. We do not ask for the symmetry, which is no real gain. The Lean
  proof follows Young's Lemma 3.3.
- M. Hall and Verheiden: completion of partial Hadamard matrices. We read part of Verheiden's thesis (Caltech, 1978). We
  did not read Hall's paper or Verheiden's journal articles.
- Multiplier obstructions: the bound p >= h^2 - h + 1 was public before this library. It is for four sequences of
  entries 1 and -1, of odd prime length p, whose periodic autocorrelations add up to 0 at every non-zero shift, all
  unchanged by a group of h multipliers (`HC.Public.multiplier_bound`). Where it was public:
  github.com/vatskishan03/Hadamard, METHOD.md, and github.com/vxvware/goethals-seidel-challenge, pull request 284. The
  congruence behind it, for odd h, is in Djokovic, Golubitsky, Kotsireas, arXiv:1301.3671, section 3, as a condition on
  block sizes.
- The rest of `HC/Obst2`. Its exact test (`HC.Obst2.Passes`: can a group of h multipliers meet the condition on row sums
  at a prime p, that is, is 4p a sum of four squares of integers that are 1 or -1 mod 2h) is known in substance from
  that congruence together with Goldmakher and Pollack, arXiv:1703.03092, Theorem 2. The preprints hexagonmath
  2612.04079 and hexagon:2611.00637, not peer reviewed, have related statements. Theorem numbers and labels
  such as "Layer C" in these files refer to a draft of ours that is not published; they can be ignored.
- The bordered Goethals-Seidel construction (`HC/Bordered.lean`). A known theorem, ported; nothing in it is ours.
  - R. Egan, I. Kotsireas, S. London, P. Ó Catháin, the survey arXiv:2610.27175v3, 2026, Theorem 6, pp. 5-6
    (`HC.Bordered.bordered_hasOrder`). Pages 3 to 6 were read by the agent that wrote the port and by the one that
    checked it.
  - E. Hasani, A. Nellore, R. Ward, hexagon:2611.00637v1, November 2026, Theorem 5, p. 7 (`HC.Bordered.frame_hasOrder`).
    Not peer reviewed. The byline on the PDF is "Claude"; who did what is said in "The preprint hexagon:2611.00637v1" above. Pages 4 to 9 were read by the
    same two agents.
  - Before the port, another agent looked for older sources. Borders of width 4 are older: J. Wallis and A. L. Whiteman
    (1972, Theorem 12, read), M. Yamada (1989, Theorem 1, statement read), E. Spence (1975, not read).
- The same construction for a general target on the quotient (`HC/BorderedGen.lean`). Known mathematics, ported; nothing
  in it is ours as mathematics. The Lean proofs were written here.
  - The special case above (`HC.BorderedGen.bordered_hasOrder_of_general` proves `HC.Bordered.bordered_hasOrder` again).
  - K. Kumar, research notes, github.com/vatskishan03/Hadamard, file NOTES.md of the folder "search", section 18, read
    as raw text. It states the border problem for sums that come from a set of characters of the quotient, and the case
    of all characters. That case is `HC.BorderedGen.full_hasOrder`. The notes give no proof, and treat that case for a
    cyclic quotient.
  - J. Wallis and A. L. Whiteman (1972), Theorem 12, p. 243: a border of width 4 for groups of odd order, from
    supplementary difference sets. Up to changes of sign this is `HC.BorderedGen.width_four`, which we state
    for cyclic groups of odd order only.
  - The preprint hexagon:2611.00637v1, Proposition 2, pp. 5-6: a border of width 4 for the group Z/2w. This case is not
    covered by `width_four`.
  - `HC.BorderedGen.free_hasOrder` (kernel of odd size, no condition on a border). When the quotient has one element it
    is, up to changes of sign, the theorem of Wallis and Whiteman for abelian groups. For a larger quotient our readers
    did not find it stated, after a light search. It follows at once from Kumar's notes. We make no claim on it.
- The checker `HC/T3/WCheck.lean` (`HC.T3.wCheck_sound`). The checker and its soundness proof were written here. The mathematics is
  the case above of all characters, for cyclic groups (`HC.BorderedGen.full_hasOrder`), and is not ours: K. Kumar's notes for the general
  family; for m = 1, Proposition 2 of hexagon:2611.00637v1 when n is even and Theorem 12 of Wallis and Whiteman when n is odd. The
  preprint also names Spence and Yamada for the even case (p. 21), which we did not read for it.
- The table up to 2000 (`HC.T3.table_2000`). Known: the survey says that a Hadamard matrix is known at every order 4k below 2000
  (as we noted when we read it). Doubling is J. J. Sylvester's, two constructions are R. Paley's, one is M. Miyamoto's.
- Classical sufficient conditions (`HC/Sufficient.lean`). Known mathematics; the results are not ours. "Read" means that
  the source was opened and the pages given were read.
  - Egan, Kotsireas, London, Ó Catháin, "Recent progress in the construction of Hadamard matrices",
    arXiv:2610.27175v3, 2026. Read, pp. 1-13 and Table 6 on p. 20. A survey, so a later source for these results.
  - D. Z. Djokovic, "On the base sequence conjecture", arXiv:1003.1454v1. Read, pp. 1-7.
  - Kharaghani, Tayfeh-Rezaie, "A Hadamard matrix of order 428", J. Combin. Designs 13, 2005. Read, pp. 1-6 of the
    authors' copy.
  - Djokovic, Kotsireas, "Some new periodic Golay pairs", arXiv:1310.5773v2. Read, pp. 1-2.
  - Whose results, as the pages read say. We did not read the originals named here.
    - Four sign sequences in the array: Goethals and Seidel (1970), so credited in the survey, Theorem 3.
    - Legendre pairs: Fletcher, Gysin and Seberry (2001), so credited in the survey, Theorem 4.
    - T-sequences: the survey, p. 7, credits J. Cooper and J. Wallis (1972) for the use of T-matrices. Order 4t from
      T-sequences of length t is the case w = 1 of their theorem there. Kharaghani and Tayfeh-Rezaie, p. 2, give it as known.
    - Base sequences: for the step to T-sequences the survey, p. 7, cites Cooper and Wallis (1972) and R. J. Turyn (J. Combin.
      Theory Ser. A 16, 1974, 313-333). Kharaghani and Tayfeh-Rezaie, p. 2, give it as known.
      The base sequence conjecture: Djokovic says that it was proposed explicitly in his paper of 1998, and that it is
      implicit in work of Seberry and Yang.
    - Periodic Golay pairs (order 2v): as given by Djokovic and Kotsireas, section 1.1.
  - Worked out here and not cited as published: the four concatenations used for base sequences, and the signs of the
    bordered array used for Legendre pairs.

## Behind our own small results

- The skew bound `HC.hasSkewOrder_of_sqrt_log`: the construction is Verma's (above). A stronger asymptotic statement is
  in "Neul Siora I-VI", vol. VI, section 15, Zenodo 10.5281/zenodo.25424272 (19 December 2026). The record names two
  authors: Maciej Nowicki and an AI system ("Artificial Hyperintelligence, Eve"). The note says that it is AI generated
  and it is not peer reviewed; we did not check its proof. The idea that a row of a packet gives the sequences needed is
  in that note and in Kolpakov's paper hexagonmath 2612.00445v3 (proof of Corollary 7).
- `HC.hasSkewOrder_of_klen_eight` and the cell systems of `HC.SkewLinear.cell_bound`: the method is Puniru's (above).
- `HC.special_williamson_odd_isSquare`: the three relations are those of "special" Williamson type matrices in X.-M.
  Zhang, "Semi-regular sets of matrices and applications", Australas. J. Combin. 7, 1993, Definition 4, p. 66. We read
  pp. 65-67 and the list of references. Zhang says that R. J. Turyn introduced the concept (J. Combin. Theory Ser. A 36,
  1984, 111-115). We did not read Turyn's paper. The definition also asks for entries 1 and -1 and for X_i X_j^T = X_j
  X_i^T; our theorem does not need these.

## Built on

Lean 4 and Mathlib (Apache License 2.0). Mathlib is not copied here; the build downloads it.
