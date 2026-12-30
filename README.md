# HC: Hadamard matrices in Lean 4

A Lean 4 library of proofs that Hadamard matrices of certain orders exist, built on Mathlib.
It contains four tables, several theorems of others, some data, checks of matrices of 54 orders above 1000, and a few
small results of our own. Every one of those orders was announced or known before.
The Hadamard conjecture and the skew Hadamard conjecture are open. Nothing here proves them.

## What is proved
Start with `lean/HC/Public.lean`: 38 theorems, most stated with plain definitions.

Tables:
- `HC.Public.hadamard_up_to_1000`: a Hadamard matrix of order 4k for every k >= 1 with 4k <= 1000.
- `HC.Public.hadamard_up_to_2000`: the same for every k >= 1 with 4k <= 2000. It contains the table above.
- `HC.Public.skew_hadamard_up_to_352`: a skew one for every k >= 1 with 4k <= 352.
- `HC.Public.skew_hadamard_up_to_400`: the same for every k >= 1 with 4k <= 400. It contains the table above. The only new data
  it needed are those of order 356, of V. Russo and T. Vincent: see "Limits and licence".
`CREDITS.md` says where the matrices and constructions come from. Some of those sources are not peer reviewed.

The table up to 2000 is a check of known mathematics. No order in it is a new one: each was classical or announced by
others. It says nothing above 2000. Of its 500 orders, 250 come from the table up to 1000. The 250 above 1000 come from:
- doubling an order of the table up to 1000 (Sylvester): 125 orders, the multiples of 8;
- Paley's constructions: 34 orders by the one for q = 3 mod 4, and 33 by the one for q = 1 mod 4;
- the theorem of Miyamoto named below: 16 orders;
- a certificate, a file of explicit data checked by the kernel: 42 orders, listed below.

Each order is counted once. The details are in `lean/HC/T3/Table2000.lean`.

Also in `Public.lean`: three bounds on t such that a Hadamard matrix of order 2^t m exists (section 4), and some facts
about a search for a skew matrix of order 404 (section 7). And a lower bound p >= h^2 - h + 1 (section 6; public before
this library): it holds when four sequences of entries 1 and -1, of odd prime length p, whose periodic
autocorrelations add up to 0 at every non-zero shift, are all unchanged by a group of h multipliers.

Theorems of others, formalised. The texts of Kline, Kolpakov, Puniru, Young, Verma and of Hasani, Nellore and Ward are
preprints or working papers, not peer reviewed as far as we know. Puniru's and Young's say that AI tools helped to
make them. The text of Hasani, Nellore and Ward has the byline "Claude". Its record page says "Contributed by" E. Hasani,
A. Nellore and R. Ward. It says that the constructions, searches, proofs, programs and text are the work of Claude, an AI
system made by Anthropic, supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov, and that the text was edited by
Claude working with Hasani, Nellore and Ward, who proposed corrections. We cite it under the names of those three, as the
citation entry of the page does.
`hexagonmath` and `hexagon:` before a number both mean the preprint server hexagonmath.org.
- In `HC.Public`: `order_mul`, `paley_one`, `paley_two`, `goethals_seidel`, `three_squares` (classical).
- J. Kline, "A subpower bound on the doublings needed for Hadamard orders": `HC.hasOrder_of_klineBound`. It
  is the third bound of section 4 of `Public.lean`.
- A. Kolpakov, hexagonmath 2612.00445v3, rules for combining packets, the blocks of his construction:
  `HC.Packet.PLen.mul`, `HC.Packet.PLen.insert`. Such a packet of length a is a square matrix V(T) = V_0 + V_1 T + ... +
  V_(a-1) T^(a-1) with V(T) V(1/T)^T = 2a I. Its order is a power of 2, called its width. The indices are split into two
  halves of equal size, the same split for rows and columns and for all the V_s. In each V_s, every row and every column
  has exactly one non-zero entry, 1 or -1, in each half. `mul` takes packets of lengths a and b at one width to length
  2ab at that width. `insert` takes length a at width 2^w and length b at width 2^v to length 2a + b at width 2^(w+v+1).
  These are not the full packets of the next item.
- Puniru, "Real Hadamard orders with a prescribed odd part", Part IV: a full packet of width 2^w and length a gives a skew
  Hadamard matrix of order 2^(4+11w) (2a+1): `HC.hasSkewOrder_of_klen`. A full packet of width k and length a is a k x k
  matrix V(T) of polynomials with a coefficients, all 1 or -1, with V(T) V(1/T)^T = ka I.
- C. Young, hexagonmath 2612.08633v1: Lemmas 2.1, 2.2, 3.1, 3.2, 3.3 and the algebraic step that combines them:
  `HC.Density.HasR.add`, `HC.Density.HasR.fill` and `HC.Density.isR_of_pairs` (the three parts of Lemma 2.1),
  `HC.Packet.PLen.hasR`, `HC.Density.hasR_compose`, `HC.Density.QuatBlocks.quatBlocks`,
  `HC.Density.hasOrder_four_mul_prime`, `HC.Density.hasOrder_sixtyfour_mul`. Of Lemma 2.2 we formalise the construction,
  not the paper's bound on how small the packet width can be taken. The combining step
  (`HC.Density.hasOrder_sixtyfour_mul`) is conditional: four facts that the paper gets from its choice of large
  parameters are hypotheses there. The paper's main theorem (order 64m for a positive proportion of odd m) is NOT
  formalised. A later preprint by Farrell, of 27 December 2026 (hexagonmath 2612.09452), says it holds a Lean proof of
  that theorem and stronger results. We have not read it.
- M. Miyamoto (1991): a conference matrix of order n + 1 and a Hadamard matrix of order n - 1 give a Hadamard matrix
  of order 4n, `HC.Density.hasOrder_four_mul_of_conference`. So a Hadamard matrix of order q - 1 gives one of order 4q for
  every prime power q = 1 mod 4, `HC.Density.hasOrder_four_mul_primePow`. A known result.
- Verma, arXiv:2612.27940: a skew Hadamard matrix of order 2^t (2a+1) for t >= 8 wt(a) - 4 (a mod 2), where wt(a) is the
  number of ones of a in base 2: `HC.hasSkewOrder_of_binary`.
- If 4 divides n > 0 and there are n - 5 pairwise orthogonal +-1 rows of length n, then a Hadamard matrix of order n
  exists (known: M. Hall, Verheiden): `HC.hasOrder_of_hasPartial_sub_five`.
- Classical sufficient conditions (known results, ported). Four kinds of sequences are listed below. For each kind, if
  such sequences exist at every odd length (for base sequences, of lengths n+1, n+1, n, n: for every n >= 0), the
  Hadamard conjecture follows. Base sequences: `HC.Sufficient.conjecture_of_baseSequenceConjecture`. T-sequences in
  their periodic form: `HC.Sufficient.conjecture_of_tQuads`. Legendre pairs:
  `HC.Sufficient.conjecture_of_legendrePairs`. Four sign sequences whose periodic autocorrelations add up to zero at
  every non-zero shift: `HC.Sufficient.conjecture_of_gs_quads`. None of these conditions is known to hold at all
  lengths, so this is not progress on the conjecture itself.
- The bordered Goethals-Seidel construction (a known theorem, ported): four sign sequences on a finite abelian group G,
  with the right autocorrelation sums for a subgroup of index q, and a suitable border give a Hadamard matrix of order
  4|G| + 4(q-1). In two forms: Theorem 6 of the survey arXiv:2610.27175v3, `HC.Bordered.bordered_hasOrder`, and Theorem
  5 of Hasani, Nellore, Ward, hexagon:2611.00637v1, `HC.Bordered.frame_hasOrder`.
- The same construction for more general autocorrelation sums (known mathematics, a port; `lean/HC/BorderedGen.lean`).
  Notation: G and Q are finite abelian groups, pi is an additive map from G onto Q, k is the size of its kernel, m = |Q|.
  Four functions on G with values 1 and -1 are given, and S(s) is the sum of their four periodic autocorrelations at s.
  K is their Goethals-Seidel array, of order 4|G|, in the form of `HC.Bordered.gsG` (back-diagonal x + z = 0). K0 is the
  same array on Q for their sums over the cosets of the kernel, of order 4m. Rows of K are indexed by pairs (i, x), i one
  of 4 blocks and x in G, and those of K0 by (i, x) with x in Q.
  - (A) `HC.BorderedGen.general_hasOrder`. Let tau be a function from Q to the integers with S(s) = -tau(pi(s)) for every
    s other than 0. Let w be a natural number, and let C (w x w), E (w x 4m) and F (4m x w) have all entries
    1 or -1. Suppose that F F^T has the entry tau(x - y) at ((i, x), (i, y)) and 0 between different blocks, that
    k E E^T + C C^T = (4|G| + w) I, and that K E'^T + F' C^T = 0, where E' and F' repeat the columns of E and the rows
    of F along pi. Then a Hadamard matrix of order 4|G| + w exists.
  - (B) `HC.BorderedGen.full_hasOrder`. Suppose that S(s) = -4m for every s other than 0 in the kernel and S(s) = 0 for
    every s outside it. If F, E and C are Hadamard matrices of order 4m with K0 E^T + F C^T = 0, then a Hadamard matrix of
    order 4|G| + 4m exists.
  - (C) `HC.BorderedGen.free_hasOrder`. If S is as in (B) and k is odd, then a Hadamard matrix of order 4|G| + 4m exists.
    Nothing is asked about a border.
  - `HC.BorderedGen.width_four`. If n is odd and four sign sequences of length n have periodic autocorrelations that
    add up to -4 at every non-zero shift, then a Hadamard matrix of order 4n + 4 exists.

  Sources: the preprint of Hasani, Nellore and Ward (Theorem 5 and Proposition 2), K. Kumar's research notes for the sums of
  (B), stated there without proof, and Wallis and Whiteman (1972, Theorem 12) for `width_four`. For m > 1 we did not find
  (C) stated. It follows at once from Kumar's notes, and we make no claim on it.
Kline, Kolpakov and Verma have their own Lean files. We did not build them.

Orders above 1000 with a certificate of their own: 54, of which 42 are at most 2000. For each one Lean proves that a
Hadamard matrix of the order exists, with no hypothesis. In 22 of them the data are other people's:
- Order 3452. The matrix is D. H. Silver's (27 December 2026, Zenodo record 25674816, MIT licence). His record presents
  3452 as the smallest order up to 10,000 that was open in a table of the survey arXiv:2610.27175v3. This library holds
  a check of his matrix by the Lean kernel: `HC.T3.cert_3452`. What Lean proves is that a Hadamard matrix of order 3452
  exists. That the rows in our file are his matrix is shown outside Lean: the sha256 of their text form equals the one
  he publishes. There is a second route, `HC.T3.cert_3452_bordered`. It goes through the bordered construction above and
  a checker of ours on bit masks, with its soundness proof, `HC.T3.borderCheck_sound`. Its data are four sequences and
  one small border in two parts, 20 columns and 20 rows of 24 signs each. The corner of the border is computed from
  these data. The file has 6 KB. Both routes start from the same numbers, typed from the author's pages. That both give
  the same matrix is shown by a script (same sha256), not by Lean. The checks are ours. The matrix and the bordered
  theorem are not.
- Fifteen other orders. Every one of them was announced or known before, and every matrix is its author's. Ours
  is only the check. `CREDITS.md` has the dates, the other groups and the licences.
  - 1132, 1244, 1948, 1964: `HC.T3.cert_1132_gs` and so on. These orders were announced on 12 August 2026 by L. Alpöge,
    P. Voinov and S. Reynolds-Haertle; the preprint hexagon:2611.00637v1 says so (p. 21, reference [1]). The data are
    table A1 of that preprint (the one contributed by Hasani, Nellore, Ward).
  - 1004, 3044, 6628, 7204: `HC.T3.cert_1004_gs` and so on. The data are K. Kumar's. The orders were known before his
    matrices, which he presents as skew. Lean proves only that a Hadamard matrix of the order exists, not that a skew
    one does.
  - 2092, 2284, 3532, 3732, 5020, 5932: `HC.T3.cert_2092_gs` and so on. The data are K. Kumar's. Order 3532 was known
    before his matrix. At 2092, 2284, 3732, 5020 and 5932 he marks his result as concurrent with the work of others. He
    presents his matrix of order 3732 as skew too, and here again Lean proves only that a Hadamard matrix exists.
  - 2876: `HC.T3.cert_2876_bordered`. The data are R. J. Hanson's (Zenodo record 25078556).

  All but 2876 go through the Goethals-Seidel array and a checker on bit masks (`HC.T3.gsCheck_sound`), and 2876 goes
  through the bordered construction (`HC.T3.borderCheck_sound`). For Kumar's ten and for Hanson's, a script finds the checksum
  that the author publishes for his matrix. For the four of table A1 we found no published checksum; the signs were compared
  with the table. These comparisons are not in Lean.
- Six more orders, announced or known before.
  - 1388, 1436, 1916: `HC.T3.cert_1388_rows` and so on. 1676 and 1772: `HC.T3.cert_1676_w`, `HC.T3.cert_1772_w`. The data
    are table A2 (p. 25) of hexagon:2611.00637v1, the same preprint as above. These orders too were announced on 12 August
    2026 by L. Alpöge, P. Voinov and S. Reynolds-Haertle, as the preprint says. For 1388, 1436 and 1916 a script built the
    full matrix from the table by the construction of the preprint (its Theorem 5), and Lean checks every pair of rows. We
    did not compare anything with the authors' own matrix files.
  - 2148: `HC.T3.cert_2148_w`. The four sequences are K. Kumar's. The border comes from a small search of ours, and we did
    not compare it with his.

  The checker used for 1676, 1772 and 2148 is `HC.T3.wCheck_sound`. It works on bit masks, for cyclic groups, in the
  case (B) above: four sign sequences of length n whose periodic autocorrelations add up to -4m at the non-zero multiples
  of m and to 0 at the other shifts, with m dividing n, and a border of width 4m. The order is 4n + 4m, and the size n/m of
  the kernel may be even or odd. The border used for 1676 and 1772 is the one of Proposition 2 of the preprint (credited
  there to Wallis and Whiteman), up to the order and the signs of rows and columns.

In the other 32 of the 54, a script of ours put the matrix together from ingredients and theorems of other people. Ours is
only the assembly by script, some small recomputations and the check. That the numbers in the files come from these
constructions is shown by scripts, not by Lean: Lean checks the sequences, or the rows, themselves. We did not trace
who settled most of these orders, and `CREDITS.md` says what was not read.
- 1012, 1036, 1068, 1100, 1148, 1180, 1196, 1212, 1220, 1276, 1300, 1316, 1340, 1364, 1380, 1476, 1508, 1564, 1612, 1652,
  1692, 1740, 1780, 1804, 1820, 1836, 1892, 1900, 1940, 1972: `HC.T3.cert_1012_gs` and so on. Sequences printed by D. Z.
  Djokovic and by Best, Djokovic, Kharaghani and Ramp (very short ones recomputed) and Williamson matrices, most of them
  Turyn's, are combined by the theorem of J. Cooper and J. Wallis (1972). The result goes into the Goethals-Seidel array.
  The theorem of Cooper and Wallis is not in Lean.
- 1372: `HC.T3.cert_1372_rows`. The same method on the group Z/7 x Z/49. Lean checks every pair of rows.
- 1852: `HC.T3.cert_1852_rows`. A theorem of M. Yamada (1989), with q = 461. She says that Z. Kiyasu announced and proved it in a
  private communication. It is not in Lean. Lean checks every pair of rows.

Data:
- Full packets of width 4 at lengths 3 to 7, 9 and 11, as explicit sign arrays from a small search of ours:
  `HC.Packet.Width4.full3`, `full4`, `full5`, `full6`, `full7`, `full9`, `full11`. Such a packet of length l is a 4 x 4
  matrix V(T) of polynomials with l coefficients, all +-1, with V(T) V(1/T)^T = 4l I. For lengths 3, 5, 7, 11 and 13
  their existence is published (Gu, Zhou, Adhikary, Feng, Fan, arXiv:2112.08678v1, Table III). Length 4 is
  covered by older constructions (Phoong and Chang, 2005, Table I, powers of 2). We have not traced a source that lists
  lengths 6 and 9. Length 6 may well follow from length 3 by the doubling methods of Phoong and Chang (our reading, not a
  stated result). We call nothing here new.

Our own small results. We did not see them written in the papers we read, but our search was limited and experts may
know them, so we do not claim that they are new.
- For every odd q and every t >= 160 isqrt(ilog2(q)/2) + 1052 there is a skew Hadamard matrix of order 2^t q:
  `HC.hasSkewOrder_of_sqrt_log` (isqrt and ilog2: integer square root and base 2 logarithm, rounded down; the half is
  rounded down too). A stronger asymptotic statement is already written (Zenodo 10.5281/zenodo.25424272, by M. Nowicki
  and an AI system that the record names as co-author; not peer reviewed, proof not checked by us), and the construction
  is Verma's.
- A smaller constant in a theorem of Puniru: from a full packet of width 2^w and length a we get a skew Hadamard
  matrix of order 2^(4+8w) (2a+1), where Puniru has 2^(4+11w) (2a+1): `HC.hasSkewOrder_of_klen_eight`. The
  exponent is smaller than Puniru's for w >= 1. Compared with all the older results that we know, it improves something
  only when w >= 3.
- A lower bound for one kind of passage from packets to skew matrices, the cell systems (k^2 matrices of order D with
  entries 0, 1, -1, together with a skew matrix Q of order D with zero diagonal, entries 1 or -1 elsewhere and
  Q^2 = -(D - 1) I, which anticommutes with each of them, under the other relations listed in
  `HC.SkewLinear.CellSystem`): D (D^2 - k^2) >= k^3 (D - 1), so D^2 > k^3, for k >= 2 and D >= 1:
  `HC.SkewLinear.cell_bound`, `HC.SkewLinear.cell_bound_sq`. It says nothing about other methods.
- If four integer matrices of odd order n satisfy X1 X1^T + X2 X2^T + X3 X3^T + X4 X4^T = 4n I and the three "special
  Williamson" relations X1 X2^T + X3 X4^T = X1 X3^T + X2 X4^T = X1 X4^T + X2 X3^T = 0, then n is a square:
  `HC.special_williamson_odd_isSquare`. The name and the relations are not ours; `CREDITS.md` says whose they are.
- The orders that Lemma 3.1 of Young's paper reaches, after filling with a Hadamard matrix of order b > 2, are
  multiples of 32: `HC.Density.thirtytwo_dvd_order`. This is arithmetic on the parameters of the lemma. It does not
  limit the rest of the paper.

## Numbers
- 233 Lean files and 51427 lines, comments included. That is `lean/HC.lean` and every file of this library
  that it imports.
- 2570 theorems: lines of the source that declare a `theorem`. Of these, 999 are in the 121 certificate files of
  `lean/HC/T3/Cert`, which scripts generated from the data; most of them are small steps of one computation. To recount,
  from the top folder (for the 999, give only `lean/HC/T3/Cert` as the place to search):

      grep -rhE '^(@\[[^]]*\] )?((private|protected|nonrec|noncomputable) )*theorem ' lean/HC.lean lean/HC | wc -l

- 3 axioms used: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`. No `native_decide`.

## Check it yourself
Lean `v4.37.0-rc2` (in `lean-toolchain`), Mathlib revision `11160c2d7586` (in `lake-manifest.json`).

    cd lean && lake exe cache get && lake build      # `cache get` downloads compiled Mathlib

We did not run this command on this copy. It builds several modules at once, and one module alone can need up to 7.6 GB.

To see the axioms of a theorem, put `import HC` and `#print axioms HC.Public.hadamard_up_to_1000` in
`lean/Check.lean`, then run `lake env lean Check.lean` from `lean/`.
This copy of 233 modules was not built from scratch in one go. Its compiled files were made in several passes on 27 and 28
December 2026, on a laptop with 32 GB of memory, and only new or changed modules were compiled again. The largest
certificate, order 7204, took 814 seconds, on a machine that was also doing other work.
Some modules were compiled again on 30 December 2026; their compiled files came out identical.
Mathlib was already compiled on that machine and was reused, so `lake exe cache get` itself was not tried.
On this copy of 233 modules we reran the counts and the axiom audit of every module that holds declarations (232; `HC.lean` only
imports). We also replayed it with `leanchecker`, one module at a time, on 28 December 2026: from 23:36 to 23:38, the 4 modules
whose compiled file, or one under it in the library, was new or had changed. The other 229 had been replayed earlier that day,
and their compiled files and those under them have not changed since. The Lean kernel accepted all 233 modules.
Such a replay trusts Mathlib and Lean itself (its library and its kernel). We did not run `leanchecker --fresh` or
`lake comparator`. To replay one module after a build: `cd lean && lake env leanchecker HC.Paley`. `leanchecker`
takes the name as a prefix: `HC` replays the whole library at once, `HC.T3` everything in the folder `HC/T3`, and that
needs a lot of memory. So give the full name of one module, other than the root `HC`.

## How it was made
The statements, proofs, comments and these texts were written by AI agents (Claude), directed by AmirK-S.
A proof is accepted only when the Lean kernel accepts it. The kernel does not check that a statement
says what we mean, so read the definitions: those of `Public.lean` for its theorems, and for the other theorems listed
above the definitions in their own files.

## Related work
Other Lean proofs about Hadamard matrices are public. We did not build or run these.
- A. Kolpakov states Lean proofs for 49 orders he lists as new, and 17 families (hexagonmath 2611.01070v4).
- The vxvware repository `goethals-seidel-challenge` states a Lean theorem giving a skew matrix of order 476.
- OpenAI states a Lean proof of the circulant Hadamard conjecture (a different question;
  github.com/openai/math, lean/docs/179.md).
- A repository of 27 December 2026 (github.com/liuhua3251/hadamard-first-cases-668, Apache-2.0) states Lean proofs of every
  order 4k up to 664, with Paley's constructions, Miyamoto's theorem and explicit Goethals-Seidel quadruples for 16 orders. We
  read only its README.

## Limits and licence
No order here is new, and we claim no new matrix. Where a script of ours put a matrix together, the theorem is other people's,
and so are the ingredients, except the border of order 2148 (found by a small search of ours; that one exists is in K. Kumar's
notes) and some small sets that we recomputed by a search and that were known to exist. Skew order 404 is open as
far as we know, and nothing here settles it. The three bounds on t for orders 2^t m are far from the best claimed ones.

The skew table goes up to 400. For order 356 it uses four sequences found by V. Russo and T. Vincent and announced in 2026
(github.com/vxvware/goethals-seidel-challenge). Their result is not refereed. What our Lean proof checks is that these four
sequences give a skew Hadamard matrix of order 356. The data are under CC BY 4.0, and `CREDITS.md` has the credit. Some data
that we do include come without an explicit right of reuse. These are sequences and sets printed in papers, in journals or on
arXiv, which we cite, and `CREDITS.md` lists them with the terms we found. The library also has skew certificates of six orders
above 400, which the tables do not use: 436, 508, 652, 956, 964 and 988 (`HC.T3.skewCert_436` and so on).

Licence: Apache License 2.0, except for the data in the fourteen files named below. In thirteen of them the data come from GPL
sources, and in one they are under CC BY 4.0. Other data taken from other people may carry its own terms, listed in
`CREDITS.md` (some of them are under CC BY 4.0 too). The licence notice for the matrix of order 3452 is there too, and the
attributions for the data of the other orders above 1000.

Thirteen files hold data that come from SageMath source files, which are distributed under the GNU General Public License,
version 2 or later. We do not offer these data under the Apache License: they stay under the terms they came with, the GPL,
version 2 or later. The text of the GPL is in `LICENSES/GPL-2.0-or-later.txt`. In these twelve files the data were read from a
SageMath source file:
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

In `lean/HC/T3/Cert/R1852.lean` the rows of the matrix are built from the data of `lean/HC/T3/Cert/S116.lean`.

One file holds the data of V. Russo and T. Vincent for skew order 356, copyright 2026 Vincent Russo and Trevor Vincent. We do not
offer these data under the Apache License: they stay under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). The notice is
in `LICENSES/CC-BY-4.0-NOTICE.txt`:
- `lean/HC/T3/Cert/S356.lean`
