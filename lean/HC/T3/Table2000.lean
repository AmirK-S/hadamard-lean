/-
Hadamard orders up to 2000: a full table. Same method as HC/T3/Table2.lean. This file is written by a script from
a list of certificates; do not edit it by hand.

What is proved, in words. "Order n" means: there is an n by n matrix with entries 1 and -1 and pairwise orthogonal
rows (`HasOrder n`).
* `table_2000`: for every natural number k with k > 0 and 4k <= 2000 there is a Hadamard matrix of order 4k. No
  hypothesis.
* `table_2000_except` and `table_2000_of_missing`: the two forms used while the table was partial. They are kept. The
  list `missing2000` is now empty (`missing2000_length`: 0 entries).

This is a check of known mathematics. No order in this file is a new one: every order here is classical or was
announced by others. The survey of Egan, Kotsireas, London and Ó Catháin, arXiv:2610.27175v3, says that a Hadamard
matrix is known at every order 4k below 2000 (as we noted when we read it; it is not a Lean theorem here).
The top of the range, 2000, is twice 1000.

Routes for the orders above 1000, with their classical sources. Counts are for the 250 orders 4k with
1000 < 4k <= 2000.
* Doubling, 125 orders (all the multiples of 8): twice an order of `table_1000` (HC/T3/Table2.lean). J. J. Sylvester's
  construction.
* Paley I, 34 orders: 4q - 1 = p^k with p prime and k > 0 (HC/Paley.lean). R. Paley's first construction.
* Paley II, 33 orders: 2q - 1 = p^k with p prime, k > 0 and q odd (HC/Paley.lean). R. Paley's second construction.
* Miyamoto, 16 orders: q = p^k with p prime, k > 0, q = 1 mod 4, and a Hadamard matrix of order q - 1, which comes from
  `table_1000` since q - 1 <= 1000 (HC/Attack/Density/Miyamoto.lean, whose header gives the source and what was read:
  M. Miyamoto, "A construction of Hadamard matrices", J. Combin. Theory Ser. A 57 (1991) 86-108, not read by us).
* Certificates, 42 orders: explicit data checked in the kernel, published by others or assembled by a script of ours
  from ingredients that are published or classical. Sources, credit and licences: header of each certificate file
  imported below.
Each order is counted once, under the first route that applies, in the order Paley I, Paley II, Miyamoto, certificate.
Orders up to 1000 come from `table_1000`, with the sources of its own certificates. No Paley or Sylvester source was
read for this file.
Proofs: the route list is data; the kernel checks every route again (`decide +kernel`, no native_decide), so an error
in it fails the build and cannot make a false theorem. Nothing here is ours except the check.
-/
import HC.T3.Table2
import HC.Attack.Density.Miyamoto
import HC.T3.Cert.G1004
import HC.T3.Cert.G1012
import HC.T3.Cert.G1036
import HC.T3.Cert.G1068
import HC.T3.Cert.G1100
import HC.T3.Cert.G1132
import HC.T3.Cert.G1148
import HC.T3.Cert.G1180
import HC.T3.Cert.G1196
import HC.T3.Cert.G1212
import HC.T3.Cert.G1220
import HC.T3.Cert.G1244
import HC.T3.Cert.G1276
import HC.T3.Cert.G1300
import HC.T3.Cert.G1316
import HC.T3.Cert.G1340
import HC.T3.Cert.G1364
import HC.T3.Cert.R1372
import HC.T3.Cert.G1380
import HC.T3.Cert.R1388
import HC.T3.Cert.R1436
import HC.T3.Cert.G1476
import HC.T3.Cert.G1508
import HC.T3.Cert.G1564
import HC.T3.Cert.G1612
import HC.T3.Cert.G1652
import HC.T3.Cert.W1676
import HC.T3.Cert.G1692
import HC.T3.Cert.G1740
import HC.T3.Cert.W1772
import HC.T3.Cert.G1780
import HC.T3.Cert.G1804
import HC.T3.Cert.G1820
import HC.T3.Cert.G1836
import HC.T3.Cert.R1852
import HC.T3.Cert.G1892
import HC.T3.Cert.G1900
import HC.T3.Cert.R1916
import HC.T3.Cert.G1940
import HC.T3.Cert.G1948
import HC.T3.Cert.G1964
import HC.T3.Cert.G1972

namespace HC
namespace T3

/-- How an order `4q` (q odd, 1000 < 4q <= 2000) is treated: a route of `table_1000` (Paley I, Paley II or a
certificate), Miyamoto's theorem over GF(p^k) with `p ^ k = q`, or "missing". -/
inductive Route2000 where
  /-- Paley I, Paley II or a certificate, as in HC/T3/Dispatch.lean. -/
  | base (r : Route)
  /-- Miyamoto's theorem, with `p ^ k = q` and `q = 1 mod 4`. -/
  | miyamoto (p k : ℕ)
  /-- Not reached here: `4q` is in the list of missing orders. -/
  | missing

/-- Kernel check of one route for `q`, against the certificate list `L` and the list `M` of missing orders. The bound
`q ≤ 1001` in the Miyamoto case keeps `q - 1` in the range of `table_1000`. -/
def route2000OK (L M : List ℕ) (q : ℕ) : Route2000 → Bool
  | .base r => routeOK L q r
  | .miyamoto p k => primeB p && k != 0 && p ^ k == q && q % 4 == 1 && decide (q ≤ 1001)
  | .missing => M.contains (4 * q)

/-- Check routes for `q₀, q₀ + 2, q₀ + 4, ...`, one per list entry. -/
def cover2000Aux (L M : List ℕ) : ℕ → List Route2000 → Bool
  | _, [] => true
  | q, r :: rs => route2000OK L M q r && cover2000Aux L M (q + 2) rs

/-- Miyamoto's theorem with a checked witness: `p` prime, `k ≠ 0`, `p ^ k = q`, `q = 1 mod 4`, `q ≤ 1001` give the
order `4q`. The Hadamard matrix of order `q - 1` comes from `table_1000`. -/
theorem hasOrder_of_miyamoto_witness {p k q : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h : p ^ k = q)
    (h4 : q % 4 = 1) (hq : q ≤ 1001) : HasOrder (4 * q) := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk hp.one_lt
  subst h
  refine Density.hasOrder_four_mul_primePow p k hp hk h4 ?_
  have := table_1000 ((p ^ k - 1) / 4) (by omega) (by omega)
  rwa [show 4 * ((p ^ k - 1) / 4) = p ^ k - 1 by omega] at this

/-- One accepted route gives the order `4q`, or `4q` is in the list of missing orders. -/
theorem route2000OK_sound {L M : List ℕ} (hL : ∀ m ∈ L, HasOrder m) {q : ℕ} (hq : Odd q) {r : Route2000}
    (h : route2000OK L M q r = true) : HasOrder (4 * q) ∨ 4 * q ∈ M := by
  cases r with
  | base r => exact Or.inl (routeOK_sound hL hq h)
  | miyamoto p k =>
    simp only [route2000OK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
    exact Or.inl (hasOrder_of_miyamoto_witness (primeB_sound h.1.1.1.1) h.1.1.1.2 h.1.1.2 h.1.2 h.2)
  | missing =>
    simp only [route2000OK] at h
    exact Or.inr (by simpa using h)

/-- An accepted route list starting at the odd number `q₀` treats `q₀ + 2i` for every `i < |R|`. -/
theorem cover2000Aux_sound {L M : List ℕ} (hL : ∀ m ∈ L, HasOrder m) :
    ∀ (R : List Route2000) (q₀ : ℕ), Odd q₀ → cover2000Aux L M q₀ R = true →
      ∀ i, i < R.length → HasOrder (4 * (q₀ + 2 * i)) ∨ 4 * (q₀ + 2 * i) ∈ M := by
  intro R
  induction R with
  | nil => intro q₀ _ _ i hi; simp at hi
  | cons r rs ih =>
    intro q₀ hq₀ h i hi
    simp only [cover2000Aux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using route2000OK_sound hL hq₀ h.1
    | succ i =>
      have := ih (q₀ + 2) (hq₀.add_even even_two) h.2 i (by simpa using hi)
      rwa [show q₀ + 2 + 2 * i = q₀ + 2 * (i + 1) by ring] at this

/-- The orders whose certificates are used here. -/
def L2000 : List ℕ :=
  [1004, 1012, 1036, 1068, 1100, 1132, 1148, 1180, 1196, 1212, 1220, 1244, 1276, 1300, 1316, 1340, 1364, 1372,
   1380, 1388, 1436, 1476, 1508, 1564, 1612, 1652, 1676, 1692, 1740, 1772, 1780, 1804, 1820, 1836, 1852, 1892,
   1900, 1916, 1940, 1948, 1964, 1972]

/-- Every order in `L2000` has a Hadamard matrix: one certificate theorem each. -/
theorem certs2000 : ∀ m ∈ L2000, HasOrder m := by
  simp only [L2000, List.forall_mem_cons]
  exact ⟨cert_1004_gs, cert_1012_gs, cert_1036_gs, cert_1068_gs, cert_1100_gs, cert_1132_gs, cert_1148_gs,
    cert_1180_gs, cert_1196_gs, cert_1212_gs, cert_1220_gs, cert_1244_gs, cert_1276_gs, cert_1300_gs,
    cert_1316_gs, cert_1340_gs, cert_1364_gs, cert_1372_rows, cert_1380_gs, cert_1388_rows, cert_1436_rows,
    cert_1476_gs, cert_1508_gs, cert_1564_gs, cert_1612_gs, cert_1652_gs, cert_1676_w, cert_1692_gs,
    cert_1740_gs, cert_1772_w, cert_1780_gs, cert_1804_gs, cert_1820_gs, cert_1836_gs, cert_1852_rows,
    cert_1892_gs, cert_1900_gs, cert_1916_rows, cert_1940_gs, cert_1948_gs, cert_1964_gs, cert_1972_gs,
    List.forall_mem_nil _⟩

/-- The orders `4k` in (1000, 2000] that this file does not reach: none of the 250. -/
def missing2000 : List ℕ :=
  []

/-- Routes for the odd q = 251, 253, ..., 499 (125 entries): Paley I first, then Paley II, then Miyamoto, then a
certificate, else missing. -/
def R2000 : List Route2000 :=
  [ .base .cert,  -- q = 251: certificate 1004
    .base .cert,  -- q = 253: certificate 1012
    .base (.paleyI 1019 1),  -- q = 255: 1019 = 1019^1
    .miyamoto 257 1,  -- q = 257: 257 = 257^1
    .base .cert,  -- q = 259: certificate 1036
    .base (.paleyII 521 1),  -- q = 261: 521 = 521^1
    .base (.paleyI 1051 1),  -- q = 263: 1051 = 1051^1
    .base (.paleyII 23 2),  -- q = 265: 529 = 23^2
    .base .cert,  -- q = 267: certificate 1068
    .miyamoto 269 1,  -- q = 269: 269 = 269^1
    .base (.paleyII 541 1),  -- q = 271: 541 = 541^1
    .base (.paleyI 1091 1),  -- q = 273: 1091 = 1091^1
    .base .cert,  -- q = 275: certificate 1100
    .miyamoto 277 1,  -- q = 277: 277 = 277^1
    .base (.paleyII 557 1),  -- q = 279: 557 = 557^1
    .base (.paleyI 1123 1),  -- q = 281: 1123 = 1123^1
    .base .cert,  -- q = 283: certificate 1132
    .base (.paleyII 569 1),  -- q = 285: 569 = 569^1
    .base .cert,  -- q = 287: certificate 1148
    .base (.paleyII 577 1),  -- q = 289: 577 = 577^1
    .base (.paleyI 1163 1),  -- q = 291: 1163 = 1163^1
    .base (.paleyI 1171 1),  -- q = 293: 1171 = 1171^1
    .base .cert,  -- q = 295: certificate 1180
    .base (.paleyI 1187 1),  -- q = 297: 1187 = 1187^1
    .base .cert,  -- q = 299: certificate 1196
    .base (.paleyII 601 1),  -- q = 301: 601 = 601^1
    .base .cert,  -- q = 303: certificate 1212
    .base .cert,  -- q = 305: certificate 1220
    .base (.paleyII 613 1),  -- q = 307: 613 = 613^1
    .base (.paleyII 617 1),  -- q = 309: 617 = 617^1
    .base .cert,  -- q = 311: certificate 1244
    .base (.paleyII 5 4),  -- q = 313: 625 = 5^4
    .base (.paleyI 1259 1),  -- q = 315: 1259 = 1259^1
    .miyamoto 317 1,  -- q = 317: 317 = 317^1
    .base .cert,  -- q = 319: certificate 1276
    .base (.paleyI 1283 1),  -- q = 321: 1283 = 1283^1
    .base (.paleyI 1291 1),  -- q = 323: 1291 = 1291^1
    .base .cert,  -- q = 325: certificate 1300
    .base (.paleyI 1307 1),  -- q = 327: 1307 = 1307^1
    .base .cert,  -- q = 329: certificate 1316
    .base (.paleyII 661 1),  -- q = 331: 661 = 661^1
    .base (.paleyI 11 3),  -- q = 333: 1331 = 11^3
    .base .cert,  -- q = 335: certificate 1340
    .base (.paleyII 673 1),  -- q = 337: 673 = 673^1
    .base (.paleyII 677 1),  -- q = 339: 677 = 677^1
    .base .cert,  -- q = 341: certificate 1364
    .base .cert,  -- q = 343: certificate 1372
    .base .cert,  -- q = 345: certificate 1380
    .base .cert,  -- q = 347: certificate 1388
    .miyamoto 349 1,  -- q = 349: 349 = 349^1
    .base (.paleyII 701 1),  -- q = 351: 701 = 701^1
    .miyamoto 353 1,  -- q = 353: 353 = 353^1
    .base (.paleyII 709 1),  -- q = 355: 709 = 709^1
    .base (.paleyI 1427 1),  -- q = 357: 1427 = 1427^1
    .base .cert,  -- q = 359: certificate 1436
    .miyamoto 19 2,  -- q = 361: 361 = 19^2
    .base (.paleyI 1451 1),  -- q = 363: 1451 = 1451^1
    .base (.paleyI 1459 1),  -- q = 365: 1459 = 1459^1
    .base (.paleyII 733 1),  -- q = 367: 733 = 733^1
    .base .cert,  -- q = 369: certificate 1476
    .base (.paleyI 1483 1),  -- q = 371: 1483 = 1483^1
    .miyamoto 373 1,  -- q = 373: 373 = 373^1
    .base (.paleyI 1499 1),  -- q = 375: 1499 = 1499^1
    .base .cert,  -- q = 377: certificate 1508
    .base (.paleyII 757 1),  -- q = 379: 757 = 757^1
    .base (.paleyI 1523 1),  -- q = 381: 1523 = 1523^1
    .base (.paleyI 1531 1),  -- q = 383: 1531 = 1531^1
    .base (.paleyII 769 1),  -- q = 385: 769 = 769^1
    .base (.paleyII 773 1),  -- q = 387: 773 = 773^1
    .miyamoto 389 1,  -- q = 389: 389 = 389^1
    .base .cert,  -- q = 391: certificate 1564
    .base (.paleyI 1571 1),  -- q = 393: 1571 = 1571^1
    .base (.paleyI 1579 1),  -- q = 395: 1579 = 1579^1
    .miyamoto 397 1,  -- q = 397: 397 = 397^1
    .base (.paleyII 797 1),  -- q = 399: 797 = 797^1
    .miyamoto 401 1,  -- q = 401: 401 = 401^1
    .base .cert,  -- q = 403: certificate 1612
    .base (.paleyI 1619 1),  -- q = 405: 1619 = 1619^1
    .base (.paleyI 1627 1),  -- q = 407: 1627 = 1627^1
    .miyamoto 409 1,  -- q = 409: 409 = 409^1
    .base (.paleyII 821 1),  -- q = 411: 821 = 821^1
    .base .cert,  -- q = 413: certificate 1652
    .base (.paleyII 829 1),  -- q = 415: 829 = 829^1
    .base (.paleyI 1667 1),  -- q = 417: 1667 = 1667^1
    .base .cert,  -- q = 419: certificate 1676
    .base (.paleyII 29 2),  -- q = 421: 841 = 29^2
    .base .cert,  -- q = 423: certificate 1692
    .base (.paleyI 1699 1),  -- q = 425: 1699 = 1699^1
    .base (.paleyII 853 1),  -- q = 427: 853 = 853^1
    .base (.paleyII 857 1),  -- q = 429: 857 = 857^1
    .base (.paleyI 1723 1),  -- q = 431: 1723 = 1723^1
    .miyamoto 433 1,  -- q = 433: 433 = 433^1
    .base .cert,  -- q = 435: certificate 1740
    .base (.paleyI 1747 1),  -- q = 437: 1747 = 1747^1
    .base (.paleyII 877 1),  -- q = 439: 877 = 877^1
    .base (.paleyII 881 1),  -- q = 441: 881 = 881^1
    .base .cert,  -- q = 443: certificate 1772
    .base .cert,  -- q = 445: certificate 1780
    .base (.paleyI 1787 1),  -- q = 447: 1787 = 1787^1
    .miyamoto 449 1,  -- q = 449: 449 = 449^1
    .base .cert,  -- q = 451: certificate 1804
    .base (.paleyI 1811 1),  -- q = 453: 1811 = 1811^1
    .base .cert,  -- q = 455: certificate 1820
    .miyamoto 457 1,  -- q = 457: 457 = 457^1
    .base .cert,  -- q = 459: certificate 1836
    .miyamoto 461 1,  -- q = 461: 461 = 461^1
    .base .cert,  -- q = 463: certificate 1852
    .base (.paleyII 929 1),  -- q = 465: 929 = 929^1
    .base (.paleyI 1867 1),  -- q = 467: 1867 = 1867^1
    .base (.paleyII 937 1),  -- q = 469: 937 = 937^1
    .base (.paleyII 941 1),  -- q = 471: 941 = 941^1
    .base .cert,  -- q = 473: certificate 1892
    .base .cert,  -- q = 475: certificate 1900
    .base (.paleyI 1907 1),  -- q = 477: 1907 = 1907^1
    .base .cert,  -- q = 479: certificate 1916
    .base (.paleyII 31 2),  -- q = 481: 961 = 31^2
    .base (.paleyI 1931 1),  -- q = 483: 1931 = 1931^1
    .base .cert,  -- q = 485: certificate 1940
    .base .cert,  -- q = 487: certificate 1948
    .base (.paleyII 977 1),  -- q = 489: 977 = 977^1
    .base .cert,  -- q = 491: certificate 1964
    .base .cert,  -- q = 493: certificate 1972
    .base (.paleyI 1979 1),  -- q = 495: 1979 = 1979^1
    .base (.paleyI 1987 1),  -- q = 497: 1987 = 1987^1
    .base (.paleyII 997 1) ]  -- q = 499: 997 = 997^1

/-- The kernel accepts the 125 routes. -/
theorem cover2000 : cover2000Aux L2000 missing2000 251 R2000 = true := by decide +kernel

/-- There are 125 routes, one for each odd q from 251 to 499. -/
theorem R2000_length : R2000.length = 125 := by decide +kernel

/-- For every `k > 0` with `4k ≤ 2000`: if `4k` is not in the list `missing2000`, there is a Hadamard matrix of order
`4k`. For the orders in the list this says nothing. -/
theorem table_2000_except (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 2000) (hm : 4 * k ∉ missing2000) :
    HasOrder (4 * k) := by
  rcases Nat.lt_or_ge 1000 (4 * k) with hlt | hle
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have := (table_1000 j (by omega) (by omega)).two_pow_mul 1
      rwa [show 2 ^ 1 * (4 * j) = 4 * (2 * j) by ring] at this
    · have := cover2000Aux_sound certs2000 R2000 251 (by decide) cover2000 (j - 125)
        (by rw [R2000_length]; omega)
      rw [show 251 + 2 * (j - 125) = 2 * j + 1 by omega] at this
      exact this.resolve_right hm
  · exact table_1000 k hk hle

/-- If every order in the list `missing2000` has a Hadamard matrix (a hypothesis, not proved here), then so has every
order `4k` with `k > 0` and `4k ≤ 2000`. -/
theorem table_2000_of_missing (hmiss : ∀ n ∈ missing2000, HasOrder n) (k : ℕ) (hk : 0 < k)
    (h : 4 * k ≤ 2000) : HasOrder (4 * k) := by
  by_cases hm : 4 * k ∈ missing2000
  · exact hmiss _ hm
  · exact table_2000_except k hk h hm

/-- The full table: for every `k > 0` with `4k ≤ 2000` there is a Hadamard matrix of order `4k`. The list
`missing2000` is empty, so the hypothesis of `table_2000_of_missing` holds. -/
theorem table_2000 (k : ℕ) (hk : 0 < k) (h : 4 * k ≤ 2000) : HasOrder (4 * k) :=
  table_2000_of_missing (by simp [missing2000]) k hk h

/-- The number of missing orders. -/
theorem missing2000_length : missing2000.length = 0 := by decide +kernel

/-! ### The list is what it says: increasing, in (1000, 2000], and only orders 4q with q odd -/

example : missing2000.Pairwise (· < ·) := by decide +kernel
example : ∀ n ∈ missing2000, 1000 < n ∧ n ≤ 2000 ∧ n % 8 = 4 := by decide +kernel

/-! ### Instances -/

/-- The top of the range: 2000 = 2 * 1000, by doubling. -/
example : HasOrder 2000 := table_2000_except 500 (by norm_num) (by norm_num) (by decide +kernel)
/-- An order that needs Miyamoto's theorem here (q = 257). -/
example : HasOrder 1028 := table_2000_except 257 (by norm_num) (by norm_num) (by decide +kernel)
/-- An order that comes from a certificate. -/
example : HasOrder 1004 := table_2000_except 251 (by norm_num) (by norm_num) (by decide +kernel)

/-! ### Negative controls (same `decide +kernel` as the cover) -/

/-- Remove 1004 from the certificate list: the cover fails. -/
example : cover2000Aux (L2000.erase 1004) missing2000 251 R2000 = false := by decide +kernel
/-- A route marked missing is refused, since the list is empty. -/
example : route2000OK L2000 missing2000 251 .missing = false := by decide +kernel
/-- Miyamoto with the right prime is accepted, with a wrong prime it is not. -/
example : route2000OK [] [] 257 (.miyamoto 257 1) = true := by decide +kernel
example : route2000OK [] [] 257 (.miyamoto 3 1) = false := by decide +kernel
/-- Miyamoto with a number that is not prime (253 = 11 * 23 is 1 mod 4). -/
example : route2000OK [] [] 253 (.miyamoto 253 1) = false := by decide +kernel
/-- Miyamoto with a prime that is 3 mod 4. -/
example : route2000OK [] [] 251 (.miyamoto 251 1) = false := by decide +kernel
/-- Miyamoto outside the range of `table_1000` (1009 is a prime, 1 mod 4). -/
example : route2000OK [] [] 1009 (.miyamoto 1009 1) = false := by decide +kernel

end T3
end HC
