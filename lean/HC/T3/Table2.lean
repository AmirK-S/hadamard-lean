/-
Extension of HC/T3/Table.lean (same method).

HEADLINES: `table_1000` (Hadamard matrices, every order 4k up to 1000) and `skew_table_352` (skew Hadamard
matrices, every order 4k up to 352).

Proofs: one line of glue over Dispatch.lean, Reduction.lean and Certs2.lean. The route lists are
data; the kernel re-checks them (`decide +kernel`), so an error in them fails the
build and cannot make a false theorem.
-/
import HC.T3.Dispatch
import HC.T3.Certs2

namespace HC
namespace T3

/-- Routes for the odd q = 1, 3, ..., 249 (125 entries)
(Paley I first, then Paley II, then certificate). -/
def R1000 : List Route :=
  [ .paleyI 3 1,  -- q = 1: 3 = 3^1
    .paleyI 11 1,  -- q = 3: 11 = 11^1
    .paleyI 19 1,  -- q = 5: 19 = 19^1
    .paleyI 3 3,  -- q = 7: 27 = 3^3
    .paleyII 17 1,  -- q = 9: 17 = 17^1
    .paleyI 43 1,  -- q = 11: 43 = 43^1
    .paleyII 5 2,  -- q = 13: 25 = 5^2
    .paleyI 59 1,  -- q = 15: 59 = 59^1
    .paleyI 67 1,  -- q = 17: 67 = 67^1
    .paleyII 37 1,  -- q = 19: 37 = 37^1
    .paleyI 83 1,  -- q = 21: 83 = 83^1
    .cert,  -- q = 23: certificate 92
    .paleyII 7 2,  -- q = 25: 49 = 7^2
    .paleyI 107 1,  -- q = 27: 107 = 107^1
    .cert,  -- q = 29: certificate 116
    .paleyII 61 1,  -- q = 31: 61 = 61^1
    .paleyI 131 1,  -- q = 33: 131 = 131^1
    .paleyI 139 1,  -- q = 35: 139 = 139^1
    .paleyII 73 1,  -- q = 37: 73 = 73^1
    .cert,  -- q = 39: certificate 156
    .paleyI 163 1,  -- q = 41: 163 = 163^1
    .cert,  -- q = 43: certificate 172
    .paleyI 179 1,  -- q = 45: 179 = 179^1
    .cert,  -- q = 47: certificate 188
    .paleyII 97 1,  -- q = 49: 97 = 97^1
    .paleyII 101 1,  -- q = 51: 101 = 101^1
    .paleyI 211 1,  -- q = 53: 211 = 211^1
    .paleyII 109 1,  -- q = 55: 109 = 109^1
    .paleyI 227 1,  -- q = 57: 227 = 227^1
    .cert,  -- q = 59: certificate 236
    .paleyI 3 5,  -- q = 61: 243 = 3^5
    .paleyI 251 1,  -- q = 63: 251 = 251^1
    .cert,  -- q = 65: certificate 260
    .cert,  -- q = 67: certificate 268
    .paleyII 137 1,  -- q = 69: 137 = 137^1
    .paleyI 283 1,  -- q = 71: 283 = 283^1
    .cert,  -- q = 73: certificate 292
    .paleyII 149 1,  -- q = 75: 149 = 149^1
    .paleyI 307 1,  -- q = 77: 307 = 307^1
    .paleyII 157 1,  -- q = 79: 157 = 157^1
    .cert,  -- q = 81: certificate 324
    .paleyI 331 1,  -- q = 83: 331 = 331^1
    .paleyII 13 2,  -- q = 85: 169 = 13^2
    .paleyI 347 1,  -- q = 87: 347 = 347^1
    .cert,  -- q = 89: certificate 356
    .paleyII 181 1,  -- q = 91: 181 = 181^1
    .cert,  -- q = 93: certificate 372
    .paleyI 379 1,  -- q = 95: 379 = 379^1
    .paleyII 193 1,  -- q = 97: 193 = 193^1
    .paleyII 197 1,  -- q = 99: 197 = 197^1
    .cert,  -- q = 101: certificate 404
    .cert,  -- q = 103: certificate 412
    .paleyI 419 1,  -- q = 105: 419 = 419^1
    .cert,  -- q = 107: certificate 428
    .cert,  -- q = 109: certificate 436
    .paleyI 443 1,  -- q = 111: 443 = 443^1
    .cert,  -- q = 113: certificate 452
    .paleyII 229 1,  -- q = 115: 229 = 229^1
    .paleyI 467 1,  -- q = 117: 467 = 467^1
    .cert,  -- q = 119: certificate 476
    .paleyII 241 1,  -- q = 121: 241 = 241^1
    .paleyI 491 1,  -- q = 123: 491 = 491^1
    .paleyI 499 1,  -- q = 125: 499 = 499^1
    .cert,  -- q = 127: certificate 508
    .paleyII 257 1,  -- q = 129: 257 = 257^1
    .paleyI 523 1,  -- q = 131: 523 = 523^1
    .cert,  -- q = 133: certificate 532
    .paleyII 269 1,  -- q = 135: 269 = 269^1
    .paleyI 547 1,  -- q = 137: 547 = 547^1
    .paleyII 277 1,  -- q = 139: 277 = 277^1
    .paleyI 563 1,  -- q = 141: 563 = 563^1
    .paleyI 571 1,  -- q = 143: 571 = 571^1
    .paleyII 17 2,  -- q = 145: 289 = 17^2
    .paleyI 587 1,  -- q = 147: 587 = 587^1
    .cert,  -- q = 149: certificate 596
    .cert,  -- q = 151: certificate 604
    .cert,  -- q = 153: certificate 612
    .paleyI 619 1,  -- q = 155: 619 = 619^1
    .paleyII 313 1,  -- q = 157: 313 = 313^1
    .paleyII 317 1,  -- q = 159: 317 = 317^1
    .paleyI 643 1,  -- q = 161: 643 = 643^1
    .cert,  -- q = 163: certificate 652
    .paleyI 659 1,  -- q = 165: 659 = 659^1
    .cert,  -- q = 167: certificate 668
    .paleyII 337 1,  -- q = 169: 337 = 337^1
    .paleyI 683 1,  -- q = 171: 683 = 683^1
    .paleyI 691 1,  -- q = 173: 691 = 691^1
    .paleyII 349 1,  -- q = 175: 349 = 349^1
    .paleyII 353 1,  -- q = 177: 353 = 353^1
    .cert,  -- q = 179: certificate 716
    .paleyII 19 2,  -- q = 181: 361 = 19^2
    .cert,  -- q = 183: certificate 732
    .paleyI 739 1,  -- q = 185: 739 = 739^1
    .paleyII 373 1,  -- q = 187: 373 = 373^1
    .cert,  -- q = 189: certificate 756
    .cert,  -- q = 191: certificate 764
    .cert,  -- q = 193: certificate 772
    .paleyII 389 1,  -- q = 195: 389 = 389^1
    .paleyI 787 1,  -- q = 197: 787 = 787^1
    .paleyII 397 1,  -- q = 199: 397 = 397^1
    .paleyII 401 1,  -- q = 201: 401 = 401^1
    .paleyI 811 1,  -- q = 203: 811 = 811^1
    .paleyII 409 1,  -- q = 205: 409 = 409^1
    .paleyI 827 1,  -- q = 207: 827 = 827^1
    .cert,  -- q = 209: certificate 836
    .paleyII 421 1,  -- q = 211: 421 = 421^1
    .cert,  -- q = 213: certificate 852
    .paleyI 859 1,  -- q = 215: 859 = 859^1
    .paleyII 433 1,  -- q = 217: 433 = 433^1
    .cert,  -- q = 219: certificate 876
    .paleyI 883 1,  -- q = 221: 883 = 883^1
    .cert,  -- q = 223: certificate 892
    .paleyII 449 1,  -- q = 225: 449 = 449^1
    .paleyI 907 1,  -- q = 227: 907 = 907^1
    .paleyII 457 1,  -- q = 229: 457 = 457^1
    .paleyII 461 1,  -- q = 231: 461 = 461^1
    .cert,  -- q = 233: certificate 932
    .cert,  -- q = 235: certificate 940
    .paleyI 947 1,  -- q = 237: 947 = 947^1
    .cert,  -- q = 239: certificate 956
    .cert,  -- q = 241: certificate 964
    .paleyI 971 1,  -- q = 243: 971 = 971^1
    .cert,  -- q = 245: certificate 980
    .cert,  -- q = 247: certificate 988
    .cert ]  -- q = 249: certificate 996

/-- The kernel accepts the cover for N = 1000. -/
theorem cover1000 : coverB 1000 L1000 R1000 = true := by decide +kernel

/-- **HEADLINE.** For every `k ≥ 1` with `4k ≤ 1000`, there is an integer Hadamard matrix of
order `4k`. -/
theorem table_1000 : ∀ k : ℕ, 0 < k → 4 * k ≤ 1000 → HasOrder (4 * k) :=
  table_of_odd 1000 (odd_dispatch 1000 L1000 R1000 certs1000 cover1000)

/-- Skew routes for the odd q = 1, 3, ..., 87 (44 entries)
(Paley I, else skew certificate). -/
def RS352 : List Route :=
  [ .paleyI 3 1,  -- q = 1: 3 = 3^1
    .paleyI 11 1,  -- q = 3: 11 = 11^1
    .paleyI 19 1,  -- q = 5: 19 = 19^1
    .paleyI 3 3,  -- q = 7: 27 = 3^3
    .cert,  -- q = 9: skew certificate 36
    .paleyI 43 1,  -- q = 11: 43 = 43^1
    .cert,  -- q = 13: skew certificate 52
    .paleyI 59 1,  -- q = 15: 59 = 59^1
    .paleyI 67 1,  -- q = 17: 67 = 67^1
    .cert,  -- q = 19: skew certificate 76
    .paleyI 83 1,  -- q = 21: 83 = 83^1
    .cert,  -- q = 23: skew certificate 92
    .cert,  -- q = 25: skew certificate 100
    .paleyI 107 1,  -- q = 27: 107 = 107^1
    .cert,  -- q = 29: skew certificate 116
    .cert,  -- q = 31: skew certificate 124
    .paleyI 131 1,  -- q = 33: 131 = 131^1
    .paleyI 139 1,  -- q = 35: 139 = 139^1
    .cert,  -- q = 37: skew certificate 148
    .cert,  -- q = 39: skew certificate 156
    .paleyI 163 1,  -- q = 41: 163 = 163^1
    .cert,  -- q = 43: skew certificate 172
    .paleyI 179 1,  -- q = 45: 179 = 179^1
    .cert,  -- q = 47: skew certificate 188
    .cert,  -- q = 49: skew certificate 196
    .cert,  -- q = 51: skew certificate 204
    .paleyI 211 1,  -- q = 53: 211 = 211^1
    .cert,  -- q = 55: skew certificate 220
    .paleyI 227 1,  -- q = 57: 227 = 227^1
    .cert,  -- q = 59: skew certificate 236
    .paleyI 3 5,  -- q = 61: 243 = 3^5
    .paleyI 251 1,  -- q = 63: 251 = 251^1
    .cert,  -- q = 65: skew certificate 260
    .cert,  -- q = 67: skew certificate 268
    .cert,  -- q = 69: skew certificate 276
    .paleyI 283 1,  -- q = 71: 283 = 283^1
    .cert,  -- q = 73: skew certificate 292
    .cert,  -- q = 75: skew certificate 300
    .paleyI 307 1,  -- q = 77: 307 = 307^1
    .cert,  -- q = 79: skew certificate 316
    .cert,  -- q = 81: skew certificate 324
    .paleyI 331 1,  -- q = 83: 331 = 331^1
    .cert,  -- q = 85: skew certificate 340
    .paleyI 347 1 ]  -- q = 87: 347 = 347^1

/-- The kernel accepts the skew cover for N = 352. -/
theorem skewCover352 : skewCoverB 352 LS352 RS352 = true := by decide +kernel

/-- **SKEW HEADLINE.** For every `k ≥ 1` with `4k ≤ 352`, there is a skew Hadamard matrix of
order `4k`. -/
theorem skew_table_352 : ∀ k : ℕ, 0 < k → 4 * k ≤ 352 → HasSkewOrder (4 * k) :=
  skew_table_of_odd 352 (skew_odd_dispatch 352 LS352 RS352 skewCerts352 skewCover352)

/-! ### Non-vacuity: the headlines give real, non-trivial orders. -/

/-- A full-matrix certificate order. -/
example : HasOrder 668 := table_1000 167 (by norm_num) (by norm_num)
/-- The largest certificate order. -/
example : HasOrder 996 := table_1000 249 (by norm_num) (by norm_num)
/-- The top of the range: 1000 = 2 · 500, by doubling. -/
example : HasOrder 1000 := table_1000 250 (by norm_num) (by norm_num)
/-- A skew full-matrix certificate order. -/
example : HasSkewOrder 324 := skew_table_352 81 (by norm_num) (by norm_num)
/-- The largest skew certificate order and the top of the range. -/
example : HasSkewOrder 340 := skew_table_352 85 (by norm_num) (by norm_num)
example : HasSkewOrder 352 := skew_table_352 88 (by norm_num) (by norm_num)

/-! ### Negative controls (same `decide +kernel` as the covers) -/

/-- Remove 668 from the certificate list: the cover fails (q = 167 has route `.cert`). -/
example : coverB 1000 (L1000.erase 668) R1000 = false := by decide +kernel
/-- The old list `L500` is not enough for N = 1000. -/
example : coverB 1000 L500 R1000 = false := by decide +kernel
/-- Range guard: the routes stop at q = 249, so N = 1004 (q = 251) is rejected. -/
example : coverB 1004 L1000 R1000 = false := by decide +kernel
/-- Bad witness: q = 167 with Paley I over "GF(667)" (667 = 23 · 29 is not prime). -/
example : coverB 1000 L1000 (R1000.set 83 (.paleyI 667 1)) = false := by decide +kernel
/-- Skew: remove 340 from the list, the cover fails (q = 85 has route `.cert`). -/
example : skewCoverB 352 (LS352.erase 340) RS352 = false := by decide +kernel
/-- Skew range guard: the routes stop at q = 87, so N = 356 (q = 89) is rejected. -/
example : skewCoverB 356 LS352 RS352 = false := by decide +kernel
/-- Skew: a Paley II route is not accepted (q = 51, 101 = 2 · 51 - 1 prime). -/
example : skewCoverB 352 LS352 (RS352.set 25 (.paleyII 101 1)) = false := by decide +kernel

/-! ### Axioms -/

/-- info: 'HC.T3.skew_table_352' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew_table_352

end T3
end HC
