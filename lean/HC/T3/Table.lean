/-
The table and the skew table.

HEADLINES: `table_200`, `table_500`, `skew_table_200`.

The proofs of the headline theorems are one line of glue over the general statements. The only data are the route
lists below: they are
re-checked by the kernel (`coverB … = true` by `decide +kernel`), so an error in them fails the build and
cannot make a false theorem.




-/
import HC.T3.Dispatch
import HC.T3.Certs

namespace HC
namespace T3

/-- Routes for the odd `q = 1, 3, …, 49` (25 entries, `4q ≤ 200`), from
`4q - 1` and `2q - 1` (prime, prime power, or neither). Prime-power entries: q = 7 (27 = 3³, Paley I),
q = 13 (25 = 5², Paley II), q = 25 (49 = 7², Paley II). The five `.cert` entries are q = 23, 29, 39, 43,
47, i.e. exactly `L200`. -/
def R200 : List Route :=
  [ .paleyI 3 1,    -- q = 1:   3
    .paleyI 11 1,   -- q = 3:   11
    .paleyI 19 1,   -- q = 5:   19
    .paleyI 3 3,    -- q = 7:   27 = 3^3   (also Paley II with 13)
    .paleyII 17 1,  -- q = 9:   35 = 5·7;  17
    .paleyI 43 1,   -- q = 11:  43
    .paleyII 5 2,   -- q = 13:  51 = 3·17; 25 = 5^2
    .paleyI 59 1,   -- q = 15:  59
    .paleyI 67 1,   -- q = 17:  67
    .paleyII 37 1,  -- q = 19:  75;        37
    .paleyI 83 1,   -- q = 21:  83
    .cert,          -- q = 23:  91 = 7·13; 45 = 3^2·5   -> 92
    .paleyII 7 2,   -- q = 25:  99;        49 = 7^2
    .paleyI 107 1,  -- q = 27:  107
    .cert,          -- q = 29:  115 = 5·23; 57 = 3·19  -> 116
    .paleyII 61 1,  -- q = 31:  123 = 3·41; 61
    .paleyI 131 1,  -- q = 33:  131
    .paleyI 139 1,  -- q = 35:  139
    .paleyII 73 1,  -- q = 37:  147 = 3·7^2; 73
    .cert,          -- q = 39:  155 = 5·31; 77 = 7·11  -> 156
    .paleyI 163 1,  -- q = 41:  163
    .cert,          -- q = 43:  171 = 3^2·19; 85 = 5·17 -> 172
    .paleyI 179 1,  -- q = 45:  179
    .cert,          -- q = 47:  187 = 11·17; 93 = 3·31 -> 188
    .paleyII 97 1 ] -- q = 49:  195 = 3·5·13; 97

/-- The kernel accepts the cover for N = 200. -/
theorem cover200 : coverB 200 L200 R200 = true := by decide +kernel

/-- **HEADLINE.** For every `k ≥ 1` with `4k ≤ 200`, there is an integer Hadamard matrix of order
`4k`. -/
theorem table_200 : ∀ k : ℕ, 0 < k → 4 * k ≤ 200 → HasOrder (4 * k) :=
  table_of_odd 200 (odd_dispatch 200 L200 R200 certs200 cover200)

/-- Routes for the odd q = 1, 3, ..., 125 (63 entries)
(Paley I first, then Paley II, then certificate). -/
def R500 : List Route :=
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
    .paleyI 499 1 ]  -- q = 125: 499 = 499^1

/-- The kernel accepts the cover for N = 500. -/
theorem cover500 : coverB 500 L500 R500 = true := by decide +kernel

/-- **MILESTONE.** For every `k ≥ 1` with `4k ≤ 500`, there is an integer Hadamard matrix of
order `4k`. -/


theorem table_500 : ∀ k : ℕ, 0 < k → 4 * k ≤ 500 → HasOrder (4 * k) :=
  table_of_odd 500 (odd_dispatch 500 L500 R500 certs500 cover500)

/-- Skew routes for odd `q ≤ 49`: Paley I where `4q - 1` is a prime power, else a skew certificate.
The twelve `.cert` entries are exactly `LS200`. -/
def RS200 : List Route :=
  [ .paleyI 3 1, .paleyI 11 1, .paleyI 19 1, .paleyI 3 3,  -- q = 1, 3, 5, 7
    .cert,                                                -- q = 9   -> 36
    .paleyI 43 1,                                         -- q = 11
    .cert,                                                -- q = 13  -> 52
    .paleyI 59 1, .paleyI 67 1,                           -- q = 15, 17
    .cert,                                                -- q = 19  -> 76
    .paleyI 83 1,                                         -- q = 21
    .cert, .cert,                                         -- q = 23, 25 -> 92, 100
    .paleyI 107 1,                                        -- q = 27
    .cert, .cert,                                         -- q = 29, 31 -> 116, 124
    .paleyI 131 1, .paleyI 139 1,                         -- q = 33, 35
    .cert, .cert,                                         -- q = 37, 39 -> 148, 156
    .paleyI 163 1,                                        -- q = 41
    .cert,                                                -- q = 43  -> 172
    .paleyI 179 1,                                        -- q = 45
    .cert, .cert ]                                        -- q = 47, 49 -> 188, 196

/-- The kernel accepts the skew cover for N = 200. -/
theorem skewCover200 : skewCoverB 200 LS200 RS200 = true := by decide +kernel

/-- **SKEW TABLE.**
For every `k ≥ 1` with `4k ≤ 200`, there is a skew Hadamard matrix of order `4k`. -/
theorem skew_table_200 : ∀ k : ℕ, 0 < k → 4 * k ≤ 200 → HasSkewOrder (4 * k) :=
  skew_table_of_odd 200 (skew_odd_dispatch 200 LS200 RS200 skewCerts200 skewCover200)

/-! ### Non-vacuity: the headline gives real, non-trivial orders. -/

/-- The smallest sporadic order. -/
example : HasOrder 92 := table_200 23 (by norm_num) (by norm_num)
/-- The top of the range: 200 = 2 · 100, Paley II over GF(49), then doubling. -/
example : HasOrder 200 := table_200 50 (by norm_num) (by norm_num)
/-- A prime-power order: 52 (Paley II over GF(25)). -/
example : HasOrder 52 := table_200 13 (by norm_num) (by norm_num)

/-! ### Negative controls -/

/-- Remove 92 from the certificate list: the cover must fail (q = 23 has route `.cert`). -/
example : coverB 200 [116, 156, 172, 188] R200 = false := by decide +kernel
/-- Range guard: the routes stop at q = 49, so N = 204 (q = 51) is rejected. -/
example : coverB 204 L200 R200 = false := by decide +kernel
/-- Bad witness: q = 23 with Paley I over "GF(91)" (91 = 7 · 13 is not prime). -/
example : coverB 200 L200 (R200.set 11 (.paleyI 91 1)) = false := by decide +kernel
/-- Bad exponent: q = 13 with `5 ^ 3 = 125 ≠ 25`. -/
example : coverB 200 L200 (R200.set 6 (.paleyII 5 3)) = false := by decide +kernel
/-- Skew: a Paley II route is not accepted (q = 9, 17 = 2·9 - 1 prime). -/
example : skewCoverB 200 LS200 (RS200.set 4 (.paleyII 17 1)) = false := by decide +kernel

/-- N = 500: remove 476 from the certificate list, the cover fails (q = 119 has route `.cert`). -/
example : coverB 500 (L500.erase 476) R500 = false := by decide +kernel
/-- N = 500 range guard: the routes stop at q = 125, so N = 508 (q = 127) is rejected. -/
example : coverB 508 L500 R500 = false := by decide +kernel
/-- Non-vacuity at N = 500: the largest certificate order and the top of the range. -/
example : HasOrder 476 := table_500 119 (by norm_num) (by norm_num)
example : HasOrder 500 := table_500 125 (by norm_num) (by norm_num)

/- Type traps: `0 < k` (k = 0 gives a vacuous Fin 0 matrix); `4 * k` in ℕ; the bound is a numeral.
-/


end T3
end HC
