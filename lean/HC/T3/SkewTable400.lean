/-
The skew table up to 400: `skew_table_400` (skew Hadamard matrices, every order 4k up to 400).

Same method as HC/T3/Table2.lean, which has the table up to 352. The only new certificate is 356. Its data, in HC/T3/Cert/S356.lean, are
those of V. Russo and T. Vincent (CC BY 4.0, see CREDITS.md). The kernel checks the route list again (`decide +kernel`).
-/
import HC.T3.Table2
import HC.T3.Cert.S356

namespace HC
namespace T3

/-- The skew certificate list for N = 400: `LS200` and the new orders. -/
def LS400 : List ℕ :=
  [36, 52, 76, 92, 100, 116, 124, 148, 156, 172, 188, 196, 204, 220, 236, 260, 268, 276, 292, 300,
   316, 324, 340, 356, 364, 372, 388, 396]

/-- Every order in `LS400` has a skew Hadamard matrix. -/
theorem skewCerts400 : ∀ m ∈ LS400, HasSkewOrder m := by
  simp only [LS400, List.forall_mem_cons]
  exact ⟨skewCert_36, skewCert_52, skewCert_76, skewCert_92, skewCert_100, skewCert_116, skewCert_124,
    skewCert_148, skewCert_156, skewCert_172, skewCert_188, skewCert_196, skewCert_204,
    skewCert_220, skewCert_236, skewCert_260, skewCert_268, skewCert_276, skewCert_292,
    skewCert_300, skewCert_316, skewCert_324, skewCert_340, skewCert_356, skewCert_364,
    skewCert_372, skewCert_388, skewCert_396, List.forall_mem_nil _⟩

/-- The list starts with the list of the table up to 352. -/
example : LS400.take LS352.length = LS352 := by decide +kernel

/-- Skew routes for the odd q = 1, 3, ..., 99 (50 entries)
(Paley I, else skew certificate). -/
def RS400 : List Route :=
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
    .paleyI 347 1,  -- q = 87: 347 = 347^1
    .cert,  -- q = 89: skew certificate 356
    .cert,  -- q = 91: skew certificate 364
    .cert,  -- q = 93: skew certificate 372
    .paleyI 379 1,  -- q = 95: 379 = 379^1
    .cert,  -- q = 97: skew certificate 388
    .cert ]  -- q = 99: skew certificate 396

/-- The kernel accepts the skew cover for N = 400. -/
theorem skewCover400 : skewCoverB 400 LS400 RS400 = true := by decide +kernel

/-- **SKEW HEADLINE.** For every `k ≥ 1` with `4k ≤ 400`, there is a skew Hadamard matrix of
order `4k`. -/
theorem skew_table_400 : ∀ k : ℕ, 0 < k → 4 * k ≤ 400 → HasSkewOrder (4 * k) :=
  skew_table_of_odd 400 (skew_odd_dispatch 400 LS400 RS400 skewCerts400 skewCover400)

/-- The order that this file adds data for. -/
example : HasSkewOrder 356 := skew_table_400 89 (by norm_num) (by norm_num)
/-- The largest skew certificate order and the top of the range. -/
example : HasSkewOrder 396 := skew_table_400 99 (by norm_num) (by norm_num)
example : HasSkewOrder 400 := skew_table_400 100 (by norm_num) (by norm_num)

/-! ### Negative controls (same `decide +kernel` as the cover) -/

/-- Skew: remove 356 from the list, the cover fails (q = 89 has route `.cert`). -/
example : skewCoverB 400 (LS400.erase 356) RS400 = false := by decide +kernel
/-- Skew range guard: the routes stop at q = 99, so N = 404 (q = 101) is rejected. -/
example : skewCoverB 404 LS400 RS400 = false := by decide +kernel
/-- Skew: a Paley II route is not accepted (q = 51, 101 = 2 · 51 - 1 prime). -/
example : skewCoverB 400 LS400 (RS400.set 25 (.paleyII 101 1)) = false := by decide +kernel

/-! ### Axioms -/

/-- info: 'HC.T3.skew_table_400' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skew_table_400

end T3
end HC
