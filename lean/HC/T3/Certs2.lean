/-
Extension of HC/T3/Certs.lean (same style).
One certificate per odd-part order that neither Paley I nor Paley II gives:
* plain, N = 1000 (41): the 18 orders of `L500` + 23 more from 508 to 996;
* skew,  N = 352  (23): the 12 orders of `LS200` + 11 more from 204 to 340 (292 was already in Cert/C292.lean).
The skew certificates of orders 364, 372, 388 and 396 stay imported, each with its own theorem; the table does not use them.

Certificate files: C<order>, S<order> (four circulants, HC/T3/Checker.lean); F<order>, FS<order> (all rows of the
matrix, HC/T3/FullCheck.lean). Sources are in the header of each file and in CREDITS.md.
-/
import HC.T3.Certs
import HC.T3.Cert.C508
import HC.T3.Cert.C532
import HC.T3.Cert.F596
import HC.T3.Cert.C604
import HC.T3.Cert.C612
import HC.T3.Cert.C652
import HC.T3.Cert.F668
import HC.T3.Cert.F716
import HC.T3.Cert.C732
import HC.T3.Cert.C756
import HC.T3.Cert.C764
import HC.T3.Cert.F772
import HC.T3.Cert.C836
import HC.T3.Cert.C852
import HC.T3.Cert.C876
import HC.T3.Cert.C892
import HC.T3.Cert.F932
import HC.T3.Cert.C940
import HC.T3.Cert.C956
import HC.T3.Cert.C964
import HC.T3.Cert.C980
import HC.T3.Cert.C988
import HC.T3.Cert.C996
import HC.T3.Cert.S204
import HC.T3.Cert.S220
import HC.T3.Cert.S236
import HC.T3.Cert.S260
import HC.T3.Cert.S268
import HC.T3.Cert.S276
import HC.T3.Cert.S300
import HC.T3.Cert.S316
import HC.T3.Cert.FS324
import HC.T3.Cert.FS340
import HC.T3.Cert.S364
import HC.T3.Cert.S372
import HC.T3.Cert.S388
import HC.T3.Cert.S396

namespace HC
namespace T3

/-! ### Plain certificates, N = 1000 -/

/-- The certificate list for N = 1000: `L500` and the added orders. -/
def L1000 : List ℕ :=
  [92, 116, 156, 172, 188, 236, 260, 268, 292, 324, 356, 372, 404, 412, 428, 436, 452, 476, 508,
   532, 596, 604, 612, 652, 668, 716, 732, 756, 764, 772, 836, 852, 876, 892, 932, 940, 956, 964,
   980, 988, 996]

/-- Every order in `L1000` exists. -/
theorem certs1000 : ∀ m ∈ L1000, HasOrder m := by
  simp only [L1000, List.forall_mem_cons]
  exact ⟨cert_92, cert_116, cert_156, cert_172, cert_188, cert_236, cert_260, cert_268, cert_292,
    cert_324, cert_356, cert_372, cert_404, cert_412, cert_428, cert_436, cert_452, cert_476,
    cert_508, cert_532, cert_596, cert_604, cert_612, cert_652, cert_668, cert_716, cert_732,
    cert_756, cert_764, cert_772, cert_836, cert_852, cert_876, cert_892, cert_932, cert_940,
    cert_956, cert_964, cert_980, cert_988, cert_996, List.forall_mem_nil _⟩

/-- The added list starts with the old one. -/
example : L1000.take L500.length = L500 := by decide +kernel

/-! ### Skew certificates, N = 352 -/

/-- The skew certificate list for N = 352: `LS200` and the added orders. -/
def LS352 : List ℕ :=
  [36, 52, 76, 92, 100, 116, 124, 148, 156, 172, 188, 196, 204, 220, 236, 260, 268, 276, 292, 300,
   316, 324, 340]

/-- Every order in `LS352` has a skew Hadamard matrix. -/
theorem skewCerts352 : ∀ m ∈ LS352, HasSkewOrder m := by
  simp only [LS352, List.forall_mem_cons]
  exact ⟨skewCert_36, skewCert_52, skewCert_76, skewCert_92, skewCert_100, skewCert_116, skewCert_124,
    skewCert_148, skewCert_156, skewCert_172, skewCert_188, skewCert_196, skewCert_204,
    skewCert_220, skewCert_236, skewCert_260, skewCert_268, skewCert_276, skewCert_292,
    skewCert_300, skewCert_316, skewCert_324, skewCert_340, List.forall_mem_nil _⟩

/-- The added list starts with the old one. -/
example : LS352.take LS200.length = LS200 := by decide +kernel

end T3
end HC
