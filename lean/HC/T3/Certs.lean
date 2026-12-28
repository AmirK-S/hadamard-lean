/-
Certificates, one per sporadic order 4n (n odd); each `cert_<order>` is in its own file under `T3/Cert/`.



The form of each:

    def mA : ℕ := <n-bit literal>   -- likewise mB, mC, mD; bit x set iff entry x is -1
    theorem cert_<4n> : HasOrder <4n> := gsCheck_sound n mA mB mC mD (by decide +kernel)
    example : gsCheck n mA' mB mC mD = false := by decide +kernel   -- negative control, one bit flipped
Data must be in final GS form (four ±1 sequences of length n with PAF sum 0 off zero). Williamson, skew GS,
good-matrix and T-matrix data all convert to that form (for
good matrices: they are skew-type A with B, C, D symmetric, and GS needs no symmetry).

Sporadic lists:
* plain, N = 200 (5):  92, 116, 156, 172, 188;
* plain, N = 500 (18): the above + 236, 260, 268, 292, 324, 356, 372, 404, 412, 428, 436, 452, 476;
* skew,  N = 200 (12): 36, 52, 76, 92, 100, 116, 124, 148, 156, 172, 188, 196.
-/
import HC.T3.Checker
import HC.T3.Cert.C92
import HC.T3.Cert.C116
import HC.T3.Cert.C156
import HC.T3.Cert.C172
import HC.T3.Cert.C188
import HC.T3.Cert.C236
import HC.T3.Cert.C260
import HC.T3.Cert.C268
import HC.T3.Cert.C292
import HC.T3.Cert.C324
import HC.T3.Cert.C356
import HC.T3.Cert.C372
import HC.T3.Cert.C404
import HC.T3.Cert.C412
import HC.T3.Cert.C428
import HC.T3.Cert.C436
import HC.T3.Cert.C452
import HC.T3.Cert.C476
import HC.T3.Cert.S36
import HC.T3.Cert.S52
import HC.T3.Cert.S76
import HC.T3.Cert.S92
import HC.T3.Cert.S100
import HC.T3.Cert.S116
import HC.T3.Cert.S124
import HC.T3.Cert.S148
import HC.T3.Cert.S156
import HC.T3.Cert.S196

namespace HC
namespace T3

/-! ### Plain certificates, N = 200 (5 orders, n ≤ 47)

`cert_92`, `cert_116`, `cert_156`, `cert_172`, `cert_188` are proved in
HC/T3/Cert/C<order>.lean, one file per order, by `gsCheck_sound … (by decide +kernel)`.
The same files prove `skewCert_172` and `skewCert_188`
(`skewCheck_sound`; the first row for n = 43 and 47 is of skew type, for n = 23, 29, 39 it is not). -/


/-- The certificate list for N = 200. -/
def L200 : List ℕ := [92, 116, 156, 172, 188]

/-- Every order in `L200` exists. -/
theorem certs200 : ∀ m ∈ L200, HasOrder m := by
  simp only [L200, List.forall_mem_cons]
  exact ⟨cert_92, cert_116, cert_156, cert_172, cert_188, List.forall_mem_nil _⟩

/-! ### Plain certificates, extra orders for N = 500 (13 more, n ≤ 119).



All 13 (`cert_236` … `cert_476`) are proved in HC/T3/Cert/C<order>.lean,
with `skewCert_292` and
`skewCert_436` (first row of skew type). 476 is a Cooper-Wallis case, but the data are four circulants of
length 119, so `gsCheck` applies as for the others. -/


/-- The certificate list for N = 500. -/
def L500 : List ℕ :=
  [92, 116, 156, 172, 188, 236, 260, 268, 292, 324, 356, 372, 404, 412, 428, 436, 452, 476]

/-- Every order in `L500` exists. -/
theorem certs500 : ∀ m ∈ L500, HasOrder m := by
  simp only [L500, List.forall_mem_cons]
  exact ⟨cert_92, cert_116, cert_156, cert_172, cert_188, cert_236, cert_260, cert_268, cert_292,
    cert_324, cert_356, cert_372, cert_404, cert_412, cert_428, cert_436, cert_452, cert_476,
    List.forall_mem_nil _⟩

/-! ### Skew certificates, N = 200 (12 orders, n ≤ 49). Proof of each:
 `skewCheck_sound n mA mB mC mD (by decide +kernel)`.

The 10 remaining skew certificates are proved in HC/T3/Cert/S<order>.lean by
`skewCheck_sound`;
`skewCert_172`, `skewCert_188` are in C172.lean, C188.lean. -/


/-- The skew certificate list for N = 200. -/
def LS200 : List ℕ := [36, 52, 76, 92, 100, 116, 124, 148, 156, 172, 188, 196]

/-- Every order in `LS200` has a skew Hadamard matrix. -/
theorem skewCerts200 : ∀ m ∈ LS200, HasSkewOrder m := by
  simp only [LS200, List.forall_mem_cons]
  exact ⟨skewCert_36, skewCert_52, skewCert_76, skewCert_92, skewCert_100, skewCert_116,
    skewCert_124, skewCert_148, skewCert_156, skewCert_172, skewCert_188, skewCert_196,
    List.forall_mem_nil _⟩

end T3
end HC
