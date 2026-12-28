/-
Order 1364 = 4 * 341, n = 11 * 31. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(6,5) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 31 of R. J. Turyn (1972, q = 61). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1364 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 11, from base sequences BS(6,5)): D. Z. Djokovic, Classification of base sequences
BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 5, item 1, printed code `016 ; 640`; the code is the one used for
order 836 (PDF p. 15). It was read again on the ar5iv page on 28 Dec 2026. Licence of the
paper: arXiv non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 31: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 61, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/341 read as x -> (x mod 11, x mod 31). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1364_gs : HasOrder 1364` (a Hadamard matrix of order 1364 exists).
Data: four sign sequences a, b, c, d on Z/341 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
bed170b94d9f536cb3e69fa0f618f74601ea2e4bfedc10a8904e8fd503c8036a.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1364 : ℕ :=
  616867330811467776176723512924478147096151915724440699576388889494287668105140362984228565609742181581
/-- Sequence b. -/
def mB1364 : ℕ :=
  1971436936952128572770162396364908381994558310157936858330984363912439073010961933921717960296975916626
/-- Sequence c. -/
def mC1364 : ℕ :=
  2245736726483707249607506806207746622654025210661869160970915043544368805423868758716889592710382977721
/-- Sequence d. -/
def mD1364 : ℕ :=
  774434327607603302208008927982805779274181787559401540305553264096524049808293023765471370128777840600

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1364_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 341 mA1364 (lo + j + 1) + agree 341 mB1364 (lo + j + 1) + agree 341 mC1364 (lo + j + 1) + agree 341 mD1364 (lo + j + 1) == 2 * 341

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1364_join {lo len c : ℕ} (h : lagsOK 341 mA1364 mB1364 mC1364 mD1364 lo = true) (hp : g1364_piece lo len = true) (hc : c = lo + len) :
    lagsOK 341 mA1364 mB1364 mC1364 mD1364 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1364_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 341 mA1364 mB1364 mC1364 mD1364 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1364_lags0 : g1364_piece 0 98 = true := by decide +kernel
theorem g1364_lags1 : g1364_piece 98 72 = true := by decide +kernel
theorem g1364_upto0 : lagsOK 341 mA1364 mB1364 mC1364 mD1364 98 = true := g1364_join (lo := 0) rfl g1364_lags0 rfl
theorem g1364_upto1 : lagsOK 341 mA1364 mB1364 mC1364 mD1364 170 = true := g1364_join (lo := 98) g1364_upto0 g1364_lags1 rfl
theorem g1364_guard : ((341 != 0) && maskOK 341 mA1364 && maskOK 341 mB1364 && maskOK 341 mC1364 && maskOK 341 mD1364) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1364 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1364_gs : HasOrder 1364 :=
  gsCheck_sound 341 mA1364 mB1364 mC1364 mD1364 ((Bool.and_eq_true _ _).mpr ⟨g1364_guard, g1364_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 341 (mA1364 ^^^ 2 ^ 0) mB1364 mC1364 mD1364 = false := by decide +kernel

end T3
end HC
