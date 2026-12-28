/-
Order 1196 = 4 * 299, n = 23 * 13. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(12,11) printed by D. Z. Djokovic (arXiv:1002.1414, Table 5) and the
Williamson matrices of order 13 of R. J. Turyn (1972, q = 25). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1196 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 23, from base sequences BS(12,11)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 5, n = 11, item 1, printed code `011823 ; 661422`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 13: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 25, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/299 read as x -> (x mod 23, x mod 13). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1196_gs : HasOrder 1196` (a Hadamard matrix of order 1196 exists).
Data: four sign sequences a, b, c, d on Z/299 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
dd58f51716495104cc2ca194fe1b9744cdb0938f454417b0d0c4a5f974c19bdf.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1196 : ℕ :=
  648364571684731260301014406465643095484020244503175178500994967606712441299634136554767066
/-- Sequence b. -/
def mB1196 : ℕ :=
  755813957605845808600781978707054194601828020882608031181571866413031331551598428829918645
/-- Sequence c. -/
def mC1196 : ℕ :=
  300850996772271900534070601347647422353718069598472682018004201111600320126177897635663883
/-- Sequence d. -/
def mD1196 : ℕ :=
  681942395129088412913228470475782810010960145520550947616850492108524761434873383379806362

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1196_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 299 mA1196 (lo + j + 1) + agree 299 mB1196 (lo + j + 1) + agree 299 mC1196 (lo + j + 1) + agree 299 mD1196 (lo + j + 1) == 2 * 299

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1196_join {lo len c : ℕ} (h : lagsOK 299 mA1196 mB1196 mC1196 mD1196 lo = true) (hp : g1196_piece lo len = true) (hc : c = lo + len) :
    lagsOK 299 mA1196 mB1196 mC1196 mD1196 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1196_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 299 mA1196 mB1196 mC1196 mD1196 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1196_lags0 : g1196_piece 0 112 = true := by decide +kernel
theorem g1196_lags1 : g1196_piece 112 37 = true := by decide +kernel
theorem g1196_upto0 : lagsOK 299 mA1196 mB1196 mC1196 mD1196 112 = true := g1196_join (lo := 0) rfl g1196_lags0 rfl
theorem g1196_upto1 : lagsOK 299 mA1196 mB1196 mC1196 mD1196 149 = true := g1196_join (lo := 112) g1196_upto0 g1196_lags1 rfl
theorem g1196_guard : ((299 != 0) && maskOK 299 mA1196 && maskOK 299 mB1196 && maskOK 299 mC1196 && maskOK 299 mD1196) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1196 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1196_gs : HasOrder 1196 :=
  gsCheck_sound 299 mA1196 mB1196 mC1196 mD1196 ((Bool.and_eq_true _ _).mpr ⟨g1196_guard, g1196_upto1⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 299 (mA1196 ^^^ 2 ^ 0) mB1196 mC1196 mD1196 = false := by decide +kernel

end T3
end HC
