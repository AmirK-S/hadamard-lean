/-
Order 1820 = 4 * 455, n = 5 * 91. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(3,2), classical (one class in Table 1 of D. Z. Djokovic,
arXiv:1002.1414), recomputed by a tiny search, and the Williamson matrices of order 91 of R. J. Turyn (1972, q =
181). They are combined by the classical theorem of Cooper and Wallis, and the four circulants go into the
Goethals-Seidel array. Order 1820 is a classical, known order, and none of these ingredients is ours.
Source of the T-sequences (length 5): base sequences BS(3,2), found by our own tiny exact search, not read from a
table. Their existence is classical: Table 1 of arXiv:1002.1414 lists one equivalence class for this n.
Williamson matrices of order 91: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 181, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/455 read as x -> (x mod 5, x mod 91). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1820_gs : HasOrder 1820` (a Hadamard matrix of order 1820 exists).
Data: four sign sequences a, b, c, d on Z/455 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
4a5df29d576b45f2ff19345afc2f3289cd0ce0ddde9eb3e619107f9fa4822f0a.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1820 : ℕ :=
  34307423856749256352551399215105206511288356068298140821794211012643328147496316063910283059228189680060637444711332986077024092285036469
/-- Sequence b. -/
def mB1820 : ℕ :=
  25667782238922389316045241899201575424549941645487235177833438560009024654854844828509655721346175811292160528435528477126846524015406038
/-- Sequence c. -/
def mC1820 : ℕ :=
  89725941452860262461208330922588746625679470480531388471869835484195148231935514536771728589723288016551333429799380761234219028974411329
/-- Sequence d. -/
def mD1820 : ℕ :=
  6491916299229426529424016886326678499804770411675770715879799889510667175107353245220988414417823569153429027976349678159466301132795356

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1820_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 455 mA1820 (lo + j + 1) + agree 455 mB1820 (lo + j + 1) + agree 455 mC1820 (lo + j + 1) + agree 455 mD1820 (lo + j + 1) == 2 * 455

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1820_join {lo len c : ℕ} (h : lagsOK 455 mA1820 mB1820 mC1820 mD1820 lo = true) (hp : g1820_piece lo len = true) (hc : c = lo + len) :
    lagsOK 455 mA1820 mB1820 mC1820 mD1820 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1820_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 455 mA1820 mB1820 mC1820 mD1820 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1820_lags0 : g1820_piece 0 73 = true := by decide +kernel
theorem g1820_lags1 : g1820_piece 73 73 = true := by decide +kernel
theorem g1820_lags2 : g1820_piece 146 73 = true := by decide +kernel
theorem g1820_lags3 : g1820_piece 219 8 = true := by decide +kernel
theorem g1820_upto0 : lagsOK 455 mA1820 mB1820 mC1820 mD1820 73 = true := g1820_join (lo := 0) rfl g1820_lags0 rfl
theorem g1820_upto1 : lagsOK 455 mA1820 mB1820 mC1820 mD1820 146 = true := g1820_join (lo := 73) g1820_upto0 g1820_lags1 rfl
theorem g1820_upto2 : lagsOK 455 mA1820 mB1820 mC1820 mD1820 219 = true := g1820_join (lo := 146) g1820_upto1 g1820_lags2 rfl
theorem g1820_upto3 : lagsOK 455 mA1820 mB1820 mC1820 mD1820 227 = true := g1820_join (lo := 219) g1820_upto2 g1820_lags3 rfl
theorem g1820_guard : ((455 != 0) && maskOK 455 mA1820 && maskOK 455 mB1820 && maskOK 455 mC1820 && maskOK 455 mD1820) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1820 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1820_gs : HasOrder 1820 :=
  gsCheck_sound 455 mA1820 mB1820 mC1820 mD1820 ((Bool.and_eq_true _ _).mpr ⟨g1820_guard, g1820_upto3⟩)

/-- Negative control: entry 3 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 455 (mA1820 ^^^ 2 ^ 3) mB1820 mC1820 mD1820 = false := by decide +kernel

end T3
end HC
