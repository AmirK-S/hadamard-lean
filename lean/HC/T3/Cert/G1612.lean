/-
Order 1612 = 4 * 403, n = 13 * 31. This order is classical and known. Hadamard matrices are known at every order
below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(7,6) printed by D. Z. Djokovic (arXiv:1002.1414, Table 2) and the
Williamson matrices of order 31 of R. J. Turyn (1972, q = 61). They are combined by the classical theorem of Cooper
and Wallis, and the four circulants go into the Goethals-Seidel array. Order 1612 is a classical, known order, and
none of these ingredients is ours.
Source of the T-sequences (length 13, from base sequences BS(7,6)): D. Z. Djokovic, Classification of base
sequences BS(n+1,n), arXiv:1002.1414v3, Table 2, n = 6, item 1, printed code `0612 ; 127`; the code was read
through a page reader on 28 Dec 2026 (ar5iv rendering, so no PDF page number). Licence of the paper: arXiv
non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 31: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 61, R and S computed from
GF(q^2). Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in
E. Spence, J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M.
Goethals and J. J. Seidel (Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn
(1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on
Z/403 read as x -> (x mod 13, x mod 31). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays,
Bull. Austral. Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey
does not print the formula, which a script checked on this data. Base sequences give T-sequences by a classical map,
credited there to Cooper and Wallis and to R. J. Turyn (1974).
A script of ours assembled the four sequences. Only the assembly by script, the small recomputations named above and
the check are ours. They are not new mathematics. The array is Goethals and Seidel's (HC/GoethalsSeidel.lean),
through the checker of HC/T3/Checker.lean.
Theorem `HC.T3.cert_1612_gs : HasOrder 1612` (a Hadamard matrix of order 1612 exists).
Data: four sign sequences a, b, c, d on Z/403 as masks (bit x set iff entry x is -1).
A script of ours built the matrix of the library's theorem from these four sequences. Its text form (one + or - per
entry, one row per line) has sha256
4abd25f1360948b3db6d96cf2d10351b93597fab1e6f62e6df832b0810363431.
This comparison is a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA1612 : ℕ :=
  17352607916213966817234386639272723193496997281356332060891121776364740319685447023815934763832900707615151562164400225453
/-- Sequence b. -/
def mB1612 : ℕ :=
  14097149808467218731757600193002880734573733858087475081935396927262176967150618278740822432002359023873989109628506739610
/-- Sequence c. -/
def mC1612 : ℕ :=
  9039845012160931596040311818040736701299020788647150918110425237853704756945888090853886173168628283456996079445630960281
/-- Sequence d. -/
def mD1612 : ℕ :=
  19871991066706108843668257690827558119495118018525713346523191387386778638025550048062735065836205808968317329510395531856

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g1612_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 403 mA1612 (lo + j + 1) + agree 403 mB1612 (lo + j + 1) + agree 403 mC1612 (lo + j + 1) + agree 403 mD1612 (lo + j + 1) == 2 * 403

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g1612_join {lo len c : ℕ} (h : lagsOK 403 mA1612 mB1612 mC1612 mD1612 lo = true) (hp : g1612_piece lo len = true) (hc : c = lo + len) :
    lagsOK 403 mA1612 mB1612 mC1612 mD1612 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g1612_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 403 mA1612 mB1612 mC1612 mD1612 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g1612_lags0 : g1612_piece 0 83 = true := by decide +kernel
theorem g1612_lags1 : g1612_piece 83 83 = true := by decide +kernel
theorem g1612_lags2 : g1612_piece 166 35 = true := by decide +kernel
theorem g1612_upto0 : lagsOK 403 mA1612 mB1612 mC1612 mD1612 83 = true := g1612_join (lo := 0) rfl g1612_lags0 rfl
theorem g1612_upto1 : lagsOK 403 mA1612 mB1612 mC1612 mD1612 166 = true := g1612_join (lo := 83) g1612_upto0 g1612_lags1 rfl
theorem g1612_upto2 : lagsOK 403 mA1612 mB1612 mC1612 mD1612 201 = true := g1612_join (lo := 166) g1612_upto1 g1612_lags2 rfl
theorem g1612_guard : ((403 != 0) && maskOK 403 mA1612 && maskOK 403 mB1612 && maskOK 403 mC1612 && maskOK 403 mD1612) = true := by decide +kernel

/-- There is a Hadamard matrix of order 1612 (classical order; other people's ingredients, Goethals-Seidel array). -/
theorem cert_1612_gs : HasOrder 1612 :=
  gsCheck_sound 403 mA1612 mB1612 mC1612 mD1612 ((Bool.and_eq_true _ _).mpr ⟨g1612_guard, g1612_upto2⟩)

/-- Negative control: entry 1 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 403 (mA1612 ^^^ 2 ^ 1) mB1612 mC1612 mD1612 = false := by decide +kernel

end T3
end HC
