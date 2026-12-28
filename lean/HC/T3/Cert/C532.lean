/-
Certificate for order 532 = 4 * 133, with 133 = 19 * 7. The order was known before this file. The paper of H. Kharaghani,
A. Mohammadian, B. Tayfeh-Rezaie and V. Zaitsev (arXiv:2605.08661, section 2.3) has its own quadruple of length 133, which
this library does not use. Hadamard matrices are known at every order below 2000 divisible by 4 (arXiv:2610.27175v3, p. 2).
The matrix is assembled from base sequences BS(10,9) printed by D. Z. Djokovic (arXiv:1002.1414, Table 3) and the Williamson
matrices of order 7 of R. J. Turyn (1972, q = 13). They are combined by the classical theorem of Cooper and Wallis, and the
four circulants go into the Goethals-Seidel array. None of these ingredients is ours.
Source of the T-sequences (length 19, from base sequences BS(10,9)): D. Z. Djokovic, Classification of base sequences
BS(n+1,n), arXiv:1002.1414v3, Table 3, n = 9, item 1, printed code `01235 ; 66450`; the code was read through a page reader
on 28 Dec 2026 (ar5iv rendering, so no PDF page number). It is the code of order 1900 (HC/T3/Cert/G1900.lean). Licence of the
paper: arXiv non-exclusive distribution licence 1.0; only the short printed codes were typed, with credit.
Williamson matrices of order 7: Turyn's set S, S, I+R, -I+R of order (q+1)/2 with q = 13. We recomputed R and S from GF(q^2).
Source for their existence: R. J. Turyn, J. Combin. Theory A 12 (1972) 319-321, not read; read as stated in E. Spence,
J. Austral. Math. Soc. A 24 (1977) 252-256, p. 254. R and S are the symmetric circulants of J. M. Goethals and J. J. Seidel
(Canad. J. Math. 19 (1967) 1001-1010, not read); the class is credited by Spence to Turyn (1972) and Whiteman (1973).
Formula: a = T1W1+T2W2+T3W3+T4W4, b = -T1W2+T2W1+T3W4-T4W3, c = -T1W3-T2W4+T3W1+T4W2, d = -T1W4+T2W3-T3W2+T4W1, on Z/133
read as x -> (x mod 19, x mod 7). Theorem of J. Cooper and J. Wallis, A construction for Hadamard arrays, Bull. Austral.
Math. Soc. 7 (1972) 269-277 (not read), as stated in the survey arXiv:2610.27175v3, p. 7; the survey does not print the
formula, which a script checked on this data. Base sequences give T-sequences by a classical map, credited there to Cooper
and Wallis and to R. J. Turyn (1974).
Only the assembly by script, the recomputation of R and S and the check are ours. They are not new mathematics.
Masks: bit x set iff entry x is -1. A script of ours built the matrix of the library's theorem from these four sequences. Its
text form (one + or - per entry, one row per line) has sha256
6a2369385f4052bf228e54053f155c5a955759a4412047ca85616a9a90de0502.
This comparison is a script's, not a theorem.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = -+-++-+-+---+-++-++-+--+---+-++-++++------++----+++------+--+++-+---+++++++-+-+++--+-++---+---+--++-----+++++-+------+--+---++--+-+-- -/
def mA532 : ℕ := 9122323654246950261618851889491502247589
/-- b = +---+--------+--++++--++-+---+++-+-+--++-++++-+-+--+-++-+-+--+++++--+-++--+--++-+-+++++-+++-+-++++---+-++-+----++-++------+-++-+++--- -/
def mB532 : ℕ := 9628857391065410986074270882413826596846
/-- c = -------+-------++++--+++++--++--+-++-+++-+---++-+-++--+-+--+-+----+--+++-+++---+-+-------++--+++--++-++---+-+---+--+++++--++-+----++- -/
def mC532 : ℕ := 6745868010410439529310840650289154391935
/-- d = +-+-++-+-+++--+++----++--++-+-+-+++++-++++-+--++-++++-++------+++--++++--+---++++--+++++-+-----+-+--++--++--++---+-+-+-+-++-+---+-+-+ -/
def mD532 : ℕ := 3712979291352270972941340408342705484106

/-- There is a Hadamard matrix of order 532 = 4 · 133. -/
theorem cert_532 : HasOrder 532 :=
  gsCheck_sound 133 mA532 mB532 mC532 mD532 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 133 mA532 9628857391065410986074270882413826596838 mC532 mD532 = false := by decide +kernel

end T3
end HC
