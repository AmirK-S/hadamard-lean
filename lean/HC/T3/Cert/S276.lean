/-
Skew certificate for order 276 = 4 * 69.
Data: Djokovic, arXiv:2301.02751v3; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +--+++--+-+++--+---++-+++++-+++-++-+--+---+-----+--+++-++---+-++---++ -/
def mAS276 : ℕ := 132461837842878259910
/-- b = +-++--+-+----++-+---++++-+---+-++++++++-+---+-++++---+-++----+-+--++- -/
def mBS276 : ℕ := 357287498066756017842
/-- c = --+--+-++---+--++--+-+-+++-+--++---++++-+-+-+--+-++-+++++++--+--+++++ -/
def mCS276 : ℕ := 15567090715914038875
/-- d = -+---+++-----++---+++-+++--+++++--+---+-+-++++-++++-++-++-+-+++++++++ -/
def mDS276 : ℕ := 740915509731761949

/-- There is a skew Hadamard matrix of order 276 = 4 · 69. -/
theorem skewCert_276 : HasSkewOrder 276 :=
  skewCheck_sound 69 mAS276 mBS276 mCS276 mDS276 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 69 mAS276 357287498066756017850 mCS276 mDS276 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 69 mBS276 mAS276 mCS276 mDS276 = false := by decide +kernel

end T3
end HC
