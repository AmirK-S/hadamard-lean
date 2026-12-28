/-
Skew certificate for order 260 = 4 * 65.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++++-----+-+--+-+-+-++-++---++--+-++--+++--+--+-+-+-++-+-+++++--- -/
def mAS260 : ℕ := 32374889200631854576
/-- b = +-+++++--++-+-++-++-----+++-+++++-+++--+++---+--++-+++-+++++--+-+ -/
def mBS260 : ℕ := 12701519162707093890
/-- c = ++--+---++--+-+-+++-+--+--+-++---+--+-++---+-----++++---+-+-+++++ -/
def mCS260 : ℕ := 784179586197400812
/-- d = ++++++-++------++--+------+-----++-+-+-++---++-+++---+++-+---+-++ -/
def mDS260 : ℕ := 6709323671786651200

/-- There is a skew Hadamard matrix of order 260 = 4 · 65. -/
theorem skewCert_260 : HasSkewOrder 260 :=
  skewCheck_sound 65 mAS260 mBS260 mCS260 mDS260 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 65 mAS260 12701519162707093898 mCS260 mDS260 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 65 mBS260 mAS260 mCS260 mDS260 = false := by decide +kernel

end T3
end HC
