/-
Skew certificate for order 156 = 4 * 39.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++++-+---+----+-+--+-++-+-++++-+++-+--- -/
def mAS156 : ℕ := 499333381584
/-- b = +-++++-+++++--+----+++--++-+++-+++++-+- -/
def mBS156 : ℕ := 344751321154
/-- c = +++-+++-+-+++--++-+++-+--+--+-+++---+-- -/
def mCS156 : ℕ := 473212019336
/-- d = +--++---++++++-----+++--+++++-++-+--+-- -/
def mDS156 : ℕ := 468701397222

/-- There is a skew Hadamard matrix of order 156 = 4 · 39. -/
theorem skewCert_156 : HasSkewOrder 156 :=
  skewCheck_sound 39 mAS156 mBS156 mCS156 mDS156 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 39 mAS156 344751321162 mCS156 mDS156 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 39 mBS156 mAS156 mCS156 mDS156 = false := by decide +kernel

end T3
end HC
