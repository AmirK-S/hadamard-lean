/-
Skew certificate for order 196 = 4 * 49.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++-+++---+---+-++-+--+++-+---++-+--+-+++-+++---+- -/
def mAS196 : ℕ := 405816915680708
/-- b = +++---+--+++++-++++++---++---++++++-+++++--+---++ -/
def mBS196 : ℕ := 129777216274872
/-- c = +-----+++-+--++-+----+--+---++--++++-++++-+++-++- -/
def mCS196 : ℕ := 318930562226750
/-- d = ++-+-++---+-----+-+--+----++-++-++-+-+-+-+++-+--- -/
def mDS196 : ℕ := 511636164770708

/-- There is a skew Hadamard matrix of order 196 = 4 · 49. -/
theorem skewCert_196 : HasSkewOrder 196 :=
  skewCheck_sound 49 mAS196 mBS196 mCS196 mDS196 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 49 mAS196 129777216274864 mCS196 mDS196 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 49 mBS196 mAS196 mCS196 mDS196 = false := by decide +kernel

end T3
end HC
