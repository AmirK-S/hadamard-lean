/-
Skew certificate for order 116 = 4 * 29.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--+----+-+-++--+-+-++++-++- -/
def mAS116 : ℕ := 303404524
/-- b = ++---++++-++--++--++-++++---+ -/
def mBS116 : ℕ := 236139036
/-- c = ++-+----++-+--++--+-++----+-+ -/
def mCS116 : ℕ := 197866740
/-- d = +++++++---+-+-++-+-+---++++++ -/
def mDS116 : ℕ := 7678848

/-- There is a skew Hadamard matrix of order 116 = 4 · 29. -/
theorem skewCert_116 : HasSkewOrder 116 :=
  skewCheck_sound 29 mAS116 mBS116 mCS116 mDS116 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 29 mAS116 236139028 mCS116 mDS116 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 29 mBS116 mAS116 mCS116 mDS116 = false := by decide +kernel

end T3
end HC
