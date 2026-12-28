/-
Skew certificate for order 124 = 4 * 31.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--++----+---+-+-+++-++++--++- -/
def mAS124 : ℕ := 1277344716
/-- b = +-++-+---+-+++----+++-+---+-++- -/
def mBS124 : ℕ := 1269024210
/-- c = +++---+--+--+++--+++--+--+---++ -/
def mCS124 : ℕ := 498175416
/-- d = +-++++++++--+-+--+-+--++++++++- -/
def mDS124 : ℕ := 1077259266

/-- There is a skew Hadamard matrix of order 124 = 4 · 31. -/
theorem skewCert_124 : HasSkewOrder 124 :=
  skewCheck_sound 31 mAS124 mBS124 mCS124 mDS124 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 31 mAS124 1269024218 mCS124 mDS124 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 31 mBS124 mAS124 mCS124 mDS124 = false := by decide +kernel

end T3
end HC
