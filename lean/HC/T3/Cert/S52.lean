/-
Skew certificate for order 52 = 4 * 13.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++-+---+++-+- -/
def mAS52 : ℕ := 5236
/-- b = +---++++++--- -/
def mBS52 : ℕ := 7182
/-- c = ++-+--++--+-+ -/
def mCS52 : ℕ := 2868
/-- d = +----+--+---- -/
def mDS52 : ℕ := 7902

/-- There is a skew Hadamard matrix of order 52 = 4 · 13. -/
theorem skewCert_52 : HasSkewOrder 52 :=
  skewCheck_sound 13 mAS52 mBS52 mCS52 mDS52 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 13 mAS52 7174 mCS52 mDS52 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 13 mBS52 mAS52 mCS52 mDS52 = false := by decide +kernel

end T3
end HC
