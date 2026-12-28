/-
Skew certificate for order 236 = 4 * 59.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +-+---+-+-++-++---+----++-----+++++--++++-+++--+--+-+-+++-+ -/
def mAS236 : ℕ := 156326468341437114
/-- b = +-+---+-+-++-++---+----++-----+++++--++++-+++--+--+-+-+++-+ -/
def mBS236 : ℕ := 156326468341437114
/-- c = +++-++----+++-+-+++--+--++------+---+-----+--+-+--+---+---- -/
def mCS236 : ℕ := 557140060912788424
/-- d = ++++++--+++--+---++-+-+-+---+-+----++++-++-+--++-+--+------ -/
def mDS236 : ℕ := 571170485101516992

/-- There is a skew Hadamard matrix of order 236 = 4 · 59. -/
theorem skewCert_236 : HasSkewOrder 236 :=
  skewCheck_sound 59 mAS236 mBS236 mCS236 mDS236 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 59 mAS236 156326468341437106 mCS236 mDS236 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 59 mCS236 mBS236 mAS236 mDS236 = false := by decide +kernel

end T3
end HC
