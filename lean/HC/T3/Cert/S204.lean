/-
Skew certificate for order 204 = 4 * 51.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++------+--++----+++-----+-+++++---++++--++-++++++- -/
def mAS204 : ℕ := 1136375431816956
/-- b = +-+++--++++-++++-+---+-+-+-+-+-+++-+----+----++---+ -/
def mBS204 : ℕ := 1019197171501154
/-- c = -+--+++-++-++-++++--++-+----+-++--++++-++-++-+++--+ -/
def mCS204 : ℕ := 864504695760013
/-- d = --+-++-+---+----+-+++--+----+--+++-+----+---+-++-+- -/
def mDS204 : ℕ := 1459002259208011

/-- There is a skew Hadamard matrix of order 204 = 4 · 51. -/
theorem skewCert_204 : HasSkewOrder 204 :=
  skewCheck_sound 51 mAS204 mBS204 mCS204 mDS204 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 51 mAS204 1019197171501162 mCS204 mDS204 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 51 mCS204 mBS204 mAS204 mDS204 = false := by decide +kernel

end T3
end HC
