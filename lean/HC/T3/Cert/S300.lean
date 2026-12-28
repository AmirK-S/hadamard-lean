/-
Skew certificate for order 300 = 4 * 75.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--+++++----+-++-++-+--+--+---++--+++---++--+++-++-++-+--+--+-++++-----++- -/
def mAS300 : ℕ := 23470836278829488692748
/-- b = +-++----+---+------++---+++-----+++++-+-----+++++---+++--++++++-+++-++++--+ -/
def mBS300 : ℕ := 14324008817460242804466
/-- c = -+++-++++-+-++-+-+----++-+++-+++-+--++++--+-+++-+++-++----+-+-++-+-++++-+++ -/
def mCS300 : ℕ := 2456571886230583462417
/-- d = -----+-++-+++-++-+---++---+-+-+-+++-+--+-+++-+-+-+---++---+-++-+++-++-+---- -/
def mDS300 : ℕ := 36087280008810068779615

/-- There is a skew Hadamard matrix of order 300 = 4 · 75. -/
theorem skewCert_300 : HasSkewOrder 300 :=
  skewCheck_sound 75 mAS300 mBS300 mCS300 mDS300 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 75 mAS300 14324008817460242804474 mCS300 mDS300 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 75 mCS300 mBS300 mAS300 mDS300 = false := by decide +kernel

end T3
end HC
