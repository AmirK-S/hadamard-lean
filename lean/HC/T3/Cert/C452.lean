/-
Certificate for order 452 = 4 * 113.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++-+-+++++-+++-+----+++-+--+--+++-++-+--++---++--++-+----+-+---+-++++-+--+++++--+++++-+++---+-++-+++++-++------+ -/
def mA452 : ℕ := 5121495433068021636773072793929768
/-- b = +++-+-+++++-+++-+----+++-+--+--+++-++-+--++---++--++-+----+-+---+-++++-+--+----++-----+---+++-+--+-----+--++++++- -/
def mB452 : ℕ := 5263098283994657843518304969197608
/-- c = +++-+-+++++-+++-+----+++-+--+--+++-++--++--+++--++--+-++++-+-+++-+----+-++-+-+++----++-+-++--------+---+++-+-++-+ -/
def mC452 : ℕ := 3011301930050165161437880565794856
/-- d = +++-+-+++++-+++-+----+++-+--+--+++-++--++--+++--++--+-++++-+-+++-+----+-++--+---++++--+-+--++++++++-+++---+-+--+- -/
def mD452 : ℕ := 7373291787026465872392803030304808

/-- There is a Hadamard matrix of order 452 = 4 · 113. -/
theorem cert_452 : HasOrder 452 :=
  gsCheck_sound 113 mA452 mB452 mC452 mD452 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 113 mA452 5263098283994657843518304969197600 mC452 mD452 = false := by decide +kernel

end T3
end HC
