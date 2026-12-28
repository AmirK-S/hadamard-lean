/-
Certificate for order 412 = 4 * 103.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++--+++++++++-++---+-+++--++-------++----+-+++++---+++-++-++---+--+-++-+-+---+---+++++---+-+-+++--+-++ -/
def mA412 : ℕ := 1756486681162149320120349900824
/-- b = ++---+--+-+++----+-+++-+++--+----++-++-++--+-++-+-+++++++-++++--+----+----++++--+-+-+----++--++-++---+- -/
def mB412 : ℕ := 7336625971427395922729705530076
/-- c = ++---+--+-+++----+-+++-+++--+----++-++-++--+-++-+-+++++++-++++--+----+----++++--+-+-+----++--++-++---+- -/
def mC412 : ℕ := 7336625971427395922729705530076
/-- d = +++-++-+-+-++++---+++-+++-+-+++-+-+--+--++----++-++++++-++----++--+--+-+-+++-+-+++-+++---++++-+-+-++-++ -/
def mD412 : ℕ := 1476171345493337756039144244552

/-- There is a Hadamard matrix of order 412 = 4 · 103. -/
theorem cert_412 : HasOrder 412 :=
  gsCheck_sound 103 mA412 mB412 mC412 mD412 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 103 mA412 7336625971427395922729705530068 mC412 mD412 = false := by decide +kernel

end T3
end HC
