/-
Certificate for order 372 = 4 * 93.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = --+--++-+-+-+++----+-++-+--+-++-+++-++---+++--++--+++---++-+++-++-+--+-++-+----+++-+-+-++--+- -/
def mA372 : ℕ := 6910797778798963045078370971
/-- b = ++--+++++-+++-+--+++-+-+++++--+-++---+--+-+----+-----+-+++++++--+--++-++++--+-+-+++---+-+++-+ -/
def mB372 : ℕ := 2699135391253113964223111692
/-- c = ++--+++++-+++-+--+++-+-+++++--+-++---+--+-+----+-----+-+++++++--+--++-++++--+-+-+++---+-+++-+ -/
def mC372 : ℕ := 2699135391253113964223111692
/-- d = +---++++-+-++---+-+-+++-+--++++-++-+--++--+-++-+++----+++++++----+------+++--++++++++++--++-- -/
def mD372 : ℕ := 7891985770424011024549733646

/-- There is a Hadamard matrix of order 372 = 4 · 93. -/
theorem cert_372 : HasOrder 372 :=
  gsCheck_sound 93 mA372 mB372 mC372 mD372 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 93 mA372 2699135391253113964223111684 mC372 mD372 = false := by decide +kernel

end T3
end HC
