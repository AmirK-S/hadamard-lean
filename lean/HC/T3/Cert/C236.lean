/-
Certificate for order 236 = 4 * 59.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++++-+----++--+--++-++++-+++---+-++-+--+++++--+++--+-+-+-++ -/
def mA236 : ℕ := 96317671461204944
/-- b = ++++-+----++--+--++-++++-+++---+-++-+-------++---++-+-+-+-- -/
def mB236 : ℕ := 480143436822459344
/-- c = ++++-+----++--+--++-----+---+++-+--+-++++++++-+-++--+++-+-+ -/
def mC236 : ℕ := 183697703563801552
/-- d = ++++-+----++--+--++-----+---+++-+--+-++------+-+--++---+-+- -/
def mD236 : ℕ := 392762692759827408

/-- There is a Hadamard matrix of order 236 = 4 · 59. -/
theorem cert_236 : HasOrder 236 :=
  gsCheck_sound 59 mA236 mB236 mC236 mD236 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 59 mA236 480143436822459352 mC236 mD236 = false := by decide +kernel

end T3
end HC
