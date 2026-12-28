/-
Certificate for order 268 = 4 * 67.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +-+--+++++-+----+-+--+-+-+-++--++-------+----+++---+-++++++-++++++- -/
def mA268 : ℕ := 74369945049576961050
/-- b = -+-+-+--++++++-+--+++-++----++-+++++++-+--+-++-++--+++---+-++--+++- -/
def mB268 : ℕ := 81120608077635338453
/-- c = -+-+-+--++++++-+--+++-++----++-+++++++-+--+-++-++--+++---+-++--+++- -/
def mC268 : ℕ := 81120608077635338453
/-- d = --++--++-+--++-+-+-+++-+++++-----++-----+++++-+++-+-+-++--+-++--++- -/
def mD268 : ℕ := 88426526091409444147

/-- There is a Hadamard matrix of order 268 = 4 · 67. -/
theorem cert_268 : HasOrder 268 :=
  gsCheck_sound 67 mA268 mB268 mC268 mD268 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 67 mA268 81120608077635338461 mC268 mD268 = false := by decide +kernel

end T3
end HC
