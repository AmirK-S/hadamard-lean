/-
Certificate for order 260 = 4 * 65.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++++--+-+-+-+-++-++--+++++--+++--+-+--+--++++++-+++-++----+++-++ -/
def mA260 : ℕ := 5156906806818264416
/-- b = +++++--+-+-+-+-++-++--+++++--+++--+-+--+--+-----+---+--++++---+-- -/
def mB260 : ℕ := 31736580061512488288
/-- c = +++++--+-+-+-+-++-++-------++---++-+-++-++-+++++--++--++++----+-+ -/
def mC260 : ℕ := 13561187940535784800
/-- d = +++++--+-+-+-+-++-++-------++---++-+-++-++------++--++----++++-+- -/
def mD260 : ℕ := 23332301485976474976

/-- There is a Hadamard matrix of order 260 = 4 · 65. -/
theorem cert_260 : HasOrder 260 :=
  gsCheck_sound 65 mA260 mB260 mC260 mD260 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 65 mA260 31736580061512488296 mC260 mD260 = false := by decide +kernel

end T3
end HC
