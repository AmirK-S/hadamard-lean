/-
Certificate for order 356 = 4 * 89.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++++++--+-++--+++----+-+-+-++-++++++--+--++---++-++-+-+-+--++++++-++-+++---+++-++----+-++ -/
def mA356 : ℕ := 113974647585430478000108224
/-- b = ++++++--+-++--+++----+-+-+-++-++++++--+--++---++-++-+-+-+--------+--+---+++---+--++++-+-- -/
def mB356 : ℕ := 504995372440755435137282752
/-- c = ++++++--+-++--+++----+-+-+-++-------++-++--+++--+--+-+-+-++++++++--++++--+--+-++--+++-+-+ -/
def mC356 : ℕ := 197269887049102055079555776
/-- d = ++++++--+-++--+++----+-+-+-++-------++-++--+++--+--+-+-+-++------++----++-++-+--++---+-+- -/
def mD356 : ℕ := 421700132210092307042415296

/-- There is a Hadamard matrix of order 356 = 4 · 89. -/
theorem cert_356 : HasOrder 356 :=
  gsCheck_sound 89 mA356 mB356 mC356 mD356 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 89 mA356 504995372440755435137282760 mC356 mD356 = false := by decide +kernel

end T3
end HC
