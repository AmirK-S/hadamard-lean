/-
Certificate for order 116 = 4 * 29.
Data: Balonin et al. arXiv:1708.05098; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = -+-++-+-+++++----+++++-+-++-+ -/
def mA116 : ℕ := 155312293
/-- b = +++-++-----++--++--+-+-+++-++ -/
def mB116 : ℕ := 72771528
/-- c = +++-++-----++--++--+-+-+++-++ -/
def mC116 : ℕ := 72771528
/-- d = --+--++++-++-++-+-++++--++++- -/
def mD116 : ℕ := 281186843

/-- There is a Hadamard matrix of order 116 = 4 · 29. -/
theorem cert_116 : HasOrder 116 :=
  gsCheck_sound 29 mA116 mB116 mC116 mD116 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 29 mA116 72771520 mC116 mD116 = false := by decide +kernel

end T3
end HC
