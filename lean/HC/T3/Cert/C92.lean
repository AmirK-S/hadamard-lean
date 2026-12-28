/-
Certificate for order 92 = 4 * 23.
Data: Balonin et al. arXiv:1708.05098; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = -+--++-+++-++-+++-++--+ -/
def mA92 : ℕ := 3286093
/-- b = -+-+----++++--++++-++-+ -/
def mB92 : ℕ := 2371829
/-- c = -+-+----++++--++++-++-+ -/
def mC92 : ℕ := 2371829
/-- d = ++--++-++++--+---++++++ -/
def mD92 : ℕ := 120908

/-- There is a Hadamard matrix of order 92 = 4 · 23. -/
theorem cert_92 : HasOrder 92 :=
  gsCheck_sound 23 mA92 mB92 mC92 mD92 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 23 mA92 2371837 mC92 mD92 = false := by decide +kernel

end T3
end HC
