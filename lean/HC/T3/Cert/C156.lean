/-
Certificate for order 156 = 4 * 39.
Data: Balonin et al. arXiv:1708.05098; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = -+-+-++--+++--++++----++++--+++--++-+-+ -/
def mA156 : ℕ := 178446414229
/-- b = ----++++++-+++-++---+-++-+--++-+-+++--+ -/
def mB156 : ℕ := 211748275215
/-- c = ----++++++-+++-++---+-++-+--++-+-+++--+ -/
def mC156 : ℕ := 211748275215
/-- d = ------+++-+--++-++++++++++-++-+-+-++-++ -/
def mD156 : ℕ := 80060914239

/-- There is a Hadamard matrix of order 156 = 4 · 39. -/
theorem cert_156 : HasOrder 156 :=
  gsCheck_sound 39 mA156 mB156 mC156 mD156 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 39 mA156 211748275207 mC156 mD156 = false := by decide +kernel

end T3
end HC
