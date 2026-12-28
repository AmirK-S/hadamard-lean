/-
Certificate for order 188 = 4 * 47.
Data: Djokovic arXiv:0704.0640; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +----+----++-+-+---++-++--+--+++-+-+--++++-++++ -/
def mA188 : ℕ := 4626135339998
/-- b = ++--+---+------++------++-+-++--+-+-+----+---++ -/
def mB188 : ℕ := 32894256840428
/-- c = +-+-++---++-+---+++---++-++-++-++-+++++-+-+---- -/
def mC188 : ℕ := 134699992803786
/-- d = +++-++-+-+---+-+++++--+-----++---+--+++++--++-+ -/
def mD188 : ℕ := 41840760872264

/-- There is a Hadamard matrix of order 188 = 4 · 47. -/
theorem cert_188 : HasOrder 188 :=
  gsCheck_sound 47 mA188 mB188 mC188 mD188 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 47 mA188 32894256840420 mC188 mD188 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 188 = 4 · 47 (a is of skew type). -/
theorem skewCert_188 : HasSkewOrder 188 :=
  skewCheck_sound 47 mA188 mB188 mC188 mD188 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 47 mB188 mA188 mC188 mD188 = false := by decide +kernel

end T3
end HC
