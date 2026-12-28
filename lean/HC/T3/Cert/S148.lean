/-
Skew certificate for order 148 = 4 * 37.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +----+---++-++-+---+++-+--+--+++-++++ -/
def mAS148 : ℕ := 4752624094
/-- b = +-+-++-+-+++-++-+++---+--+---+-+--+-+ -/
def mBS148 : ℕ := 48817017162
/-- c = +-+++-++--++++-+------+-++++--++-+++- -/
def mCS148 : ℕ := 73832284962
/-- d = -+++---+++-+--++++++++++--+-+++---+++ -/
def mDS148 : ℕ := 15216948337

/-- There is a skew Hadamard matrix of order 148 = 4 · 37. -/
theorem skewCert_148 : HasSkewOrder 148 :=
  skewCheck_sound 37 mAS148 mBS148 mCS148 mDS148 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 37 mAS148 48817017154 mCS148 mDS148 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 37 mCS148 mBS148 mAS148 mDS148 = false := by decide +kernel

end T3
end HC
