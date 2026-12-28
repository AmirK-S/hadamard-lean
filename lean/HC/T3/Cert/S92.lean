/-
Skew certificate for order 92 = 4 * 23.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++-+-------+++++++-+-- -/
def mAS92 : ℕ := 6819816
/-- b = ++----+--+----+--+----+ -/
def mBS92 : ℕ := 4046268
/-- c = ++-+--++---++---++--+-+ -/
def mCS92 : ℕ := 2942772
/-- d = +--++-+-+-++++-+-+-++-- -/
def mDS92 : ℕ := 6636198

/-- There is a skew Hadamard matrix of order 92 = 4 · 23. -/
theorem skewCert_92 : HasSkewOrder 92 :=
  skewCheck_sound 23 mAS92 mBS92 mCS92 mDS92 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 23 mAS92 4046260 mCS92 mDS92 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 23 mBS92 mAS92 mCS92 mDS92 = false := by decide +kernel

end T3
end HC
