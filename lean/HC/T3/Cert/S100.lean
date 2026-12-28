/-
Skew certificate for order 100 = 4 * 25.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++-----+-+---+++-+-+++++- -/
def mAS100 : ℕ := 17112444
/-- b = ++-++++-+-++--++-+-++++-+ -/
def mBS100 : ℕ := 8729220
/-- c = +---+--++++----++++--+--- -/
def mCS100 : ℕ := 30963822
/-- d = +--+-+++--+----+--+++-+-- -/
def mDS100 : ℕ := 27491094

/-- There is a skew Hadamard matrix of order 100 = 4 · 25. -/
theorem skewCert_100 : HasSkewOrder 100 :=
  skewCheck_sound 25 mAS100 mBS100 mCS100 mDS100 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 25 mAS100 8729228 mCS100 mDS100 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 25 mBS100 mAS100 mCS100 mDS100 = false := by decide +kernel

end T3
end HC
