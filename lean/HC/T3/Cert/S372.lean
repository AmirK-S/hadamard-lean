/-
Skew certificate for order 372 = 4 * 93.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +-+----++--+-+-+---+-+++-++++++-+-++-+----++++-+----++++-+--+-+------+---+-+++-+-+-++--++++-+ -/
def mAS372 : ℕ := 2598311555733345003793503866
/-- b = ++--++-+-++--++++-++++++-+-++++--+--+-+++++------++++-+-++-++--++-++--++++-++++-+-+-+---++--+ -/
def mBS372 : ℕ := 3997333041610256279656339788
/-- c = ++--+----+++--+-+++--+----+----+-++-+++++-+++----+++-+-+++-+--+++++++-+-+-++--++--+++-+------ -/
def mCS372 : ℕ := 9791329286632119855180460524
/-- d = +++-+--+++---++-++++--+--+--+---+--++-+------+++--+++---+-++-++-++--+++-+++-+----+---++++-++- -/
def mDS372 : ℕ := 5606887207705569911202946152

/-- There is a skew Hadamard matrix of order 372 = 4 · 93. -/
theorem skewCert_372 : HasSkewOrder 372 :=
  skewCheck_sound 93 mAS372 mBS372 mCS372 mDS372 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 93 mAS372 3997333041610256279656339780 mCS372 mDS372 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 93 mBS372 mAS372 mCS372 mDS372 = false := by decide +kernel

end T3
end HC
