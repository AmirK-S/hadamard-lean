/-
Skew certificate for order 76 = 4 * 19.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +-+-----++--+++++-+ -/
def mAS76 : ℕ := 134394
/-- b = ++-+++++----+++++-+ -/
def mBS76 : ℕ := 134916
/-- c = +-+----++--++----+- -/
def mCS76 : ℕ := 386682
/-- d = +--+-+-++--++-+-+-- -/
def mDS76 : ℕ := 435798

/-- There is a skew Hadamard matrix of order 76 = 4 · 19. -/
theorem skewCert_76 : HasSkewOrder 76 :=
  skewCheck_sound 19 mAS76 mBS76 mCS76 mDS76 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 19 mAS76 134924 mCS76 mDS76 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 19 mBS76 mAS76 mCS76 mDS76 = false := by decide +kernel

end T3
end HC
