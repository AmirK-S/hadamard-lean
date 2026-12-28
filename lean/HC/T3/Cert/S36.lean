/-
Skew certificate for order 36 = 4 * 9.
Data: read from a SageMath source file (GNU General Public License, version 2 or later); source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++++-+--- -/
def mAS36 : ℕ := 464
/-- b = ++-+--+-+ -/
def mBS36 : ℕ := 180
/-- c = +---++--- -/
def mCS36 : ℕ := 462
/-- d = +++-++-++ -/
def mDS36 : ℕ := 72

/-- There is a skew Hadamard matrix of order 36 = 4 · 9. -/
theorem skewCert_36 : HasSkewOrder 36 :=
  skewCheck_sound 9 mAS36 mBS36 mCS36 mDS36 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 9 mAS36 188 mCS36 mDS36 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 9 mBS36 mAS36 mCS36 mDS36 = false := by decide +kernel

end T3
end HC
