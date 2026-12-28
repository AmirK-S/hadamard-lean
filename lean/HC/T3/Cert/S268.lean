/-
Skew certificate for order 268 = 4 * 67.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +-++-+-++--+++----+-+------++-+++-+---+--++++++-+-++++---++--+-+--+ -/
def mAS268 : ℕ := 61808106872519771730
/-- b = +---+++--+++--++-+++-++++++---+-++-+--+-+----+-+-+-+-+++-+--+--++++ -/
def mBS268 : ℕ := 7860292854920327566
/-- c = ++++-+-++--+---++-+++--+-+--++-++++--+------++-++--++++++++---+++-- -/
def mCS268 : ℕ := 114717466348671366736
/-- d = ++----+-++--++-+-+++-+-++-+-++++++--++++++++-+-+--+--+---+-++--++++ -/
def mDS268 : ℕ := 7339548030373285052

/-- There is a skew Hadamard matrix of order 268 = 4 · 67. -/
theorem skewCert_268 : HasSkewOrder 268 :=
  skewCheck_sound 67 mAS268 mBS268 mCS268 mDS268 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 67 mAS268 7860292854920327558 mCS268 mDS268 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 67 mBS268 mAS268 mCS268 mDS268 = false := by decide +kernel

end T3
end HC
