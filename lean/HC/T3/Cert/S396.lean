/-
Skew certificate for order 396 = 4 * 99.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +---+---+-+--+-++---+++-------++++++-+++-+-++++--+-++----+-+---+------+++++++---+++--+-++-+-+++-+++ -/
def mAS396 : ℕ := 42816375808204088872560122606
/-- b = +-+--+++++----+--+-+++++--++--+---++-+--+-+-+---++--+++-+-+-++-+--+++-++--++-----+-++-++++-----++-+ -/
def mBS396 : ℕ := 196878344687764511542554770458
/-- c = ++++-+--+--+-+---+-+---++-+-++-+++-----++--+----+--+----+--++-----+++-++-+-++---+-+---+-+--+--+-+++ -/
def mCS396 : ℕ := 56552214074136503749673604816
/-- d = ++-+---++---+---+++---+-++++++-++--+-+++-++-+++-++++-+++-++-+++-+--++-++++++-+---+++---+---++---+-+ -/
def mDS396 : ℕ := 230084953877957095557913177716

/-- There is a skew Hadamard matrix of order 396 = 4 · 99. -/
theorem skewCert_396 : HasSkewOrder 396 :=
  skewCheck_sound 99 mAS396 mBS396 mCS396 mDS396 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 99 mAS396 196878344687764511542554770450 mCS396 mDS396 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 99 mCS396 mBS396 mAS396 mDS396 = false := by decide +kernel

end T3
end HC
