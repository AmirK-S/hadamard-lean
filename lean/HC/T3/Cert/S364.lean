/-
Skew certificate for order 364 = 4 * 91.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--+++-+++--+---+-+----++-+----++++-+--+--+--++-++-++-+----++++-+--++++-+-+++-++---+---++- -/
def mAS364 : ℕ := 1525990468550124837182757004
/-- b = +-+++-+++-+-++--+-+---+----+-+--+---+-----+-++--+-+++++-+++-++-+-++++-+++-+-++--+-+---+---+ -/
def mBS364 : ℕ := 1154269763909413077803256354
/-- c = -+++-----+++++--+--+-+--+-+-+-+-++---++--++++--++++--++---++-+-+-+-+--+-+--+--+++++-----+++ -/
def mCS364 : ℕ := 300071955938852164714545649
/-- d = --+++------+--++++++-++-----++------+--+-+---++---+-+--+------++-----++-++++++--+------+++- -/
def mDS364 : ℕ := 1391174324523761593058605027

/-- There is a skew Hadamard matrix of order 364 = 4 · 91. -/
theorem skewCert_364 : HasSkewOrder 364 :=
  skewCheck_sound 91 mAS364 mBS364 mCS364 mDS364 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 91 mAS364 1154269763909413077803256362 mCS364 mDS364 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 91 mCS364 mBS364 mAS364 mDS364 = false := by decide +kernel

end T3
end HC
