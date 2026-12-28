/-
Skew certificate for order 316 = 4 * 79.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +--+--++----+-++-+------+--++++--+++-+-+-+-+---++----++-++++++-+--+-++++--++-++ -/
def mAS316 : ℕ := 89932533647391829339958
/-- b = -+-++--++-++++-+++-----++-+-++-----+-+-+-+-+++-+--+-+-++++--+++-+-+--+--+-+++-+ -/
def mBS316 : ℕ := 164591950868469289599589
/-- c = --++++-+++++++--++--++----+++--+----+++++---+++--++++-------++++++++++--++-++-- -/
def mCS316 : ℕ := 475779567501093834113091
/-- d = +-----+-++--+-++-+++-++-+++-+++-+-++-+-++-+-++-+-+++-++-++++++--+-++--++---+--+ -/
def mDS316 : ℕ := 260666369715161208532158

/-- There is a skew Hadamard matrix of order 316 = 4 · 79. -/
theorem skewCert_316 : HasSkewOrder 316 :=
  skewCheck_sound 79 mAS316 mBS316 mCS316 mDS316 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 79 mAS316 164591950868469289599597 mCS316 mDS316 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 79 mBS316 mAS316 mCS316 mDS316 = false := by decide +kernel

end T3
end HC
