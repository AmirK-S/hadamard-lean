/-
Skew certificate for order 220 = 4 * 55.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++---+--+++-+-+-++-------+++---+++++++--+-+-+---++-+++- -/
def mAS220 : ℕ := 19398410683328732
/-- b = ++-++-+++--+-+++-----+--++-+-+--++-+++++---+-++---+--+- -/
def mBS220 : ℕ := 25780269887723044
/-- c = +--+-+-----+---+++--+-+--++--++--+-+--+++---+-----+-+-- -/
def mCS220 : ℕ := 30379736486934486
/-- d = --++++-++++------+-+---+--+--+--+---+-+------++++-++++- -/
def mDS220 : ℕ := 18612184329615427

/-- There is a skew Hadamard matrix of order 220 = 4 · 55. -/
theorem skewCert_220 : HasSkewOrder 220 :=
  skewCheck_sound 55 mAS220 mBS220 mCS220 mDS220 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 55 mAS220 25780269887723052 mCS220 mDS220 = false := by decide +kernel

/-- Negative control: c swapped with a; c is not of skew type. -/
example : skewCheck 55 mCS220 mBS220 mAS220 mDS220 = false := by decide +kernel

end T3
end HC
