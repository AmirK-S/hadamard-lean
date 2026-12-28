/-
Skew certificate for order 388 = 4 * 97.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++---+++--++-++++++-++-+---+++-+-+-+---++-+-++-++--+--+-+--+++-+-+-+---+++-+--+------+--++---+++- -/
def mAS388 : ℕ := 88164185436367376879937131292
/-- b = ++-+----++++++-+-++-++-++-++++++++++-++-+-+-++--++---+--+--+++-+++++-+-+++-----++---++++++----++- -/
def mBS388 : ℕ := 97814775119309227055641084148
/-- c = +--+-++-++--+-+++--+--+++--+-++-+-----+-+++-++-+-----+++-+------++---+--+--++++-++++++++---+++-+- -/
def mCS388 : ℕ := 101202235085211615220838313110
/-- d = +---+-+--+-+-+-++++-++--+-+---++--+-++--+++++---+++-----+---+-++++++---+---+++-++---++---+----+-+ -/
def mDS388 : ℕ := 58742042932515153882691163566

/-- There is a skew Hadamard matrix of order 388 = 4 · 97. -/
theorem skewCert_388 : HasSkewOrder 388 :=
  skewCheck_sound 97 mAS388 mBS388 mCS388 mDS388 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 97 mAS388 97814775119309227055641084156 mCS388 mDS388 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 97 mBS388 mAS388 mCS388 mDS388 = false := by decide +kernel

end T3
end HC
