/-
Certificate for order 476 = 4 * 119.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--+-+++--+--------+--+---++++---++-++++++-++++-+++-++--++-++++-+-+++-+-+-++-+-+-+-++++---++++--++-++-+-+----+-++---++ -/
def mA476 : ℕ := 149223512903274928667710501365478956
/-- b = --++-++++---+---++++-+++---++-++-+--+---+++-+--++---+--++++-++-+------+-+--++-++----+---+++++++-+--++-+-+-++--+-+-+-++- -/
def mB476 : ℕ := 387853428219202116220516547897126419
/-- c = ----+-+-+++-++-++----++-++++++++-+--++++-+-----+-+++-+++++-+--+++---+-+--++-++++---++-++--+-+--++++-+--++-+-++---++-+++ -/
def mC476 : ℕ := 50835991357742442206146543302363311
/-- d = -+++-+++++++-+++-+++++--++++--+---+------++--+++++--+---++-+----++-+-++++-+-+-+-+-++-+--++-++--+--+++++----+++--+----+- -/
def mD476 : ℕ := 492122514305868441263514833804922897

/-- There is a Hadamard matrix of order 476 = 4 · 119. -/
theorem cert_476 : HasOrder 476 :=
  gsCheck_sound 119 mA476 mB476 mC476 mD476 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 119 mA476 387853428219202116220516547897126427 mC476 mD476 = false := by decide +kernel

end T3
end HC
