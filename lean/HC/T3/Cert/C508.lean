/-
Certificate for order 508 = 4 * 127.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +--+-+++--+-+-+-----+--++--+++---+-----++--+-++-+--+-+++++++---+-+++-------+-++-+--+-++--+++++-+++---++--++-+++++-+-+-++---+-++ -/
def mA508 : ℕ := 30790515292689894969866990722818747158
/-- b = -----+---+++-+---++++-++-+++-+---++++-+++---+-++-++++-++-+++-+----+-+++-++-++++-++-+---+++-++++---+-+++-++-++++---+-+++---+---- -/
def mB508 : ℕ := 164219461076656147533808281589691568607
/-- c = -++++-+-++-+++--+++---+-+-+----++-+++------+++-+++--++-+---+-+++++--+++-+------+-+---++++-++-++++-+----++-++-+++---+-+++-++++++ -/
def mC508 : ℕ := 1449025578346296006629669115633648801
/-- d = ---+--++-+-++-+--+++--++++--+--+--+-+-+----++++-+++--+-+++-+--++-+-+++--++-++--+-----++-+-++++-++++-++-+--+--++++-++--++-+-++++ -/
def mD508 : ℕ := 6906308171957026096035597346975884599

/-- There is a Hadamard matrix of order 508 = 4 · 127. -/
theorem cert_508 : HasOrder 508 :=
  gsCheck_sound 127 mA508 mB508 mC508 mD508 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 127 mA508 164219461076656147533808281589691568599 mC508 mD508 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 508 = 4 · 127 (a is of skew type). -/
theorem skewCert_508 : HasSkewOrder 508 :=
  skewCheck_sound 127 mA508 mB508 mC508 mD508 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 127 mB508 mA508 mC508 mD508 = false := by decide +kernel

end T3
end HC
