/-
Certificate for order 436 = 4 * 109.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +--++----+-++--+---++++-+++-+-----++---+-+-+--+--+---+-+-+++-++-++-+-+-+++--+++++-+---+----+++-++--+-++++--++ -/
def mA436 : ℕ := 123459675551352000816092535023078
/-- b = +++--++++++-+-+-+++++-+-+--++-+--+--++---++-+++++--+++-+-----++++++-++------+++--+---++-+++++-++++-+-++-+--++ -/
def mB436 : ℕ := 133430319674679116411051224115224
/-- c = +-++-+-++-++--++-+-+-+-+--+---++++--++++-+++------+--++----++------++++-+++++--++-+-++-++-+-+++-+++-++---+-+- -/
def mC436 : ℕ := 441819033027258125526959733944914
/-- d = +-+--+-+-+++-++--+----++++---++++--+++-++-+---+--++--++-++++----+----++-------+----+-+-++-+---+++++++--+--+-+ -/
def mD436 : ℕ := 230730465453557616443923388797274

/-- There is a Hadamard matrix of order 436 = 4 · 109. -/
theorem cert_436 : HasOrder 436 :=
  gsCheck_sound 109 mA436 mB436 mC436 mD436 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 109 mA436 133430319674679116411051224115216 mC436 mD436 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 436 = 4 · 109 (a is of skew type). -/
theorem skewCert_436 : HasSkewOrder 436 :=
  skewCheck_sound 109 mA436 mB436 mC436 mD436 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 109 mB436 mA436 mC436 mD436 = false := by decide +kernel

end T3
end HC
