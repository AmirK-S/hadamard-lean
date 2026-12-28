/-
Certificate for order 292 = 4 * 73.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++++-+-+---++--++-+---++-+--+-++++--++----+-++-+--+++-+--++--+++-+-+---- -/
def mA292 : ℕ := 9042599403342592790176
/-- b = +++++++++++-+-+-+-+++--++---+---+---++++++----+-+------+++------++---+-++ -/
def mB292 : ℕ := 1715294641098217138176
/-- c = +++++-+-+--++--++--+-+++++-+--+-+--+-++---+-+-+++++---++----++--+--+--+-- -/
def mC292 : ℕ := 8094605636775596943008
/-- d = -----+-+-+++--++-++-+++--+-++-+--++++--++++-++-+-++--++-++-+++-+-++++++++ -/
def mD292 : ℕ := 23389805723951640927

/-- There is a Hadamard matrix of order 292 = 4 · 73. -/
theorem cert_292 : HasOrder 292 :=
  gsCheck_sound 73 mA292 mB292 mC292 mD292 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 73 mA292 1715294641098217138184 mC292 mD292 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 292 = 4 · 73 (a is of skew type). -/
theorem skewCert_292 : HasSkewOrder 292 :=
  skewCheck_sound 73 mA292 mB292 mC292 mD292 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 73 mB292 mA292 mC292 mD292 = false := by decide +kernel

end T3
end HC
