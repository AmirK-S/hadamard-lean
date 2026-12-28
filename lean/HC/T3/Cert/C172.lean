/-
Certificate for order 172 = 4 * 43.
Data: Djokovic-Kotsireas arXiv:1802.00556; source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++------++-+-+---++---+++--+++-+-+--++++++- -/
def mA172 : ℕ := 4455059281148
/-- b = -+-+--+-++----+++-++++++++-+++----++-+--+-+ -/
def mB172 : ℕ := 3108549835957
/-- c = -++-+-++--+++++-+---+--+---+-+++++--++-+-++ -/
def mC172 : ℕ := 1426322260777
/-- d = ++++---+-+++--++-++-++++-++-++--+++-+---+++ -/
def mD172 : ℕ := 999805235568

/-- There is a Hadamard matrix of order 172 = 4 · 43. -/
theorem cert_172 : HasOrder 172 :=
  gsCheck_sound 43 mA172 mB172 mC172 mD172 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 43 mA172 3108549835965 mC172 mD172 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 172 = 4 · 43 (a is of skew type). -/
theorem skewCert_172 : HasSkewOrder 172 :=
  skewCheck_sound 43 mA172 mB172 mC172 mD172 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 43 mB172 mA172 mC172 mD172 = false := by decide +kernel

end T3
end HC
