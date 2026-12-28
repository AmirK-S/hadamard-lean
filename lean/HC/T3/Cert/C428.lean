/-
Certificate for order 428 = 4 * 107.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++-+-++++--+-+++-+++--++-++++---+--+++-+---+------++-++++--++-+-++++-++++-+-++-----+++--++--+-+++-+--+--++ -/
def mA428 : ℕ := 34571196598010025429977150925864
/-- b = +++-+-++++--+-+++-+++--++-++++---+--+++-+---+------++-++++--++-+-++++-+---+-+--+++++---++--++-+---+-++-++-- -/
def mB428 : ℕ := 127688080230070615062958053665832
/-- c = +++-+-++++--+-+++-+++--++-++++---+-----+-+++-++++++--+----++--+-+----+-+++-+--+-+++---+-++-+-++++++--+-++-+ -/
def mC428 : ℕ := 47543310502878758535893436476456
/-- d = +++-+-++++--+-+++-+++--++-++++---+-----+-+++-++++++--+----++--+-+----+----+-++-+---+++-+--+-+------++-+--+- -/
def mD428 : ℕ := 114715966327467327754426323708968

/-- There is a Hadamard matrix of order 428 = 4 · 107. -/
theorem cert_428 : HasOrder 428 :=
  gsCheck_sound 107 mA428 mB428 mC428 mD428 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 107 mA428 127688080230070615062958053665824 mC428 mD428 = false := by decide +kernel

end T3
end HC
