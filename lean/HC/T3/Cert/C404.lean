/-
Certificate for order 404 = 4 * 101.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = ++--++++++-++-+---+++++++---+-+-+-+-+----+++-+-++--+-++---+--+++--++++++++++--+++----+-+--+--++-++--+ -/
def mA404 : ℕ := 998821992451443588235304084492
/-- b = ++--++++++-++-+---+++++++---+-+-+-+-+----+++-+-++--+-++---+--+++--+---------++---++++-+-++-++--+--++- -/
def mB404 : ℕ := 1536479207972097459318511870988
/-- c = ++--++++++-++-+---+++++++---+-+-+--+-++++---+-+--++-+--+++-++---++-+-++-+--+--++---+--++++-++++++-+-+ -/
def mC404 : ℕ := 793586313856374636410436822028
/-- d = ++--++++++-++-+---+++++++---+-+-+--+-++++---+-+--++-+--+++-++---++--+--+-++-++--+++-++----+------+-+- -/
def mD404 : ℕ := 1741714886633001922034237940748

/-- There is a Hadamard matrix of order 404 = 4 · 101. -/
theorem cert_404 : HasOrder 404 :=
  gsCheck_sound 101 mA404 mB404 mC404 mD404 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 101 mA404 1536479207972097459318511870980 mC404 mD404 = false := by decide +kernel

end T3
end HC
