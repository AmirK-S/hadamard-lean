/-
Certificate for order 652 = 4 * 163.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +--+--+---+++-----++++++-++--++-+--++----++-+-++--+-+-+--+-++++++++-+-+--+++-+++--++---+---++-+-+--------+-++-+-+-++--+-+--++++--++-+--++--+------+++++---+++-++-++ -/
def mA652 : ℕ := 1664259177461776699951958694591402940219036787638
/-- b = +-+++++++--+++++-+---++--+-++--+-----+-+--+++++++++----+-+--+----+-+-+-+++--++--++-+--++-++-+++---++-+++--++-+-+--+-+++-+-+----++++---++-++--++++-++-+--++++++-+++- -/
def mB652 : ℕ := 6216067312173878904540994703258213788490468754946
/-- c = +-++-+-+++++++-+++--------+++--+-+++++-+-++-++--+-+---+++----++-+--------++-+---++----+----++++-+-++--++--++---+-+++++-+++----++-++-+-+-+-+--++++--+-+++--+--+++--- -/
def mC652 : ℕ := 10385147151030179519217636758261853422182935052370
/-- d = +++++--+++-+--+-++-++--+----+++--++---+-+--+-+---+--++--+-++---------+++-+--+-+-+-+--++---+-+-+---+----++++-+-+--++-++-+++-+++-------+----+-+++-----++-++----+-++-+ -/
def mD652 : ℕ := 3461422350741554151044530629799274536264528082016

/-- There is a Hadamard matrix of order 652 = 4 · 163. -/
theorem cert_652 : HasOrder 652 :=
  gsCheck_sound 163 mA652 mB652 mC652 mD652 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 163 mA652 6216067312173878904540994703258213788490468754954 mC652 mD652 = false := by decide +kernel

/-- There is a skew Hadamard matrix of order 652 = 4 · 163 (a is of skew type). -/
theorem skewCert_652 : HasSkewOrder 652 :=
  skewCheck_sound 163 mA652 mB652 mC652 mD652 (by decide +kernel)

/-- Negative control: b as first sequence passes `gsCheck` but is not of skew type. -/
example : skewCheck 163 mB652 mA652 mC652 mD652 = false := by decide +kernel

end T3
end HC
