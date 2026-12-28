/-
Certificate for order 324 = 4 * 81.
Data: source and terms in CREDITS.md.
Masks: bit x set iff entry x is -1.
Checked by the checker of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++++--++++++--+++--+-+-++--+-+-+++++--+--++-+-++++++--+-----++---++-+-+++--+-+-+ -/
def mA324 : ℕ := 813789599082421343248480
/-- b = +++++--++++++--+++--+-+-++--+-+-+++++--+--++-+-++++++--+-----++---++-+-+++--+-+-- -/
def mB324 : ℕ := 2022715418697050517954656
/-- c = -----++-+++++--+--++-+-+++--+-+-+++++--+++--+-+------++------++-++--+-+-++--+-+-+ -/
def mC324 : ℕ := 815431377135761555153055
/-- d = -----++-+++++--+--++-+-+++--+-+-+++++--+++--+-+------++------++-++--+-+-++--+-+-- -/
def mD324 : ℕ := 2024357196750390729859231

/-- There is a Hadamard matrix of order 324 = 4 · 81. -/
theorem cert_324 : HasOrder 324 :=
  gsCheck_sound 81 mA324 mB324 mC324 mD324 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : gsCheck 81 mA324 2022715418697050517954664 mC324 mD324 = false := by decide +kernel

end T3
end HC
