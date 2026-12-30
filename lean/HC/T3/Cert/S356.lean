/-
Skew certificate for order 356 = 4 * 89.
Data: four sequences found by V. Russo and T. Vincent (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/); source and terms in CREDITS.md.
Copyright 2026 Vincent Russo and Trevor Vincent. From "Hunting Hadamards", https://hadamards.com, entry n89-eec2e43c042090883c04
(github.com/vxvware/goethals-seidel-challenge). Their result is not refereed.
What was changed: the four rows are written as four integers, nothing else.
Masks: bit x set iff entry x is -1.
Checked by `skewCheck` of HC/T3/Checker.lean with `decide +kernel` (no native_decide).
-/
import HC.T3.Checker

namespace HC
namespace T3

/-- a = +++++++++-+-+-+-++-++--++--+++--+-+--++++----++++----++-+-++---++--++--+--+-+-+-+-------- -/
def mAS356 : ℕ := 617361582498998973796493824
/-- b = --++--++++++----++----+++-++-++-++++++-++--+++--+-+++---+---+-++-+-+-+--+-++-+---+-+---+- -/
def mBS356 : ℕ := 451924960212627658909741107
/-- c = -++++-++++++-+---++---+---+-++-+----++-++-++-+++--+-++--+-+++-+----++-+++++-+-+++--+++--+ -/
def mCS356 : ℕ := 239556938096520023271657505
/-- d = +--+--++-+-+++-----+-+-+--+-+-++++++++--+++--++-+++++-+--+----++++++--+-+++++++--+++-+--+ -/
def mDS356 : ℕ := 253273210276938968697652534

/-- There is a skew Hadamard matrix of order 356 = 4 · 89. -/
theorem skewCert_356 : HasSkewOrder 356 :=
  skewCheck_sound 89 mAS356 mBS356 mCS356 mDS356 (by decide +kernel)

/-- Negative control: entry 3 of b flipped; the PAF loop rejects it. -/
example : skewCheck 89 mAS356 451924960212627658909741115 mCS356 mDS356 = false := by decide +kernel

/-- Negative control: b swapped with a; b is not of skew type. -/
example : skewCheck 89 mBS356 mAS356 mCS356 mDS356 = false := by decide +kernel

end T3
end HC
