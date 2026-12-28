/-
Certificates for skew Hadamard matrices. No `sorry`, no `native_decide` in this file.



Pipeline.
1. Data: four ±1 rows. Each row is turned into a bit mask
   (bit x set iff entry x is -1) and written into a file like this one. Only the masks below come from the data.
2. `ofMask n m : ZMod n → ℤ` reads the sequence back. Its ±1 property is a theorem for every mask
   (`ofMask_pm`), so it costs nothing at check time.
3. The PAF condition and the skew condition are the exact hypotheses of `skewGoethalsSeidel`,
   closed by `decide +kernel`: the kernel evaluates them, no elaborator evaluation, no extra axiom
   (unlike `native_decide`, which adds `Lean.ofReduceBool`).
4. `skewGoethalsSeidel` gives `HasSkewOrder (4 * n)`. The 4n × 4n matrix is never built.

Why masks: `Nat.testBit m i` is `1 &&& (m >>> i) != 0`; `&&&`, `>>>` and `==` on Nat literals are
GMP-accelerated in the kernel (Lean.Meta.WHNF lists Nat.land and Nat.shiftRight; the C++ kernel has the
same list). A lookup is then O(1) kernel steps, so the whole check costs
about 4·n² summand evaluations (n = 5: 100; n = 101: 40,804) and the proof term is O(1) plus four
n-bit literals. A `List`/`![...]` encoding would cost O(i) per lookup, O(n³) in total.
-/
import HC.SkewGoethalsSeidel

namespace HC
namespace Cert

/-- `±1` sequence on `ZMod n` from a bit mask: bit `x` set gives `-1`, clear gives `1`. -/
def ofMask (n m : ℕ) : ZMod n → ℤ := fun x => if Nat.testBit m x.val then -1 else 1

theorem ofMask_pm (n m : ℕ) (x : ZMod n) : ofMask n m x = 1 ∨ ofMask n m x = -1 := by
  unfold ofMask; split_ifs <;> simp

/-! ### Order 20 (n = 5). -/

/-- a = +++-- (skew type) -/
def mA20 : ℕ := 24
/-- b = ++++- -/
def mB20 : ℕ := 16
/-- c = ++++- -/
def mC20 : ℕ := 16
/-- d = ++-+- -/
def mD20 : ℕ := 20

theorem skew_20 : ofMask 5 mA20 0 = 1 ∧
    ∀ x : ZMod 5, x ≠ 0 → ofMask 5 mA20 (-x) = -ofMask 5 mA20 x := by
  decide +kernel

theorem paf_20 : ∀ s : ZMod 5, s ≠ 0 →
    paf (ofMask 5 mA20) s + paf (ofMask 5 mB20) s + paf (ofMask 5 mC20) s
      + paf (ofMask 5 mD20) s = 0 := by
  decide +kernel

/-- **Order 20.** A skew Hadamard matrix of order 20, certified by 4 masks and 2 kernel checks. -/
theorem hasSkewOrder_20 : HasSkewOrder 20 := by
  have h := skewGoethalsSeidel 5 (ofMask 5 mA20) (ofMask 5 mB20) (ofMask 5 mC20) (ofMask 5 mD20)
    (ofMask_pm 5 _) (ofMask_pm 5 _) (ofMask_pm 5 _) (ofMask_pm 5 _) skew_20.1 skew_20.2 paf_20
  simpa using h

/-! ### Negative controls: the same check must fail on corrupted data. -/

/-- d with entry 3 flipped (mask 20 → 28, d = ++---): PAF sum at s = 1 becomes 1 + 1 + 1 + 1 = 4.
Careful: flipping entry 0 or 1 of d is NOT a valid control: the two +1 entries stay at distance 2,
so the PAF and the check are unchanged. -/
theorem paf_20_corrupt : ¬ ∀ s : ZMod 5, s ≠ 0 →
    paf (ofMask 5 mA20) s + paf (ofMask 5 mB20) s + paf (ofMask 5 mC20) s
      + paf (ofMask 5 28) s = 0 := by
  decide +kernel

/-- b used as first block is not skew type: b(-2) = b 3 = 1 but -b 2 = -1. -/
theorem skew_20_corrupt : ¬ (ofMask 5 mB20 0 = 1 ∧
    ∀ x : ZMod 5, x ≠ 0 → ofMask 5 mB20 (-x) = -ofMask 5 mB20 x) := by
  decide +kernel

/-! No certificate for order 404 is given in this file.









-/

end Cert
end HC
