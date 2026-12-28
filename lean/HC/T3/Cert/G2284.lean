/-
Order 2284 = 4 * 571. The matrix is K. Kumar's (github.com/vatskishan03/Hadamard, hadamard/2284/certificate.json, Apache License 2.0 as stated in
the README of the repository).
His README dates it 11 October 2026. His README marks this order "Concurrent" and he claims no priority for it.
The other work: V. Zaitsev, a quaternary matrix of order 1142, page updated 14 October 2026. The survey arXiv:2610.27175v3, Table 6, p. 20, credits Kharaghani, Mohammadian, Tayfeh-Rezaie and Zaitsev, and Kumar.
The numbers were typed from the author's public page.
The array is Goethals and Seidel's (HC/GoethalsSeidel.lean), through the checker of HC/T3/Checker.lean.
The theorem is known: this order was announced or known before. Nothing here is ours except the check.

Theorem `HC.T3.cert_2284_gs : HasOrder 2284` (a Hadamard matrix of order 2284 exists).
Data: four sign sequences a, b, c, d on Z/571 as masks (bit x set iff entry x is -1), in the order of the source.
Conventions: the source lists cosets of a subgroup of the units mod 571; the entries on their union are -1.
The library's array uses the back-diagonal x + z = 0, the author's file uses x + z = n - 1.
A script of ours built the matrix of the library's theorem from these numbers. Its text form (one + or - per entry, one row
per line) has sha256
53023ec9846055937661460d4ca321734d9ec075ff44fa4f5afa3f0f4322bc1a.
The same numbers, written in the author's layout and format, give the checksum that the author publishes:
5a1a637a71cabb52b20d0a2d7d39b36647c1a98af04c3a27155afb32f9d86dbc.
These comparisons are a script's, not a theorem.
Checked with `decide +kernel` (no native_decide). The lag loop is cut in pieces, one theorem each.
-/
import HC.T3.Checker

set_option Elab.async false -- one kernel check at a time (memory)

namespace HC
namespace T3

/-- Sequence a. -/
def mA2284 : ℕ :=
  4307726187924176009937861166411162007850592225900882369944998742550245346145039272792805738958634209725696165248863537054226899015223076070698472172454581418672573340123346
/-- Sequence b. -/
def mB2284 : ℕ :=
  6045923200864816280647130926627599489028463854438316949179872508088597145893911451663490611907029454548195308472055317168162563131315742974903802100586132462179715053563514
/-- Sequence c. -/
def mC2284 : ℕ :=
  2249619031227824740209826404558638410760639759451223807313892894830885764770883319700948425803350614452490768413840329993850535802971289607575176075291919761106399631059872
/-- Sequence d. -/
def mD2284 : ℕ :=
  255014847161073509962670343734754850519438800498220240171581803467769768920255049993991500397135532674052371475526036771254251246127213292819685428219723463218778195893942

/-- The lags `lo + 1, ..., lo + len`: at each one the four agreement counts sum to `2n`. -/
def g2284_piece (lo len : ℕ) : Bool :=
  (List.range len).all fun j => agree 571 mA2284 (lo + j + 1) + agree 571 mB2284 (lo + j + 1) + agree 571 mC2284 (lo + j + 1) + agree 571 mD2284 (lo + j + 1) == 2 * 571

/-- A piece extends the lag loop of `gsCheck`. -/
theorem g2284_join {lo len c : ℕ} (h : lagsOK 571 mA2284 mB2284 mC2284 mD2284 lo = true) (hp : g2284_piece lo len = true) (hc : c = lo + len) :
    lagsOK 571 mA2284 mB2284 mC2284 mD2284 c = true := by
  subst hc
  induction len with
  | zero => exact h
  | succ k ih =>
    simp only [g2284_piece, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hp
    show (lagsOK 571 mA2284 mB2284 mC2284 mD2284 (lo + k) && _) = true
    rw [ih hp.1, Bool.true_and]
    exact hp.2

theorem g2284_lags0 : g2284_piece 0 58 = true := by decide +kernel
theorem g2284_lags1 : g2284_piece 58 58 = true := by decide +kernel
theorem g2284_lags2 : g2284_piece 116 58 = true := by decide +kernel
theorem g2284_lags3 : g2284_piece 174 58 = true := by decide +kernel
theorem g2284_lags4 : g2284_piece 232 53 = true := by decide +kernel
theorem g2284_upto0 : lagsOK 571 mA2284 mB2284 mC2284 mD2284 58 = true := g2284_join (lo := 0) rfl g2284_lags0 rfl
theorem g2284_upto1 : lagsOK 571 mA2284 mB2284 mC2284 mD2284 116 = true := g2284_join (lo := 58) g2284_upto0 g2284_lags1 rfl
theorem g2284_upto2 : lagsOK 571 mA2284 mB2284 mC2284 mD2284 174 = true := g2284_join (lo := 116) g2284_upto1 g2284_lags2 rfl
theorem g2284_upto3 : lagsOK 571 mA2284 mB2284 mC2284 mD2284 232 = true := g2284_join (lo := 174) g2284_upto2 g2284_lags3 rfl
theorem g2284_upto4 : lagsOK 571 mA2284 mB2284 mC2284 mD2284 285 = true := g2284_join (lo := 232) g2284_upto3 g2284_lags4 rfl
theorem g2284_guard : ((571 != 0) && maskOK 571 mA2284 && maskOK 571 mB2284 && maskOK 571 mC2284 && maskOK 571 mD2284) = true := by decide +kernel

/-- There is a Hadamard matrix of order 2284 (the source's data, Goethals-Seidel array). -/
theorem cert_2284_gs : HasOrder 2284 :=
  gsCheck_sound 571 mA2284 mB2284 mC2284 mD2284 ((Bool.and_eq_true _ _).mpr ⟨g2284_guard, g2284_upto4⟩)

/-- Negative control: entry 0 of the sequence `a` flipped; the checker rejects it. -/
example : gsCheck 571 (mA2284 ^^^ 2 ^ 0) mB2284 mC2284 mD2284 = false := by decide +kernel

end T3
end HC
