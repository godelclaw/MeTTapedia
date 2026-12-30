import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthTrial

/-!
# Long live terms and monotonicity under restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem Refines.free (h : Refines q s) (hi : q i = none) : s i = none := by
  cases hs : s i with
  | none => rfl
  | some b => rw [h i b hs] at hi;cases hi

theorem Refines.width (h : Refines q s) (t : Pins I) :
    PromiseDepth.width q t ≤ PromiseDepth.width s t := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_positive.mp hi
  exact mem_positive.mpr ⟨h.free hi,ht⟩

def long (T : W → Pins I) (C : Finset W) (w : ℕ) (s : Pins I) :=
  C.filter (fun y => Live s (T y) ∧ w < width s (T y))

theorem mem_long {y : W} :
    y ∈ long T C w s ↔ y ∈ C ∧ Live s (T y) ∧ w < width s (T y) := mem_filter

theorem long_sub (h : Refines q s) : long T C w q ⊆ long T C w s := by
  intro y hy
  obtain ⟨hy,hl,hw⟩ := mem_long.mp hy
  exact mem_long.mpr ⟨hy,hl.restrict h,hw.trans_le (h.width _)⟩

theorem long_lt (h : Refines q s) {y : W} (hy : y ∈ long T C w s) (hd : ¬ Live q (T y)) :
    (long T C w q).card < (long T C w s).card := by
  apply card_lt_card
  exact ⟨long_sub h,fun hh => hd (mem_long.mp (hh hy)).2.1⟩

theorem decays (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    0 ≤ 1-p^k ∧ 1-p^k ≤ 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ hp hp'),sub_le_self _ (pow_nonneg hp _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
