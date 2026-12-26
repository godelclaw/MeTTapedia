import Mettapedia.Combinatorics.WitnessRigidity.ColourCutProjection
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutSymmetry
import Mathlib.Tactic.FinCases

/-!
# One order for all fields

At each unbalanced cut we choose a side on which there are at most
96 proper partial colourings. Internal properness suffices. The sample
lists need neither distinctness nor a global extension guarantee.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
open DynamicCover Finset

def prefixCut (time : V ≃ V) (k : ℕ) (v : V) := decide ((time v).val < k)

theorem halfway (time : V ≃ V) : Balanced (prefixCut time 7) := by
  unfold Balanced
  rw [← card_range 7]
  apply card_bij (fun i _ => (time i).val)
  · intro i hi
    exact mem_range.mpr (of_decide_eq_true (mem_filter.mp hi).2)
  · exact fun _ _ _ _ h => time.injective (Fin.ext h)
  · intro i hi
    have lt := mem_range.mp hi
    let j : V := ⟨i, by omega⟩
    exact ⟨time.symm j, by simp [prefixCut, j, lt], by simp [j]⟩

def order : V ≃ V where
  toFun := ![13,12,8,11,5,1,3,10,7,6,9,4,2,0]
  invFun := ![13,5,12,6,11,4,9,8,2,10,7,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem at_seven : prefixCut order 7 = side 14960 := by
  funext v
  fin_cases v <;> rfl

def halfSide (i : Fin 14) : V → Bool :=
  if i.val < 7 then prefixCut order i else (!prefixCut order (i.val+1) ·)

def counts : List ℕ := [1, 3, 6, 12, 24, 48, 66, 96, 48, 36, 27, 9, 3, 1]

def assignments : List ℕ :=
  [0x0,
   0x440000000000000000000,
   0x854000000000000000000000303000000000000000,
   0xa05550c033300000000000000000000000000000000000000f000f000000000000000000000000000000,
   0xaa0055555500c300c33ccc000000000000000000000000000000000000000000000000000000000000000c3c3003030f00ff000000ff000000000000000000000000000000000000000000000000000000000000,
   0xaaaa00005555555555550000cc0f0000f03333f0f3300000f003c003c00f0f3030f0330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00ff00f00000f000f00ff0000ffff000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xaaa07c00000f81555557e0faaa8000000cc3066200119830cccf34076660194000f038cc00000cc703c3f1ccd61e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c310c7f8c230c0000c2308018c630ff000f801ffe007c0000001f00007c00fff000003fffff00000000000000003fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xaa0f00ff00000000ff00f05555f0ff00fff5500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c399009999000099990099c33c66aa0066acca0066aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2266442263c6442266443003111133111031331111330f00f00f000f0ff0f000f00f00000f000f00000f0f0f0f00ff0000ff0000ffff0000ff0000000000ff000000ff0000ffff00000000ffffffff000000000000000000000000ffffffff,
   0xaa0f0000f05555f0f5500000000000000000000000000000000000000000000000000000c309900990c33ca06cc06a000000000000000000000000000000000000000000000000000000000000000000000000000c6423c4263003131033110f00000000000000000000000000f00ff00f00000f000f00ff0000ffff000000000000ffff,
   0x9099099096a06a06a00000000000000000000000000000000000000000000000000000002642642641131131130000000000000000000f00f00f000f00f00f000fff000000000fff,
   0x4924924492492400000000000001c0e070070381c01ff0000001ff,
   0x491247007,
   0x11,
   0x0]

def selected (s : V → Bool) := (List.finRange 14).filter s

theorem selected_mem (s : V → Bool) : ∀ v, s v = true → v ∈ selected s :=
  fun _ h => List.mem_filter.mpr ⟨List.mem_finRange _, h⟩

def checkSide (i : Fin 14) : Bool :=
  let s := halfSide i
  let n := counts.getD i 0
  decide (n ≤ 96) && completeSamples edges s (selected s) (panel n (assignments.getD i 0)) 1 n

set_option maxHeartbeats 1800000 in
theorem samples_cover (i : Fin 14) : checkSide i = true := by
  fin_cases i <;> decide +kernel

theorem short_bound (K : Type*) [Field K] (i : Fin 14) : width K (halfSide i) ≤ 96 := by
  have t := samples_cover i
  simp only [checkSide, Bool.and_eq_true, decide_eq_true_eq] at t
  have h := completeSamples_sound (selected_mem _) t.2
  exact (h.bound K).trans (by rw [Fintype.card_fin]; exact t.1)

theorem unbalanced (K : Type*) [Field K] (k : ℕ) (lim : k ≤ 14) (ne : k ≠ 7) :
    width K (prefixCut order k) ≤ 96 := by
  by_cases lt : k < 7
  · have h := short_bound K ⟨k,by omega⟩
    simpa [halfSide, lt] using h
  · have h := short_bound K ⟨k-1,by omega⟩
    have no : ¬ k-1 < 7 := by omega
    simpa [halfSide, no, show k-1+1 = k by omega, complement] using h

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
