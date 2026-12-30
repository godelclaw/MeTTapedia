import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthPins

/-!
# The two budgets of a restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

def level (s : Pins I) (a : Option Bool) := univ.filter (fun i => s i = a)

def zeros (s : Pins I) := (level s (some false)).card

def ones (s : Pins I) := (level s (some true)).card

def holes (s : Pins I) := (level s none).card

def support (s : Pins I) := univ \ level s none

def fresh (s t : Pins I) := level s none ∩ support t

def positive (s t : Pins I) := level s none ∩ level t (some true)

def width (s t : Pins I) := (positive s t).card

omit [DecidableEq I] in
@[simp] theorem mem_level {c : Option Bool} : i ∈ level s c ↔ s i = c := by simp [level]

@[simp] theorem mem_support : i ∈ support s ↔ s i ≠ none := by simp [support]

@[simp] theorem mem_fresh : i ∈ fresh s t ↔ s i = none ∧ t i ≠ none := by simp [fresh]

@[simp] theorem mem_positive : i ∈ positive s t ↔ s i = none ∧ t i = some true := by
  simp [positive]

theorem total (s : Pins I) : zeros s + ones s + holes s = Fintype.card I := by
  have he : level s (some false) ∪ level s (some true) = support s := by
    ext i
    cases h : s i with
    | none => simp [h]
    | some b => cases b <;> simp [h]
  have hd : Disjoint (level s (some false)) (level s (some true)) := by
    simp [disjoint_left]
    exact fun i hi => by rw [hi];decide
  unfold zeros ones holes
  rw [← card_union_of_disjoint hd,he,support,card_sdiff_add_card_eq_card (subset_univ _),
    card_univ]

theorem pin_count (hi : s i = none) (c : Bool) :
    zeros (pin s i c) = zeros s + if c then 0 else 1 := by
  cases c
  · have hh : level (pin s i false) (some false) = insert i (level s (some false)) := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      simp [pin_there hj,hj]
    simp [zeros,hh,hi]
  · have hh : level (pin s i true) (some false) = level s (some false) := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      simp [pin_there hj]
    simp [zeros,hh]

theorem pin_width (hi : i ∈ positive s t) (b : Bool) :
    width s t = width (pin s i b) t + 1 := by
  have he : positive (pin s i b) t = (positive s t).erase i := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [pin_there hj,hj]
  unfold width
  rw [he,card_erase_of_mem hi,Nat.sub_add_cancel (card_pos.mpr ⟨_,hi⟩)]

theorem dead (hi : i ∈ positive s t) : ¬ Live (pin s i false) t :=
  fun h => Bool.false_ne_true (h.agree (pin_here ..) (mem_positive.mp hi).2)

theorem forced (ht : Fits t (upper s)) (hw : width s t = 0) : Refines s t := by
  intro i b hb
  cases hs : s i with
  | none =>
    have hh := ht i b hb
    simp [upper,hs] at hh
    subst b
    exact False.elim ((card_pos.mpr (show (positive s t).Nonempty from
      ⟨i,mem_positive.mpr ⟨hs,hb⟩⟩)).ne' hw)
  | some c => exact congrArg some ((upper_fits s i c hs).symm.trans (ht i b hb))

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
