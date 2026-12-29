import Mathlib.Logic.Equiv.Fintype
import Mettapedia.Combinatorics.WitnessRigidity.LabelBudget

/-!
# Exchanging a point between two color classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {f g : Y → L} {a b : L} {u : Y}

def classOf (f : Y → L) (a : L) := univ.filter (fun y => f y = a)

def sizeOfClass (f : Y → L) (a : L) := (classOf f a).card

@[simp] theorem mem_classOf {z : Y} : z ∈ classOf f a ↔ f z = a := by simp [classOf]

def move (f : Y → L) (u : Y) (b : L) := Function.update f u b

omit [Fintype Y] in
@[simp] theorem moved : move f u b u = b := by simp [move]

omit [Fintype Y] in
theorem stayed {y : Y} (h : y ≠ u) : move f u b y = f y := by simp [move,h]

theorem class_loss (hu : f u = a) (hn : a ≠ b) :
    sizeOfClass (move f u b) a + 1 = sizeOfClass f a := by
  have he : classOf (move f u b) a = (classOf f a).erase u := by
    ext x
    by_cases h : x = u
    · simp [h,hn.symm]
    · simp [h,stayed h]
  unfold sizeOfClass
  rw [he,card_erase_of_mem (mem_classOf.mpr hu),Nat.sub_add_cancel
    (card_pos.mpr ⟨_,mem_classOf.mpr hu⟩)]

theorem class_gain (hu : f u = a) (hn : a ≠ b) :
    sizeOfClass (move f u b) b = sizeOfClass f b + 1 := by
  have he : classOf (move f u b) b = insert u (classOf f b) := by
    ext x
    by_cases h : x = u
    · simp [h]
    · simp [h,stayed h]
  unfold sizeOfClass
  rw [he,card_insert_of_notMem (by simp [hu,hn])]

theorem class_other (hu : f u = a) {c : L} (ha : c ≠ a) (hb : c ≠ b) :
    sizeOfClass (move f u b) c = sizeOfClass f c := by
  unfold sizeOfClass
  congr 1
  ext x
  by_cases h : x = u
  · simp [h,hu,ha.symm,hb.symm]
  · simp [stayed h]

theorem class_sum [Fintype L] (f : Y → L) : (∑ a, sizeOfClass f a) = Fintype.card Y := by
  have he (a : L) : sizeOfClass f a = ∑ y, tick (f y = a) := tick_sum.symm
  simp_rw [he]
  rw [sum_comm]
  simp [tick_total]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
