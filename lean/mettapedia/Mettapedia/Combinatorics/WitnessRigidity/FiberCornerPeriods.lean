import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerCover
import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveOptions

/-!
# A congruence for repairing changes in a finite sum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I V : Type} [AddCancelCommMonoid V]
variable {a b c d : V} {C : Finset V} {U : Finset I}

/-- Translating the available repairs by either sum gives the same set. -/
def Same (C : Finset V) (x y : V) :=
  C.image (fun t => x+t) = C.image (fun t => y+t)

@[refl] theorem Same.refl (C : Finset V) (x : V) : Same C x x := rfl

theorem Same.symm (h : Same C a b) : Same C b a := Eq.symm h

theorem Same.trans (h : Same C a b) (h' : Same C b c) : Same C a c := Eq.trans h h'

theorem Same.get (h : Same C a b) (hd : d ∈ C) : ∃ t ∈ C, b+t = a+d :=
  mem_image.mp (h ▸ mem_image_of_mem (fun t => a+t) hd :
    a+d ∈ C.image (fun t => b+t))

theorem same_add (c : V) : Same C (c+a) (c+b) ↔ Same C a b := by
  have he (x : V) : C.image (fun t => c+x+t) =
      (C.image (fun t => x+t)).image (fun t => c+t) := by
    simp [image_image,add_assoc,Function.comp_def]
  rw [Same,he,he,Same]
  exact ⟨fun e => image_injective (fun _ _ h => add_left_cancel (a := c) h) e,fun h => by rw [h]⟩

theorem Same.add (h : Same C a b) (h' : Same C c d) : Same C (a+c) (b+d) := by
  refine ((same_add _).mpr h').trans ?_
  rw [add_comm a,add_comm b]
  exact (same_add _).mpr h

theorem Same.sum {f g : I → V} (h : ∀ i ∈ U, Same C (f i) (g i)) :
    Same C (∑ i ∈ U, f i) (∑ i ∈ U, g i) := by
  induction U using Finset.induction_on with
  | empty => exact Same.refl _ _
  | @insert i U hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem period (h : ∀ b ∈ C, a+b ∈ C) : Same C a 0 := by
  unfold Same
  simp only [zero_add,image_id']
  exact eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective C (fun _ _ h => add_left_cancel h)).ge

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
