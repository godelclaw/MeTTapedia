import MettapediaFourColor.LocalPortRimMirror
import MettapediaFourColor.LocalPortArcMove
import MettapediaFourColor.LocalPortArcMirror

/-!
# Reverse the reading of a moving seam without changing the outside graph
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc
open RimStep

variable {O T : Layout n (s + 2)}

theorem Mirror.ready (angles : Mirror O T) (w : Word (s+2)) (win : Ready O w) :
    Ready T (RimStep.flip 0 w) := by
  obtain ⟨c,y,h,m⟩ := win
  refine ⟨c,fun i => y (opposite i),?_,?_⟩
  · simpa only [fixed, RimStep.flip, sub_self] using h
  intro i
  refine ⟨(m _).1,?_,?_⟩
  · have ne := ((m (opposite (i+1))).2.1).symm
    rwa [show opposite (i+1)+1 = opposite i by unfold opposite; abel] at ne
  intro ne u
  obtain ⟨t,eq⟩ := angles.contacts i ne u
  have far : opposite i ≠ last n := by
    intro he
    apply ne
    rw [← fixed,← he]
    unfold opposite
    abel
  simpa only [RimStep.flip,zero_sub,← eq,neg_neg] using (m (opposite i)).2.2 far t

theorem Mirror.via (angles : Mirror O T) {i j : ℕ}
    (align : atSlot (s := s) j = 0 - atSlot i) (law : Via O i) : Via T j := by
  unfold Via
  rw [align]
  exact flip_rule 0 angles.ready law

end Arc
end
end FourColor.Augment.Local.Port.Wheel
