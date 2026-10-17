import Mettapedia.GraphTheory.FourColor.L0FarPairColours

/-! # Colour-aware separation of the far source

A proposed vertex collision identifies two complete ordered stars.
Joint rotation and known reversal preserve that same identification.
The prescribed colours and short-cycle exclusions refute every collision,
without assuming distinct source vertices or selecting another field.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairSeparation

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open L0FarPairTrace
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def terminal (a b : Slot) : Bool := decide (colours a≠colours b) || diagram.girthApart a b

private theorem checked_separation : ∀ u v : Vertex, u≠v → ∀ s : Fin 3,
    diagram.separatesWith terminal 4 (u,0) (v,s)=true := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V} (F : Realization diagram G)
  (paint : G.Dart → Color) (read : ∀ d, paint (F.dart d)=colours d)

include paint read in
theorem terminal_sound
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (a b : Slot) (checked : terminal a b=true) : F.dart a≠F.dart b := by
  simp only [terminal,Bool.or_eq_true] at checked
  rcases checked with different | short
  · intro same
    exact (of_decide_eq_true different) ((read a).symm.trans
      ((congrArg paint same).trans (read b)))
  · exact F.girthApart_sound triangles squares short

include paint read in
/-- The entire source is injective under its actual prescribed field.
The terminal test is a structural graph/colour check, not a repair table. -/
theorem vertex_injective
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) : Function.Injective F.vertex := by
  intro u v same
  by_contra ne
  obtain ⟨s,reading⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  exact F.separatesWith_sound terminal (terminal_sound F paint read triangles squares)
    (checked_separation u v ne s) reading.symm

end Mettapedia.GraphTheory.FourColor.L0FarPairSeparation
