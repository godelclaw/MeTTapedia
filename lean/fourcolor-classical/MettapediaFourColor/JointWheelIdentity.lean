import MettapediaFourColor.JointWheelReconstruction

/-!
# The empty simultaneous wheel operation is the identity

With no selected wheel, every vertex fibre is a singleton and every
original dart survives. The graph is unchanged up to the displayed
literal quotient equivalence; edge, node and face permutations retain
their original dart observations.
-/

namespace FourColor.JointWheelIdentity

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V I : Type*} {G : SimpleGraph V} [IsEmpty I]
  (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)

theorem quotient_injective : Function.Injective (quotient P separated) := by
  intro x y same
  exact singleton_fibre P separated (fun i => isEmptyElim i) same

def graphIso : G ≃g source P separated :=
  SimpleGraph.Iso.map (Equiv.ofBijective (quotient P separated)
    ⟨quotient_injective P separated, quotient_surjective P separated⟩) G

theorem kept (d : G.Dart) : QuotientDartGeometry.keep (quotient P separated) d :=
  fun same => d.adj.ne (quotient_injective P separated same)

def dartEquiv : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} ≃ G.Dart :=
  Equiv.subtypeUnivEquiv (kept P separated)

variable (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)

theorem permutations (d : {d : G.Dart //
    QuotientDartGeometry.keep (quotient P separated) d}) :
    ((QuotientDartGeometry.carrier rotation tri (quotient P separated)).edge d).val =
      (QuotientDartGeometry.original rotation).edge d.val ∧
    ((QuotientDartGeometry.carrier rotation tri (quotient P separated)).node d).val =
      (QuotientDartGeometry.original rotation).node d.val ∧
    ((QuotientDartGeometry.carrier rotation tri (quotient P separated)).face d).val =
      (QuotientDartGeometry.original rotation).face d.val := by
  refine ⟨rfl, ?_, ?_⟩
  · exact TriangleFaceRestriction.node_step_of_kept _ _ _ _ _ d (kept P separated _)
  · change (TriangleFaceRestriction.next (QuotientDartGeometry.original rotation).face
      (QuotientDartGeometry.keep (quotient P separated)) d).val = _
    simp only [TriangleFaceRestriction.next, dite_eq_left (kept P separated _)]

end
end FourColor.JointWheelIdentity
