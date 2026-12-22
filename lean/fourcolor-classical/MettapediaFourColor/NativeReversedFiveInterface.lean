import MettapediaFourColor.NativeInwardPortSupply
import MettapediaFourColor.ReversedBoundaryOrbit
import MettapediaFourColor.ReversedBoundaryExact

/-!
# The actual reversed circuit after peeling a native five-cut

Original spherical five/six geometry supplies the next exact cut,
its outside boundary, the complete port cases and an entered dart.
Propagation therefore reaches every reversed dart of the old circuit.
No source colouring or favourable boundary assignment is assumed.
-/
namespace FourColor.NativeReversedFiveInterface

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open InducedRotationStep ReversedBoundaryLocal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem circuit (cut : ExactSizedCyclicEdgeCut H 5)
    (old : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : old.walk.length = 10) :
    ∃ new : BoundaryCycle D (exteriorSide D {f | cut.side f} old),
      ∀ d ∈ old.walk.darts,
        OnBoundary D (exteriorSide D {f | cut.side f} old) new (ambient _ d).symm := by
  obtain ⟨next,inside,_,_⟩ := ExactFivePeeling.inward rotation sphere degrees cut old large ten
  obtain ⟨_,⟨right⟩⟩ := NativeFiveCutBoundaries.boundaries_of_matching rotation sphere degrees
    next (ExactFivePeeling.matching rotation sphere degrees next)
  have new : BoundaryCycle D (exteriorSide D {f | cut.side f} old) := by
    rw [inside] at right
    exact right
  have uniqueNew : Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem (· ∈ exteriorSide D {f | cut.side f} old) =>
        p.val.val.fst) := by
    have unique := ExactFivePeeling.port_unique rotation sphere degrees next.compl
    change Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem (fun f => ¬ next.side f) => p.val.val.fst)
      at unique
    rw [inside] at unique
    exact unique
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have noIsolated := InducedShoreRotation.no_isolated_of_connected_cycle
    {f | cut.side f} shores.1 cut.hinside_cycle
  refine ⟨new,?_⟩
  exact ReversedBoundaryOrbit.all D _
    (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)) old noIsolated
    (ExactFivePeeling.port_unique rotation sphere degrees cut) new uniqueNew
    (NativeInwardPortSupply.supply rotation sphere degrees cut old large ten)
    (NativeInwardPortSupply.seed rotation sphere degrees cut old large ten new uniqueNew)

include sphere degrees in
theorem ordered_circuit (cut : ExactSizedCyclicEdgeCut H 5)
    (old : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : old.walk.length = 10) :
    ∃ new : BoundaryCycle D (exteriorSide D {f | cut.side f} old),
      new.walk.length = 10 ∧
      (∀ x : (H).Dart,
        OnBoundary D (exteriorSide D {f | cut.side f} old) new x ↔
        ∃ d ∈ old.walk.darts, (ambient _ d).symm = x) ∧
      (∀ (d : ((H).induce {f | cut.side f}).Dart), d ∈ old.walk.darts →
        ∀ (e : ((H).induce (exteriorSide D {f | cut.side f} old)).Dart),
          e ∈ new.walk.darts → ambient _ e = (ambient _ d).symm →
          ambient _ ((InducedShoreRotation.inducedData D _ new.outer).toRotationSystem.phi e) =
            (ambient _ (BoundaryRotationCorners.predecessor D _ old d)).symm) := by
  obtain ⟨new,complete⟩ := circuit rotation sphere degrees cut old large ten
  refine ⟨new,?_,?_,?_⟩
  · exact (ReversedBoundaryExact.length_eq D _ _ old new complete).trans ten
  · intro x
    constructor
    · rintro ⟨e,onNew,rfl⟩
      obtain ⟨d,onOld,actual⟩ := ReversedBoundaryExact.exhaustive D _ _ old new complete e onNew
      exact ⟨d,onOld,actual.symm⟩
    · rintro ⟨d,onOld,rfl⟩
      exact complete d onOld
  · intro d onOld e onNew entered
    exact ReversedBoundaryExact.step D _ _ old new complete d onOld e onNew entered

include sphere degrees in
theorem unfilled_source (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      ∃ old : BoundaryCycle D {f | cut.side f}, old.walk.length = 10 ∧
        ∃ new : BoundaryCycle D (exteriorSide D {f | cut.side f} old),
          new.walk.length = 10 ∧
          ∀ x : (H).Dart,
            OnBoundary D (exteriorSide D {f | cut.side f} old) new x ↔
              ∃ d ∈ old.walk.darts, (ambient _ d).symm = x := by
  obtain ⟨cut,separates,leftSize,rightSize,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  obtain ⟨old,_,ten,_,_⟩ := ExactFivePeeling.ten_geometry rotation sphere degrees cut
    (by omega) (by omega)
  obtain ⟨new,newTen,exactSupport,_⟩ :=
    ordered_circuit rotation sphere degrees cut old (by omega) ten
  exact ⟨cut,separates,old,ten,new,newTen,exactSupport⟩

end
end FourColor.NativeReversedFiveInterface
