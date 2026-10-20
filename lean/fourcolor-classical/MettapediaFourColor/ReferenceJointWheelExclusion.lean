import MettapediaFourColor.JointWheelSupply
import MettapediaFourColor.JointWheelCarrierRepair
import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.ReferenceSixStarSupply

/-!
# The supplied joint operation in actual reference planar induction

Reference minimality supplies the explicit geometric domain and full
planar smaller-map colouring. The constructive joint operation supplies
the actual carrier, compatible whole reconstruction and strict original
dart descent. Minimality is used only here, after constructing the batch.
No preservation of the degree-five/six subclass is required.
-/

namespace FourColor.ReferenceJointWheelExclusion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence
open ReferenceEvenWheelExclusion (original native dualGraph)

noncomputable section
attribute [local instance] Classical.propDecidable
local instance {W : Type*} : DecidableEq W := Classical.typeDecidableEq W
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (G : Hypermap D) (minimal : G.MinimalCounterExample) (point : D)

local instance : Fintype (OrbitFace (original G minimal point).toRotationSystem) :=
  Fintype.ofFinite _

abbrev rotation := MinimalExceptionalEmbedding.rotation
  (original G minimal point) (native G minimal point)

/-- Only geometric consequences of reference minimality are supplied to
the constructive recognizer; no noncolourability field is passed onward. -/
theorem geometry : WheelGeometricDomain.Data (rotation G minimal point) := by
  exact {
    cyclic := MinimalExceptionalEmbedding.cyclic (original G minimal point) (native G minimal point)
    triangular := MinimalExceptionalEmbedding.triangular
      (original G minimal point) (native G minimal point)
    triangle_facial := fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial
      (original G minimal point) (native G minimal point)
    four_cycle_chord := fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord
      (original G minimal point) (native G minimal point)
    five_filling := InducedFiveCycleFilling.common_neighbor
      (original G minimal point) (native G minimal point)
    minimum_degree := EvenWheelHatPaths.minimum_degree
      (original G minimal point) (native G minimal point)
  }

theorem sphere : SphericalSixStarSupply.Sphere (dualGraph G minimal point)
    (rotation G minimal point) :=
  TriangularRotationSphere.of_curvature (rotation G minimal point)
    (geometry G minimal point).triangular
    (EvenWheelExteriorConnected.ambient_connected
      (original G minimal point) (native G minimal point))
    (geometry G minimal point).cyclic (ReferenceSixStarSupply.curvature G minimal point)

variable {I : Type} [Finite I]
  (P : I → MatchedWheelOccurrence.Data (dualGraph G minimal point))
  (separated : JointWheelQuotient.Separated P) (apart : JointWheelExterior.NoCross P)
  (boundaries : ∀ i, ((dualGraph G minimal point).induce
    (JointWheelExterior.boundary P i)).Connected)

include separated apart boundaries in
/-- Full planar minimality consumes the one actual simultaneous smaller
map and its complete colouring witness, then reconstructs the whole map. -/
theorem exclude (i : I) : False := by
  let R := rotation G minimal point
  let tri := (geometry G minimal point).triangular
  let q := JointWheelQuotient.quotient P separated
  let H := QuotientDartGeometry.carrier R tri q
  let : Fintype {d : (dualGraph G minimal point).Dart // QuotientDartGeometry.keep q d} :=
    Fintype.ofFinite _
  obtain ⟨admissible, strict⟩ := JointWheelCarrierRepair.smaller_admissible R tri
    (sphere G minimal point) P separated apart boundaries i
  have smaller : Nat.card {d : (dualGraph G minimal point).Dart //
      QuotientDartGeometry.keep q d} < Nat.card D :=
    strict.trans_eq (ReferenceEvenWheelExclusion.dart_count G minimal point)
  obtain ⟨k, proper⟩ := minimal.minimal H.dual admissible smaller
  have graph_colouring : H.GraphColoring k := (Hypermap.coloring_dual_iff k).mp proper
  obtain ⟨C, full, _⟩ := JointWheelCarrierRepair.reconstruct R tri (sphere G minimal point)
    P separated apart boundaries k graph_colouring
  apply ActualDualContract.not_colorable (original G minimal point) (native G minimal point)
  refine ⟨fun d => full d.fst, ?_, ?_⟩
  · intro d same
    exact full.valid d.adj same.symm
  · intro d
    exact congrArg full ((rotation G minimal point).vertexRotation_fst d)

/-- The quantitative supplier is consumed through simultaneous planar
reconstruction. The residual bound uses no single-star exclusion theorem. -/
theorem at_most_seventy_two
    (degrees : ∀ v, (dualGraph G minimal point).degree v = 5 ∨
      (dualGraph G minimal point).degree v = 6) :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤ 72 := by
  obtain ⟨selected, P, _hubs, separated, apart, boundaries, budget⟩ :=
    JointWheelSupply.supplied (rotation G minimal point) (geometry G minimal point)
      (sphere G minimal point) degrees
  by_contra large
  have positive : 0 < selected.card := by omega
  obtain ⟨v, member⟩ := Finset.card_pos.mp positive
  exact exclude G minimal point P separated apart boundaries ⟨v, member⟩

end
end FourColor.ReferenceJointWheelExclusion
