import MettapediaFourColor.FiveCycleNativeReconstruction
import MettapediaFourColor.BirkhoffFanJointColouring

/-!
# The existing five fan fillings jointly reconstruct an actual pentagonal cut

Individual fan contracts need not imply the reference paired-port contracts.
Their whole family, together with the cone, supplies a checked alternative
Birkhoff basis. Complete colourings of the twelve already constructed
fan/cone children therefore reconstruct the source. Admission of those
children remains a separate geometric obligation.
-/
namespace FourColor.FiveCycleNativeFanReconstruction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))
  (reverse : NativeFaceSideRotation.Cut rotation.toRotationSystem (fun f => ¬ side f)
    (FiveCycleNativeDisk.cut C))

local notation "left" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "right" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C)
  (fun f => ¬ side f)
local notation "leftPoint" => FiveCycleOrderedInterface.point rotation C side
local notation "rightPoint" => FiveCycleOrderedInterface.point rotation C (fun f => ¬ side f)

local instance {U : Type} [DecidableEq U] (predicate : U → Prop) :
    DecidableEq {u // predicate u} := Subtype.instDecidableEq

theorem reconstruct
    (aCone : (FiveCycleNativeCone.graph rotation C side cut).Coloring Color)
    (aFans : ∀ i : Fin 5, (rotationPrimalGraph
      (FiveCycleFanFillings.map rotation sphere C side cut i)).Coloring Color)
    (bCone : (FiveCycleNativeCone.graph rotation C (fun f => ¬ side f) reverse).Coloring Color)
    (bFans : ∀ i : Fin 5, (rotationPrimalGraph
      (FiveCycleFanFillings.map rotation sphere C (fun f => ¬ side f) reverse i)).Coloring Color) :
    ∃ a : (G.induce (left : Set V)).Coloring Color,
      ∃ b : (G.induce (right : Set V)).Coloring Color,
        ∃ whole : G.Coloring Color,
          (∀ v (h : v ∈ left), whole v = a ⟨v,h⟩) ∧
          (∀ v (h : v ∈ right), whole v = b ⟨v,h⟩) := by
  have step (i : Fin 5) : G.Adj (C i) (C (i + 1)) :=
    C.map_adj_iff.mpr (by fin_cases i <;> decide)
  obtain ⟨a,b,compatible⟩ := BirkhoffFanJointColouring.compatible
    (G.induce (left : Set V)) (leftPoint) (G.induce (right : Set V)) (rightPoint)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut)
    (FiveCycleOrderedInterface.closed rotation sphere C (fun f => ¬ side f) reverse)
    step step
    (FiveCycleNativeCone.shoreColouring rotation sphere C side cut aCone)
    (aCone (NativeDiskCone.apex (FiveCycleNativeDisk.raw rotation C side cut)))
    (FiveCycleOrderedInterface.cone_avoids_apex rotation sphere C side cut aCone)
    (fun i => FiveCycleFanFillings.sourceColour rotation sphere C side cut i (aFans i))
    (fun i j h => FiveCycleFanFillings.root_different rotation sphere C side cut i (aFans i) j h)
    (FiveCycleNativeCone.shoreColouring rotation sphere C (fun f => ¬ side f) reverse bCone)
    (bCone (NativeDiskCone.apex (FiveCycleNativeDisk.raw rotation C _ reverse)))
    (FiveCycleOrderedInterface.cone_avoids_apex rotation sphere C _ reverse bCone)
    (fun i => FiveCycleFanFillings.sourceColour rotation sphere C _ reverse i (bFans i))
    (fun i j h => FiveCycleFanFillings.root_different rotation sphere C _ reverse i (bFans i) j h)
  exact FiveCycleNativeReconstruction.glue rotation sphere C side cut a b compatible

end
end FourColor.FiveCycleNativeFanReconstruction
