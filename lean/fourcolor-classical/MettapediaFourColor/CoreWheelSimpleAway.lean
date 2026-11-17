import MettapediaFourColor.CoreWheelFacialParity
import MettapediaFourColor.NativeQuotientSimpleCore

/-!
# The original native wheel entry confines parallel edges to its core

Actual edge ancestry, rather than facial ancestry, reads both endpoints
in the original simple graph. Singleton exterior quotient fibres force
every off-core native edge to be unique.
-/
namespace FourColor.CoreWheelSimpleAway

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelFacialNormalization.Form rotation geometry d degree profile even)

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer : F.Dart) (core : ReferenceRotationRealization.Orbit F.map.node)
    (atCore : NativeWheelCurvature.labels rotation geometry d degree profile even
      F.toForm sphere core = q (P).hub) :
    NativeSimpleCore.Away (NativeTriangularRealization.rotation F.toForm outer) core := by
  let R := NativeTriangularRealization.rotation F.toForm outer
  let L := NativeWheelCurvature.labels rotation geometry d degree profile even F.toForm sphere
  apply NativeQuotientSimpleCore.supplied R G q (P).hub L core
    (CoreWheelRemote.single_core P) L.injective atCore
    (fun x => (F.projection x).val)
  · intro x y same
    exact F.injective (Subtype.ext same)
  · intro x
    exact NativeWheelCurvature.label_value rotation geometry d degree profile even
      F.toForm outer sphere x
  · intro x
    have value := NativeWheelCurvature.label_value rotation geometry d degree profile even
      F.toForm outer sphere ((R).alpha x)
    rw [NativeTriangularRealization.edge_projection] at value
    exact value

end
end FourColor.CoreWheelSimpleAway
