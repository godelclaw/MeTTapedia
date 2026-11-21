import MettapediaFourColor.MatchedWheelSaturatedSourceColouring

/-!
# Geometric wheel recognition supplies the leafless source colouring case

The actual retained hats meet two distinct petals, so the normalized
source consumer needs no additional leaflessness premise. The input
residual consists of independent geometric properties of the immediate
wheel quotient. Existence of that residual after arbitrary subsequent
folds is not a conclusion here.
-/
namespace FourColor.GeometricWheelSourceColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (atDegree : G.degree d.fst = n + 5)
  (pairs : Finset (EvenWheelBoundaryReading.Index n))
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (GeometricWheelIndependentHats.petal rotation d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
  (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
  (F : MatchedWheelFacialNormalization.Form rotation geometry.triangular
    (GeometricMatchedWheel.occurrence rotation geometry d atDegree pairs profile even disjoint))
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family
    (GeometricMatchedWheel.occurrence rotation geometry d atDegree pairs profile even disjoint))
      ())).Connected)

local notation "P" => GeometricMatchedWheel.occurrence rotation geometry d atDegree pairs profile
  even disjoint
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "c" => MatchedWheelSourceContinuation.marker rotation geometry.triangular
  (GeometricMatchedWheel.occurrence rotation geometry d atDegree pairs profile even disjoint)
  F sphere boundary

include sphere boundary in
theorem colourable (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v)
    (odd : (NativeCoreParity.oddOutside S c).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual S c) : G.Colorable 4 := by
  have long : 6 ≤ (P).n + 2 := by
    change 6 ≤ n + 5
    obtain ⟨k,equal⟩ := even
    omega
  exact MatchedWheelSaturatedSourceColouring.colourable rotation geometry.triangular P F outer
    sphere boundary long
    (MatchedWheelClusterLeaves.geometric_hats rotation geometry d atDegree pairs profile even
      disjoint) originalDegrees remote odd remaining

end
end FourColor.GeometricWheelSourceColouring
