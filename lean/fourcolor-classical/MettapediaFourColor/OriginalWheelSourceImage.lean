import MettapediaFourColor.NativeOneSidedParallel
import MettapediaFourColor.NativeWheelCurvature

/-!
# The actual wheel entry supplies an exact original-source image

Faithful vertex-orbit labels identify the native graph with the actual
wheel quotient. Its core fibre is precisely the geometric wheel cluster.
A subsequent source-preserving cap reduction therefore retains an exact
graph image of the same original source, together with actual darts and
complete colouring reconstruction.
-/
namespace FourColor.OriginalWheelSourceImage
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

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
  (F : CoreWheelNormalization.Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "L" => NativeWheelCurvature.labels rotation geometry d degree profile even F sphere
local notation "R" => NativeTriangularRealization.rotation F outer

/-- The source vertex map is supplied by the faithful geometric labels. -/
def quotient : V → Orbit F.map.node := (L).symm ∘ CoreWheelRemote.quotient P

theorem graph : G.map (quotient rotation geometry d degree profile even F sphere) =
    rotationPrimalGraph R := by
  change G.map ((L).symm ∘ CoreWheelRemote.quotient P) = _
  rw [← SimpleGraph.map_map]
  change (CoreWheelRemote.graph P).map (L).symm = _
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,atX,atY⟩
    apply (NativeNormalizedLabels.adjacency F
      (NativeWheelCurvature.faithful rotation geometry d degree profile even sphere)
      outer u v).mpr
    change (CoreWheelRemote.graph P).Adj (L u) (L v)
    rw [← atX,← atY,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact edge
  · intro edge
    have actual := (NativeNormalizedLabels.adjacency F
      (NativeWheelCurvature.faithful rotation geometry d degree profile even sphere)
      outer u v).mp edge
    exact ⟨edge.ne,L u,L v,actual,(L).symm_apply_apply u,(L).symm_apply_apply v⟩

theorem core_fibre (core : Orbit F.map.node)
    (atCore : L core = CoreWheelRemote.quotient P (P).hub) (v : V) :
    quotient rotation geometry d degree profile even F sphere v = core ↔ v ∈ (P).cluster := by
  change (L).symm (CoreWheelRemote.quotient P v) = core ↔ _
  rw [Equiv.symm_apply_eq,atCore]
  exact JointWheelQuotient.quotient_eq_hub_iff
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v

/-- Every supplied continuation retains the original graph observation. -/
theorem continued (B : NativeSourceNormalization.Form R) :
    G.map (B.quotient ∘ quotient rotation geometry d degree profile even F sphere) =
      rotationPrimalGraph B.map := by
  rw [← SimpleGraph.map_map,graph rotation geometry d degree profile even F outer sphere,
    B.graph_image]

end
end FourColor.OriginalWheelSourceImage
