import MettapediaFourColor.NativeFivePortSlab
import MettapediaFourColor.FivePortSideSupport

/-!
# Complete source fields propagate across an actual native peeling layer

The source geometry supplies the physical slab and both exact cut
interfaces. The input invariant therefore grows from the actual inner
shore to the actual old shore. All original darts and their shared seam
colours are retained. No colouring of the old shore is assumed.
-/
namespace FourColor.NativeFivePortColouringStep

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open TubeSlab
open FivePortLayerReflection (Good)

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

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)
  (large : 6 ≤ Nat.card {f // cut.side f})

local notation "RS" => Data.toRotationSystem H D
local notation "inside" => NativeFivePortSlab.innerSide rotation sphere degrees cut boundary
local notation "S" => NativeFivePortSlab.slab rotation sphere degrees cut boundary ten large
local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten
local notation "five" => NativeFivePortRoles.five rotation sphere degrees cut boundary ten

theorem input_order : (S).inEquiv =
    NativeFivePortInterfaces.innerOrder rotation sphere degrees cut boundary ten large := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply Subtype.ext
  change (NativeFivePortSlab.ambient rotation sphere degrees
    cut boundary ten (.inr (.inl i))).symm =
    (NativeFivePortInterfaces.innerPort rotation sphere degrees cut boundary ten large i).val.val
  rw [NativeFivePortSlab.inward_exact rotation sphere degrees cut boundary ten large]
  rfl

theorem output_dart (i : Fin 5) :
    ((S).outEquiv i).val.val =
      (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten i).val.val :=
  NativeFivePortSlab.outward_exact rotation sphere degrees cut boundary ten i

theorem step
    (good : Good (FivePortSideSupport.kinds RS inside
      (NativeFivePortInterfaces.innerOrder rotation sphere degrees cut boundary ten large))) :
    Good (FivePortSideSupport.kinds RS cut.side
      (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten)) := by
  have input : Good (FivePortSideSupport.kinds RS inside (S).inEquiv) := by
    rw [input_order rotation sphere degrees cut boundary ten large]
    exact good
  have grown := FivePortSideSupport.preserves RS inside mask five S input
  apply FivePortLayerReflection.good_mono _ grown
  intro a supported
  obtain ⟨complete,observed⟩ :=
    (FivePortSideSupport.mem_kinds RS (S).inner' (S).outEquiv a).mp supported
  have sides : ∀ v, (S).inner' v ↔ cut.side v := by
    intro v
    rw [NativeFivePortSlab.recovered_side rotation sphere degrees cut boundary ten large]
  apply (FivePortSideSupport.mem_kinds RS cut.side
    (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten) a).mpr
  refine ⟨FivePortSideSupport.moveSide RS (S).inner' sides complete,?_⟩
  intro i
  change complete.color _ = FivePortJointSupport.rawWord a i
  have actual :
      (⟨(NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten i).val.val,
        (sides _).mpr
          (NativeFivePortInterfaces.outerOrder rotation sphere degrees
            cut boundary ten i).val.property⟩ :
        RetainedDart RS (S).inner') = ((S).outEquiv i).val := by
    apply Subtype.ext
    exact (output_dart rotation sphere degrees cut boundary ten large i).symm
  rw [actual]
  exact observed i

end
end FourColor.NativeFivePortColouringStep
