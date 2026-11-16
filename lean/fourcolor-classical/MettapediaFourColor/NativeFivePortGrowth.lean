import MettapediaFourColor.NativeAlternatingPorts
import MettapediaFourColor.NativeFivePortColouringStep
import MettapediaFourColor.FivePortGrowthConsumer
import MettapediaFourColor.FivePortArbitraryOrder

/-!
# Order-independent growth on an actual original shore

Native geometry supplies alternating ports and the physical layer.
Any five actual supported input types yield eight output types.
Complete source fields retain every original edge and seam colour.
-/
namespace FourColor.NativeFivePortGrowth

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open TubeSlab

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
  (opposite : 6 ≤ Nat.card {f // ¬ cut.side f})

local notation "RS" => Data.toRotationSystem H D
local notation "inside" => NativeFivePortSlab.innerSide rotation sphere degrees cut boundary
local notation "S" => NativeFivePortSlab.slab rotation sphere degrees cut boundary ten large
local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten
local notation "five" => NativeFivePortRoles.five rotation sphere degrees cut boundary ten

include opposite in
theorem step
    (many : 5 ≤ (FivePortSideSupport.kinds RS inside
      (NativeFivePortInterfaces.innerOrder rotation sphere degrees cut boundary ten large)).card) :
    8 ≤ (FivePortSideSupport.kinds RS cut.side
      (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten)).card := by
  have input : 5 ≤ (FivePortSideSupport.kinds RS inside (S).inEquiv).card := by
    rwa [NativeFivePortColouringStep.input_order rotation sphere degrees cut boundary ten large]
  have grown := FivePortGrowthConsumer.growth RS inside mask five S
    (NativeAlternatingPorts.alternating rotation sphere degrees cut boundary ten large opposite)
    input
  have subset : FivePortSideSupport.kinds RS (S).inner' (S).outEquiv ⊆
      FivePortSideSupport.kinds RS cut.side
        (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten) := by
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
              cut boundary ten i).val.property⟩ : RetainedDart RS (S).inner') =
          ((S).outEquiv i).val := by
      apply Subtype.ext
      exact (NativeFivePortColouringStep.output_dart
        rotation sphere degrees cut boundary ten large i).symm
    rw [actual]
    exact observed i
  exact grown.trans (Finset.card_le_card subset)

end
end FourColor.NativeFivePortGrowth
