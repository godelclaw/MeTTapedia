import MettapediaFourColor.FivePortLayerGrowth
import MettapediaFourColor.FivePortSideSupport

/-!
# Strong layer growth carries complete fields on actual ambient sides

The input and output supports are witnessed by entire retained-dart
colourings. The shared cycle field and one global palette change glue
every actual seam incidence at once.
-/
namespace FourColor.FivePortGrowthConsumer

open Mettapedia.GraphTheory.FourColor
open GoertzelV24RotationCutDartDecomposition TubeSlab
open FivePortJointSupport (Kind rawWord)
open FivePortLayerWitness (NativeColour)
open FivePortLayerReflection (reach)

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop)
  (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
  (S : SlabOf RS (FivePortOpenLayer.tangle mask five) keep)

theorem supports_reach : reach mask.val (FivePortSideSupport.kinds RS keep S.inEquiv) ⊆
    FivePortSideSupport.kinds RS S.inner' S.outEquiv := by
  intro a member
  obtain ⟨b,onInner,joint⟩ := (FivePortLayerReflection.mem_reach _ _ a).mp member
  obtain ⟨core,coreWord⟩ := (FivePortSideSupport.mem_kinds RS keep S.inEquiv b).mp onInner
  obtain ⟨cycle,valid,outside,inside,outWord,inWord⟩ :=
    FivePortLayerWitness.entry_witness mask five a b joint
  let input := FivePortSideSupport.mapField RS keep (PhysicalKempeBoundary.perm inside)
    (PhysicalKempeBoundary.perm_zero inside) core
  let row := FivePortOpenLayer.field mask five cycle
  have seam : ∀ i, input.color (S.inPartner i).val =
      PhysicalKempeBoundary.perm inside (rawWord b i) := by
    intro i
    exact congrArg (PhysicalKempeBoundary.perm inside) (coreWord i)
  obtain ⟨complete,observed⟩ := S.mem_sideSupport_inner'_of input row
    (fun i => PhysicalKempeBoundary.perm inside (rawWord b i))
    (fun i => PhysicalKempeBoundary.perm outside (rawWord a i)) seam
    (FivePortOpenLayer.proper mask five cycle valid) inWord outWord
  have inverseZero : (PhysicalKempeBoundary.perm outside).symm 0 = 0 := by
    calc
      _ = (PhysicalKempeBoundary.perm outside).symm
          (PhysicalKempeBoundary.perm outside 0) :=
        congrArg (PhysicalKempeBoundary.perm outside).symm
          (PhysicalKempeBoundary.perm_zero outside).symm
      _ = 0 := (PhysicalKempeBoundary.perm outside).symm_apply_apply 0
  apply (FivePortSideSupport.mem_kinds RS S.inner' S.outEquiv a).mpr
  refine ⟨FivePortSideSupport.mapField RS S.inner'
    (PhysicalKempeBoundary.perm outside).symm inverseZero complete,?_⟩
  intro i
  change (PhysicalKempeBoundary.perm outside).symm (complete.color (S.outEquiv i).val) = _
  rw [observed]
  simp only [Equiv.symm_apply_apply]

theorem growth (alternating : mask.val = 341 ∨ mask.val = 682)
    (many : 5 ≤ (FivePortSideSupport.kinds RS keep S.inEquiv).card) :
    8 ≤ (FivePortSideSupport.kinds RS S.inner' S.outEquiv).card :=
  (FivePortLayerGrowth.growth mask alternating _ many).trans
    (Finset.card_le_card (supports_reach RS keep mask five S))

end
end FourColor.FivePortGrowthConsumer
