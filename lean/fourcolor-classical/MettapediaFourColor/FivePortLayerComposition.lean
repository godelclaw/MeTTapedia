import MettapediaFourColor.FivePortCycleTangle
import MettapediaFourColor.FivePortLayerTransport

/-!
# A joint ten-cycle layer preserves the five-port support invariant

Glue the actual cycle to an arbitrary five-port tangle. One complete inner
field is relabelled to match all five seam colours simultaneously. One
global palette change on the composite then exposes a canonical outer
word. Thus the operation preserves the joint support invariant without
assuming that every inner colouring extends unchanged.
-/
namespace FourColor.FivePortLayerComposition

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePhysicalKempeClosure
open Compositional.BoundaryKempeSwitch
open FivePortJointSupport (Kind rawWord canonical types)
open FivePortLayerReflection (Good)
open FivePortCycleTangle (layer layerColouring layer_proper)

noncomputable section

variable {V I P Q : Type}

def rename (T : PortTangle V I P) (ports : Q ≃ P) (field : Coloring T) :
    Coloring (PortTangleKempeRestriction.reindexed T ports) where
  color := field.color ∘ Sum.map id ports
  invariant := field.invariant

theorem rename_proper (T : PortTangle V I P) (ports : Q ≃ P) (field : Coloring T)
    (proper : IsProper field) : IsProper (rename T ports field) := by
  refine ⟨fun d => proper.1 _,?_⟩
  intro d e same different
  apply proper.2 _ _ same
  intro equality
  exact different ((Equiv.sumCongr (Equiv.refl I) ports).injective equality)

def inner (T : PortTangle V I (Fin 5)) : PortTangle V I (Fin 5 ⊕ Empty) :=
  PortTangleKempeRestriction.reindexed T (Equiv.sumEmpty (Fin 5) Empty)

def joined (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (T : PortTangle V I (Fin 5)) := series (layer mask five) (inner T)

def extension (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (T : PortTangle V I (Fin 5)) :=
  PortTangleKempeRestriction.reindexed (joined mask five T) (Equiv.sumEmpty (Fin 5) Empty).symm

theorem extend_entry (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (T : PortTangle V I (Fin 5)) (a b : Kind)
    (joint : FivePortLayerTransport.Joint mask.val a b)
    (supported : canonical b ∈ supportInCoordinates (Equiv.refl _) T) :
    canonical a ∈ supportInCoordinates (Equiv.refl _) (extension mask five T) := by
  obtain ⟨cycle,cycleProper,outside,inside,outZero,inZero,outWord,inWord⟩ := joint
  obtain ⟨core,coreProper,coreWord⟩ := supported
  let changed := relabelColoring T inside core
  have changedProper : IsProper changed :=
    relabelColoring_isProper T inside inZero core coreProper
  let coreField : Coloring (inner T) := rename T (Equiv.sumEmpty (Fin 5) Empty) changed
  have coreFieldProper : IsProper coreField :=
    rename_proper T (Equiv.sumEmpty (Fin 5) Empty) changed changedProper
  let cycleField : Coloring (layer mask five) := layerColouring mask five cycle
  have cycleFieldProper : IsProper cycleField := layer_proper mask five cycle cycleProper
  have middle : ∀ i, cycleField.color (.inr (.inr i)) = coreField.color (.inr (.inl i)) := by
    intro i
    change FivePortLayerWitness.port cycle (FivePortLayerWitness.position mask.val false i) =
      inside (word core i)
    have observed : word core i = rawWord b i := congrFun coreWord i
    rw [observed]
    exact inWord i
  let whole := glueColoring (layer mask five) (inner T) cycleField coreField
  have wholeProper : IsProper whole := by
    change IsProper (glueColoring (layer mask five) (inner T) cycleField coreField)
    apply isProper_of_restricts (layer mask five) (inner T)
    · rw [restrict₁_glueColoring]
      exact cycleFieldProper
    · rw [restrict₂_glueColoring _ _ _ _ middle]
      exact coreFieldProper
  let ordered := rename (joined mask five T) (Equiv.sumEmpty (Fin 5) Empty).symm whole
  have orderedProper : IsProper ordered := rename_proper _ _ whole wholeProper
  have inverseZero : outside.symm 0 = 0 := by
    calc
      _ = outside.symm (outside 0) := congrArg outside.symm outZero.symm
      _ = 0 := outside.symm_apply_apply 0
  refine ⟨relabelColoring _ outside.symm ordered,
    relabelColoring_isProper _ outside.symm inverseZero ordered orderedProper,?_⟩
  funext i
  change outside.symm (FivePortLayerWitness.port cycle
    (FivePortLayerWitness.position mask.val true i)) = rawWord a i
  rw [outWord,Equiv.symm_apply_apply]

theorem good_extension (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (T : PortTangle V I (Fin 5))
    (good : Good (types (supportInCoordinates (Equiv.refl _) T))) :
    Good (types (supportInCoordinates (Equiv.refl _) (extension mask five T))) := by
  obtain ⟨output,outputGood,entries⟩ := FivePortLayerTransport.uniform mask five _ good
  apply FivePortLayerReflection.good_mono _ outputGood
  intro a member
  obtain ⟨b,onCore,joint⟩ := entries a member
  apply (FivePortJointSupport.mem_types _ _).mpr
  exact extend_entry mask five T a b joint ((FivePortJointSupport.mem_types _ _).mp onCore)

end
end FourColor.FivePortLayerComposition
