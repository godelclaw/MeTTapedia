import MettapediaFourColor.FivePortOpenLayer
import MettapediaFourColor.FivePortLayerTransport

/-!
# Joint support propagation on literal ambient vertex sides

Every supported type retains one complete proper field on the original
retained darts. A recognized cycle layer grows that actual vertex side.
The input field is relabelled once to agree along the whole seam, and a
global palette change exposes the canonical output word.
-/
namespace FourColor.FivePortSideSupport

open Mettapedia.GraphTheory.FourColor
open GoertzelV24RotationCutDartDecomposition TubeSlab
open FivePortJointSupport (Kind rawWord)
open FivePortLayerReflection (Good)
open FivePortLayerWitness (NativeColour)

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop)

def kinds (order : Fin 5 ≃ BoundaryDart RS keep) : Finset Kind :=
  Finset.univ.filter fun kind => ∃ field : SideColoring RS keep,
    ∀ i, field.color (order i).val = rawWord kind i

theorem mem_kinds (order : Fin 5 ≃ BoundaryDart RS keep) (kind : Kind) :
    kind ∈ kinds RS keep order ↔ ∃ field : SideColoring RS keep,
      ∀ i, field.color (order i).val = rawWord kind i := by simp [kinds]

def mapField (permutation : NativeColour ≃ NativeColour) (zero : permutation 0 = 0)
    (field : SideColoring RS keep) : SideColoring RS keep where
  color d := permutation (field.color d)
  alpha_internal d inside := congrArg permutation (field.alpha_internal d inside)
  ne_zero d equality := field.ne_zero d (permutation.injective (equality.trans zero.symm))
  proper d e same different equality := field.proper d e same different
    (permutation.injective equality)

/-- Change only the membership proof of a retained original dart. -/
def moveSide {other : V → Prop} (same : ∀ v, keep v ↔ other v)
    (field : SideColoring RS keep) : SideColoring RS other where
  color d := field.color ⟨d.val,(same _).mpr d.property⟩
  alpha_internal d inside := field.alpha_internal ⟨d.val,(same _).mpr d.property⟩
    ((same _).mpr inside)
  ne_zero _ := field.ne_zero _
  proper _ _ atVertex different := field.proper _ _ atVertex
    (fun equal => different (Subtype.ext
      (congrArg (fun d : RetainedDart RS keep => d.val) equal)))

theorem preserves (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)
    (S : SlabOf RS (FivePortOpenLayer.tangle mask five) keep)
    (good : Good (kinds RS keep S.inEquiv)) : Good (kinds RS S.inner' S.outEquiv) := by
  obtain ⟨output,outputGood,entries⟩ := FivePortLayerTransport.uniform mask five _ good
  apply FivePortLayerReflection.good_mono _ outputGood
  intro a member
  obtain ⟨b,onInner,joint⟩ := entries a member
  obtain ⟨core,coreWord⟩ := (mem_kinds RS keep S.inEquiv b).mp onInner
  obtain ⟨cycle,cycleProper,outside,inside,outZero,inZero,outWord,inWord⟩ := joint
  let input := mapField RS keep inside inZero core
  let row := FivePortOpenLayer.field mask five cycle
  have seam : ∀ i, input.color (S.inPartner i).val = inside (rawWord b i) := by
    intro i
    exact congrArg inside (coreWord i)
  have grown := S.mem_sideSupport_inner'_of input row
    (fun i => inside (rawWord b i)) (fun i => outside (rawWord a i)) seam
    (FivePortOpenLayer.proper mask five cycle cycleProper) inWord outWord
  obtain ⟨complete,observed⟩ := grown
  have inverseZero : outside.symm 0 = 0 := by
    calc
      _ = outside.symm (outside 0) := congrArg outside.symm outZero.symm
      _ = 0 := outside.symm_apply_apply 0
  apply (mem_kinds RS S.inner' S.outEquiv a).mpr
  refine ⟨mapField RS S.inner' outside.symm inverseZero complete,?_⟩
  intro i
  change outside.symm (complete.color (S.outEquiv i).val) = rawWord a i
  rw [observed]
  simp only [Equiv.symm_apply_apply]

end
end FourColor.FivePortSideSupport
