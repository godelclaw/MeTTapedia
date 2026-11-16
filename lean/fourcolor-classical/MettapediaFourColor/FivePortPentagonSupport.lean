import MettapediaFourColor.FivePortLayerComposition
import Mettapedia.GraphTheory.FourColor.CycleCapTangle
import Mettapedia.GraphTheory.FourColor.SerialTangleSmallCutTransfer

/-!
# The actual pentagonal terminal starts the joint layer invariant

The existing cycle-cap construction supplies the five adjacent-singleton
types with complete proper fields. The layer theorem then applies without
an assumed starting colouring. These are literal constructor consumers;
identifying a native shore with them is a separate geometric obligation.
-/
namespace FourColor.FivePortPentagonSupport

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open SerialTangleSmallCutTransfer
open Compositional.BoundaryKempeSwitch
open FivePortJointSupport (Kind rawWord canonical types primaryKinds)
open FivePortLayerReflection (Good)
open FivePortLayerComposition (rename rename_proper extension good_extension)

noncomputable section

def openPentagon := ofOpenTangleData (asOpen (CycleCap.cap 5 (by decide)))

def pentagon := PortTangleKempeRestriction.reindexed openPentagon
  (Equiv.emptySum Empty (Fin 5)).symm

def cycleField (a : Fin 5 → FivePortLayerWitness.NativeColour) : Coloring openPentagon where
  color := CycleCap.coloringOf 5 a
  invariant := by rintro ⟨i,b⟩; cases b <;> rfl

theorem cycle_proper (a : Fin 5 → FivePortLayerWitness.NativeColour)
    (valid : CycleCap.Valid 5 a) : IsProper (cycleField a) := by
  have actual := CycleCap.coloringOf_isTait 5 (by decide) valid
  have sameVertex : ∀ d,
      openPentagon.vert d = (CycleCap.cap 5 (by decide)).vertOf d := by
    rintro (d | (e | i))
    · rfl
    · exact nomatch e
    · rfl
  refine ⟨actual.2.2,?_⟩
  intro d e same different
  exact actual.2.1 (by simpa only [sameVertex] using same) different

theorem primary_exists : ∀ kind : Kind, kind ∈ primaryKinds →
    ∃ a : Fin 5 → FivePortLayerWitness.NativeColour,
      ((∀ i, a i ≠ 0) ∧ ∀ i, a i ≠ a (i+1)) ∧
        ∀ i, CycleCap.spokes 5 a i = rawWord kind i := by decide +kernel

theorem good : Good (types (supportInCoordinates (Equiv.refl _) pentagon)) := by
  left
  intro kind member
  obtain ⟨a,valid,observed⟩ := primary_exists kind member
  apply (FivePortJointSupport.mem_types _ _).mpr
  refine ⟨rename openPentagon (Equiv.emptySum Empty (Fin 5)).symm (cycleField a),
    rename_proper _ _ _ (cycle_proper a valid),?_⟩
  funext i
  exact observed i

theorem one_layer (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5) :
    Good (types (supportInCoordinates (Equiv.refl _) (extension mask five pentagon))) :=
  good_extension mask five pentagon good

theorem two_layers (first second : Fin 1024)
    (firstFive : FivePortLayerCode.count first.val = 5)
    (secondFive : FivePortLayerCode.count second.val = 5) :
    Good (types (supportInCoordinates (Equiv.refl _)
      (extension second secondFive (extension first firstFive pentagon)))) :=
  good_extension second secondFive _ (one_layer first firstFive)

/-- Two independently chosen layers supply complete fields agreeing on the
five original seam coordinates. No boundary word is supplied as input. -/
theorem compatible_layered_caps (left right : Fin 1024)
    (leftFive : FivePortLayerCode.count left.val = 5)
    (rightFive : FivePortLayerCode.count right.val = 5) :
    ∃ first : Coloring (extension left leftFive pentagon),
      ∃ second : Coloring (extension right rightFive pentagon),
        IsProper first ∧ IsProper second ∧ ∀ i, word first i = word second i :=
  FivePortJointSupport.compatible_fields (Equiv.refl _) _ (Equiv.refl _) _
    (one_layer left leftFive) (one_layer right rightFive)

end
end FourColor.FivePortPentagonSupport
