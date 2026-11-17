import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.NativeCoreFourUpper
import MettapediaFourColor.NativeTwoCoreRebase
import MettapediaFourColor.NativeCoreThreeStar
import MettapediaFourColor.NativeFaceSideRotation

/-!
# Off-core simplicity through actual native reductions

Three- and two-star deletions retain original endpoint labels. Deleting
the marker removes all possible nonsimple fibres. A legal core fold only
identifies vertices inside the new core, so its other fibres remain simple.
Face-side restrictions also inherit actual edge uniqueness.
-/
namespace FourColor.NativeSimpleMoves

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)

theorem three (d : R.D) (three : degree R (R.vertOf d) = 3)
    (away : core ≠ R.vertOf d) (simple : Away R core) :
    Away (NativeThreeStar.reduced R d geometry three)
      (NativeThreeStar.project R d geometry three core) :=
  NativeSimpleRestriction.away R (NativeThreeStar.keep R d)
    (NativeThreeStar.keep_closed R d) (NativeThreeStar.outer R d geometry three) core
    (NativeThreeStar.project R d geometry three core)
    (NativeThreeStar.project_value R d geometry three core away) simple

theorem three_core (d : R.D) (three : degree R (R.vertOf d) = 3)
    (simple : Away R (R.vertOf d)) : Simple (NativeThreeStar.reduced R d geometry three) := by
  apply NativeSimpleRestriction.deleted R (NativeThreeStar.keep R d)
    (NativeThreeStar.keep_closed R d) (NativeThreeStar.outer R d geometry three) (R.vertOf d)
  · intro x kept
    exact kept.1
  · exact simple

theorem two (d : R.D) (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)
    (away : core ≠ R.vertOf d) (simple : Away R core) :
    Away (EulerianTwoStar.reduced R d geometry two nonbase)
      (EulerianTwoStar.projectVertex R d geometry two nonbase core) :=
  NativeSimpleRestriction.away R (EulerianTwoStar.keep R d)
    (EulerianTwoStar.keep_closed R d) (EulerianTwoStar.outer R d geometry two nonbase) core
    (EulerianTwoStar.projectVertex R d geometry two nonbase core)
    (EulerianTwoStar.project_value R d geometry two nonbase core away) simple

theorem two_core (d : R.D) (two : degree R (R.vertOf d) = 2)
    (nonbase : 3 < Fintype.card V) (simple : Away R (R.vertOf d)) :
    Simple (EulerianTwoStar.reduced R d geometry two nonbase) := by
  apply NativeSimpleRestriction.deleted R (EulerianTwoStar.keep R d)
    (EulerianTwoStar.keep_closed R d) (EulerianTwoStar.outer R d geometry two nonbase)
    (R.vertOf d)
  · exact EulerianTwoStar.keep_not_hub R d geometry two
  · exact simple

theorem four (d : R.D) (four : degree R (R.vertOf d) = 4)
    (minimum : ∀ v, 3 ≤ degree R v) (legal : EulerianFourStar.LegalPair R d)
    (simple : Away R (EulerianFourStar.neighbour R d 0)) :
    Away (EulerianFourStar.reduced R d geometry four minimum legal)
      (EulerianFourStar.vertexLabel R d legal (EulerianFourStar.neighbour R d 0)) := by
  let S := EulerianFourStar.reduced R d geometry four minimum legal
  let c := EulerianFourStar.neighbour R d 0
  let C := EulerianFourStar.vertexLabel R d legal c
  apply NativeSimpleCore.transport R S c C Subtype.val Subtype.val Subtype.val_injective
    (fun _ => rfl)
  · intro x away
    have different := NativeCoreFourUpper.original_away R d legal ((S).vertOf x) away
    have labels : EulerianFourStar.label R d (R.vertOf x.val) = ((S).vertOf x).val := rfl
    have fixed := EulerianFourStar.label_retained R d ((S).vertOf x)
    rcases EulerianFourStar.equal_labels R d (labels.trans fixed.symm) with equal | both
    · exact equal.symm
    · have atCore := (EulerianFourStar.label_eq_first_iff R d ((S).vertOf x).val).mpr both.2
      rw [fixed] at atCore
      exact (different atCore).elim
  · exact NativeCoreFourUpper.original_away R d legal
  · exact simple

omit geometry in
theorem face_side (side : GoertzelV24FaceOrbitIncidence.OrbitFace R → Prop)
    (outer : NativeFaceSideRotation.Dart R side) (next : NativeFaceSideRotation.Vertex R side)
    (value : next.val = core) (simple : Away R core) :
    Away (NativeFaceSideRotation.rotation R side outer) next :=
  NativeSimpleRestriction.away R (NativeFaceSideRotation.keep R side)
    (NativeFaceSideRotation.closed R side) outer core next value simple

end
end FourColor.NativeSimpleMoves
