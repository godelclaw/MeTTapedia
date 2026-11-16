import MettapediaFourColor.OriginalWheelLowEntry
import MettapediaFourColor.NativeWheelCurvature

/-!
# Source geometry supplies the full native core entry

The strict spherical wheel output has an actual low vertex next to the
core, all other native degrees at most six, remote native degrees at least
five, and at most twelve remote fives. All these properties are derived
from original five/six geometry. The successor moves and their terminal
or separator cases remain the continuation problem.
-/
namespace FourColor.OriginalWheelNativeCoreEntry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)

local instance (entry : OriginalWheelNormalization.Entry rotation) :
    Finite entry.normal.Dart := entry.normal.finite
local instance (entry : OriginalWheelNormalization.Entry rotation) :
    Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : OriginalWheelNormalization.Entry rotation) :
    DecidableEq entry.normal.Dart := entry.normal.decEq

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (large : 72 < Fintype.card V) : G.Colorable 4 ∨
      ∃ entry : OriginalWheelNormalization.Entry rotation, ∃ point : entry.normal.Dart,
        let R := OriginalWheelNativeSphere.rotation rotation entry
        let core := R.vertOf (R.alpha point)
        EulerianSphere.Geometry R ∧ Nat.card R.D < Nat.card G.Dart ∧
          EulerianSphere.degree R (R.vertOf point) ≤ 4 ∧
          (∀ v, v ≠ core → EulerianSphere.degree R v ≤ 6) ∧
          (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
            5 ≤ EulerianSphere.degree R v) ∧
          (NativeCoreCurvature.remoteFive R core).card ≤ 12 := by
  rcases OriginalWheelLowEntry.supplied rotation sphere degrees large with solved | normalized
  · exact Or.inl solved
  · obtain ⟨entry,point,data⟩ := normalized
    dsimp only at data
    obtain ⟨native,strict,low,core_label⟩ := data
    let outer := OriginalWheelNativeSphere.point rotation entry
    let R := OriginalWheelNativeSphere.rotation rotation entry
    let core := R.vertOf (R.alpha point)
    have at_core := (NativeWheelCurvature.label_value rotation entry.geometry entry.point
      entry.six entry.profile (by decide) entry.normal outer sphere (R.alpha point)).trans
      core_label
    have frame := NativeWheelCurvature.frame rotation entry.geometry entry.point entry.six
      entry.profile (by decide) entry.normal outer sphere degrees core at_core
    exact Or.inr ⟨entry,point,native,strict,low,frame⟩

end
end FourColor.OriginalWheelNativeCoreEntry
