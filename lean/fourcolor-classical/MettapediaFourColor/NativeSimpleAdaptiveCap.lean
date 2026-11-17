import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTriangleAdaptiveBudget

/-!
# Adaptive cap cleanup preserves actual off-core edge uniqueness

The parity-selected cap operation is unchanged. The retain branch uses
the strengthened two-star normalizer. The delete branch retains the old
core label before that same cleanup. Both return complete native forms
whose off-core simplicity is derived from the actual source cap.
-/
namespace FourColor.NativeSimpleAdaptiveCap

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3) (i : Fin 3) (notZero : i ≠ 0)

local notation "c" => neighbour R d 0
local notation "b" => neighbour R d i
local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "C" => project R d geometry three c

include geometry three notZero in
theorem normalized
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (NativeTriangleAdaptiveBudget.interiorOdd R d i).card + 1 ≤ 12)
    (simple : Away R c) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form R, Away F.map F.core := by
  by_cases odd : Odd (degree R b)
  · have higher := NativeCoreThreeStar.upper R d geometry three upper
    have lower := NativeCoreThreeStar.remote_minimum R d geometry three remote
    have paid := (NativeTriangleAdaptiveBudget.delete_bound R d geometry three i notZero odd).trans
      budget
    have low := NativePaidThreeReduction.supplied_low R d geometry three upper ⟨i,notZero,odd⟩
    have faithful := NativeSimpleMoves.three R c geometry d three (neighbour_away R d 0) simple
    rcases NativeSimpleNormalization.normalize S C (sphere_reduced R d geometry three)
      higher lower paid low faithful with solved | next
    · obtain ⟨full,_⟩ := NativeThreeStar.reconstruct R d geometry three solved.some
      exact Or.inl ⟨full⟩
    · obtain ⟨F,faithful⟩ := next
      exact Or.inr ⟨NativeHighCoreContinuation.prepend_three R d geometry three F,faithful⟩
  · have count : (NativeCoreParity.oddOutside R c).card ≤ 12 := by
      rw [NativeTriangleAdaptiveBudget.retain_bound R d geometry three i notZero odd]
      exact budget
    have low : ∃ v, (rotationPrimalGraph R).Adj c v ∧ degree R v ≤ 4 :=
      ⟨R.vertOf d,⟨R.alpha d,rfl,by rw [R.alpha_involutive]⟩,by rw [three]; decide⟩
    exact NativeSimpleNormalization.normalize R c geometry upper remote count low simple

end
end FourColor.NativeSimpleAdaptiveCap
