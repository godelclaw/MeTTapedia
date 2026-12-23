import MettapediaFourColor.LocalPortCrownExclusion
import MettapediaFourColor.LocalPortCrownCount
import MettapediaFourColor.ReferenceCurvatureLocalization

/-!
# Consequences of the pentagon and hexagon reductions

Count dual vertices, equivalently faces of the native cubic map.
High vertices may have arbitrary degree. The only invocation of
minimality in the new overlap argument is through the two smaller
planar quotients for a five or six with all neighbours of degree six.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

open ReferenceCurvatureLocalization

theorem residual :
    Fintype.card (Face (original A small pt)) ≤
      24 + 3 * negativeCurvature A small pt + 7 * highCount A small pt +
        4 * ((12 + negativeCurvature A small pt - (attached (dualGraph A small pt)).card) / 2) := by
  let D := original A small pt
  let sm := native A small pt
  have min := minimum_degree A small pt
  have wing := FaceSaturation.wings (MinimalExceptionalEmbedding.rotation D sm)
    (MinimalExceptionalEmbedding.cyclic D sm) (MinimalExceptionalEmbedding.triangular D sm)
    (fun v => le_trans (by decide : 3 ≤ 5) (min v))
  exact components (dualGraph A small pt) wing min (ReferenceSixStarSupply.curvature A small pt)
    (contact A small pt) (ReferenceSixStarSupply.no_all_six_star A small pt)

theorem overlap :
    Fintype.card (Face (original A small pt)) + 2 * (attached (dualGraph A small pt)).card ≤
      48 + 5 * negativeCurvature A small pt + 7 * highCount A small pt := by
  have budget := residual A small pt
  have sub : attached (dualGraph A small pt) ⊆
      CurvatureSixStarSupply.fives (dualGraph A small pt) := by
    intro x h
    exact (Finset.mem_filter.mp h).1
  have bound := Finset.card_le_card sub
  rw [fives_eq A small pt] at bound
  omega

theorem coarse :
    Fintype.card (Face (original A small pt)) ≤ 48 + 12 * negativeCurvature A small pt := by
  have a : highCount A small pt ≤ negativeCurvature A small pt :=
    CurvatureSixStarSupply.highCount_le_negativeCurvature _
  have b := overlap A small pt
  omega

theorem five_six (degrees : ∀ v, (dualGraph A small pt).degree v = 5 ∨
    (dualGraph A small pt).degree v = 6) :
    (∀ v, (dualGraph A small pt).degree v = 5 →
      ∃ w, (dualGraph A small pt).Adj v w ∧ (dualGraph A small pt).degree w = 5) ∧
    Fintype.card (Face (original A small pt)) ≤ 48 := by
  constructor
  · intro v h
    obtain ⟨w,e,b⟩ := contact A small pt v h
    exact ⟨w,e,(degrees w).resolve_right b⟩
  have pos := fives_eq A small pt
  have only : CurvatureSixStarSupply.fives (dualGraph A small pt) =
      SixStarCounting.defects (dualGraph A small pt) := by
    ext v
    simp only [CurvatureSixStarSupply.fives,SixStarCounting.defects,
      Finset.mem_filter,Finset.mem_univ,true_and]
    rcases degrees v with h|h <;> omega
  rw [only,ReferenceSixStarSupply.defects_twelve A small pt degrees] at pos
  have cap := coarse A small pt
  omega

theorem one_seven (v : Face (original A small pt)) (seven : (dualGraph A small pt).degree v = 7)
    (others : ∀ w, w ≠ v → (dualGraph A small pt).degree w = 5 ∨
      (dualGraph A small pt).degree w = 6) :
    Fintype.card (Face (original A small pt)) ≤ 58 := by
  obtain ⟨n,h⟩ := curvature_of_one_seven A small pt v seven others
  have b := residual A small pt
  rw [n,h] at b
  omega

end
end FourColor.Augment.Local.Port.Dual.Crown
