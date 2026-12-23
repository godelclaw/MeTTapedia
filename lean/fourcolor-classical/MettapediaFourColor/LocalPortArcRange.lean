import MettapediaFourColor.LocalPortArcBound
import MettapediaFourColor.LocalPortArcRun

/-!
# The cost of reaching a high vertex

The open wheel repair applies at any five with two flanking fives
and no other high contact. This turns the incidence estimate into
a bound on the degree of the selected high vertex. Summed over the
sphere it also bounds the total negative curvature.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance arcRangeEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance arcRangeAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance arcRangeN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance arcRangeF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization

theorem range_high {y} (h : y ∈ high A small pt) :
    (dualGraph A small pt).degree y ≤
      Budget.other (dualGraph A small pt) y + Budget.load (dualGraph A small pt) y :=
  Budget.limit (Native.geometry (original A small pt) (native A small pt))
    (Finset.mem_filter.mp h).2 (fun _ five link => second_high A small pt five link)

theorem short_high :
    ∃ y ∈ high A small pt, (dualGraph A small pt).degree y ≤ 16 ∧
      Budget.load (dualGraph A small pt) y ≤ 11 := by
  obtain ⟨y,h,l⟩ := concentrate A small pt
  have b := range_high A small pt h
  refine ⟨y,h,?_,l⟩
  unfold Budget.load at b l
  omega

theorem curvature_limit :
    negativeCurvature A small pt + 36 ≤ 12 * highCount A small pt := by
  let G := dualGraph A small pt
  have bound : (∑ y ∈ high A small pt, 2 * (G.degree y - 6)) ≤
      ∑ y ∈ high A small pt,
        3 * ((Budget.load G y - 2 * Budget.other G y) + 2 * (Budget.other G y - 2)) := by
    refine Finset.sum_le_sum ?_
    intro y hy
    have d : 7 ≤ G.degree y := (Finset.mem_filter.mp hy).2
    have r : 2 ≤ Budget.other G y := reserve A small pt y
    have b : G.degree y ≤ Budget.other G y + Budget.load G y := range_high A small pt hy
    unfold Budget.load at b ⊢
    omega
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at bound
  have book := incidence A small pt
  have enough := Budget.charges G
  change 2 * negativeCurvature A small pt ≤ 3 * ((∑ y ∈ high A small pt,
    (Budget.load (dualGraph A small pt) y - 2 * Budget.other (dualGraph A small pt) y)) +
    2 * ∑ y ∈ high A small pt, (Budget.other (dualGraph A small pt) y - 2)) at bound
  change (∑ y ∈ high A small pt,
    (Budget.load (dualGraph A small pt) y - 2 * Budget.other (dualGraph A small pt) y))
    ≤ 2 * ∑ x ∈ CurvatureSixStarSupply.fives (dualGraph A small pt),
      (Budget.contacts (dualGraph A small pt) x - 1) at enough
  omega

theorem four_high : 4 ≤ highCount A small pt := by
  have up := curvature_limit A small pt
  have down : highCount A small pt ≤ negativeCurvature A small pt :=
    CurvatureSixStarSupply.highCount_le_negativeCurvature _
  omega

end
end FourColor.Augment.Local.Port.Wheel
