import MettapediaFourColor.LocalPortNearLimit

/-!
# Where the Euler deficit can remain

Count a hub once if its score is at most eleven and once more
if its score is at most nine. These two sets are confined to
degrees seven through thirteen and seven through ten respectively.
Large degrees increase the required count even when they are far
from the chosen hubs.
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
local instance shortRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance shortRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance shortRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance shortRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open FourColor.Augment.Local.Port.Dual CurvatureSixStarSupply


namespace Budget
variable {V : Type} [Fintype V] (H : SimpleGraph V) [H.LocallyFinite]

def shortList := (high H).filter fun y => score H y ≤ 9

theorem lengths (total : (∑ y ∈ high H, score H y) + 24 ≤ 12 * highCount H)
    (floor : ∀ y ∈ high H, 8 ≤ score H y)
    (bound : ∀ y ∈ high H, H.degree y + 1 ≤ 3 * (score H y / 2)) :
    12 + (∑ y ∈ high H, (H.degree y / 3 - 5)) ≤ (selected H).card + (shortList H).card := by
  have sum : (∑ y ∈ high H, (12 + 2 * (H.degree y / 3 - 5))) ≤
      ∑ y ∈ high H, (score H y + 2 * (if score H y ≤ 11 then 1 else 0) +
        2 * (if score H y ≤ 9 then 1 else 0)) := by
    refine Finset.sum_le_sum fun y hy => ?_
    have := floor y hy
    have := bound y hy
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.card_filter] at sum
  unfold highCount at total
  unfold selected shortList
  omega

end Budget

theorem short_supply :
    12 + (∑ y ∈ high G, ((G).degree y / 3 - 5)) ≤
      (Budget.selected G).card + (Budget.shortList G).card ∧
    (∀ y ∈ Budget.selected G, 7 ≤ (G).degree y ∧ (G).degree y ≤ 13) ∧
    (∀ y ∈ Budget.shortList G, 7 ≤ (G).degree y ∧ (G).degree y ≤ 10) := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have total := Budget.total_score geo (ReferenceCurvatureLocalization.fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  refine ⟨Budget.lengths G total
    (fun y hy => floor_eight A small pt y (Finset.mem_filter.mp hy).2) ?_,?_,?_⟩
  · intro y hy
    have := length_score A small pt y (Finset.mem_filter.mp hy).2
    omega
  · intro y hy
    obtain ⟨h,cost⟩ := Finset.mem_filter.mp hy
    have hi := (Finset.mem_filter.mp h).2
    have := length_score A small pt y hi
    exact ⟨hi,by omega⟩
  intro y hy
  obtain ⟨h,cost⟩ := Finset.mem_filter.mp hy
  have hi := (Finset.mem_filter.mp h).2
  exact ⟨hi,low_score_short A small pt y hi cost⟩

end
end FourColor.Augment.Local.Port.Wheel
