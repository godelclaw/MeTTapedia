import MettapediaFourColor.LocalPortCrossJoint
import MettapediaFourColor.LocalPortCrossSupply

/-!
# Five high vertices with degree plus high contacts at most eleven

At a receiving six, look back along the same edge. An unpaid five
at this end cannot have a five beside it on the rim. Otherwise
the tail repair requires a six at the opposite end where the
source already supplies a five. Both counts therefore use the
same two places without overlap.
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
local instance sideRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance sideRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance sideRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance sideRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)


open CurvatureSixStarSupply FourColor.Augment.Local.Port.Dual

theorem single_side : Budget.SingleSide G := by
  rintro z x u ⟨y,hi,c,a⟩ xu zu five free ⟨t,ut,zt,pair⟩
  have geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨v,xv,yv,uv⟩ := (a.reverse hi).mate geo c.six xu zu
  have low := (c.sides v xv yv).1
  have six := tail_six A small pt a.high five free zu.symm xu.symm a.second.symm c.six
    ut zt pair uv xv (fun eq => a.far (eq ▸ yv))
  omega

theorem degree_net (z : Face (original A small pt)) (hi : 7 ≤ (G).degree z) :
    2 * ((G).degree z + Budget.contacts G z) ≤ Budget.net G 2 z := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨u,_,adj,_⟩ := separated_neighbours A small pt z
  let d : (G).Dart := ⟨(z,u),adj⟩
  have size : (G).degree d.fst = ((G).degree z - 5) + 5 :=
    (Nat.sub_add_cancel (show 5 ≤ (G).degree z by omega)).symm
  have need : Tile.Middle G z := fun _ f e => second_high A small pt f e
  have cap : 2 * ((G).degree z + Budget.contacts G z) + Budget.allowance G z ≤
      2 * Budget.score G z + Budget.claim G z :=
    Budget.shared_capacity geo d size hi need (single_side A small pt)
  have pay : Budget.paid G z ≤ Budget.allowance G z :=
    Budget.paid_bound geo (paired_tail A small pt) z
  unfold Budget.net
  omega

theorem degree_total :
    (∑ z ∈ high G, ((G).degree z + Budget.contacts G z)) + 24 ≤ 12 * highCount G := by
  have total := crossing_total A small pt 2 (by decide)
  have price := Finset.sum_le_sum (s := high G) fun z hz =>
    degree_net A small pt z (Finset.mem_filter.mp hz).2
  rw [← Finset.mul_sum] at price
  omega

theorem eleven_supply :
    5 ≤ (Budget.below G).card ∧
    ∀ z ∈ Budget.below G, 7 ≤ (G).degree z ∧ (G).degree z + Budget.contacts G z ≤ 11 ∧
      Budget.score G z ≤ 15 ∧ (12 ≤ Budget.score G z →
        ∃ x v, Budget.Arrival G z x ∧ (G).Adj x v ∧ (G).Adj z v ∧ (G).degree v = 6) := by
  obtain ⟨count,all⟩ := crossing_supply A small pt
  refine ⟨count,?_⟩
  intro z hz
  obtain ⟨hi,_,limit,_,pay⟩ := all _ hz
  have low := (Finset.mem_filter.mp hz).2
  have := degree_net A small pt z hi
  exact ⟨hi,by omega,limit,fun h => pay (.inr h)⟩

end
end FourColor.Augment.Local.Port.Wheel
