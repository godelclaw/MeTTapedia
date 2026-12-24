import MettapediaFourColor.LocalPortCrossFloor
import MettapediaFourColor.LocalPortTailRule
import MettapediaFourColor.LocalPortTenDestinations
import MettapediaFourColor.LocalPortShortSupply

/-!
# Transferring charge across a six on the sphere

The paired pentagon forces the other end of its triangle to be a six.
At the receiving hub each transfer therefore needs a pair of consecutive
sixes. Count only the transfers made, with the same unit on both sides.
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
local instance invoiceRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance invoiceRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance invoiceRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance invoiceRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)


open CurvatureSixStarSupply FourColor.Augment.Local.Port.Dual

theorem paired_tail : Budget.TailLaw G := by
  intro y x z u v hi c a mem uv xv zv
  obtain ⟨xu,yu,t,ut,yt,pair⟩ := (Finset.mem_filter.mp mem).2
  obtain ⟨five,free⟩ := c.sides _ xu yu
  exact tail_six A small pt hi five free yu.symm xu.symm c.edge c.six ut yt pair uv xv
    (fun eq => a.far (eq ▸ zv.symm))

theorem routes_for_claims : Budget.Delivery G := by
  intro y x hi c
  obtain ⟨z,xz,ne,h⟩ := second_high_six A small pt c.six c.edge.symm
    fun _ f l => (c.sides _ f l).1
  exact ⟨z,Budget.cross_of_clear (Native.geometry (original A small pt) (native A small pt))
    hi c xz ne h⟩

theorem crossing_bounds (y : Face (original A small pt)) (hi : 7 ≤ (G).degree y) :
    Budget.paid G y ≤ Budget.score G y ∧
    2 * ((G).degree y + Budget.contacts G y) ≤ 2 * Budget.score G y + Budget.claim G y ∧
    (G).degree y + 2 * Budget.paid G y ≤ 3 * (Budget.score G y / 2) ∧
    (G).degree y + 2 * Budget.contacts G y + 2 * Budget.paid G y ≤
       Budget.score G y + Budget.other G y := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨u,_,adj,_⟩ := separated_neighbours A small pt y
  let d : (G).Dart := ⟨(y,u),adj⟩
  have size : (G).degree d.fst = ((G).degree y - 5) + 5 :=
    (Nat.sub_add_cancel (show 5 ≤ (G).degree y by omega)).symm
  have need : Tile.Middle G y := fun _ f e => second_high A small pt f e
  have allowed : Budget.paid G y ≤ Budget.allowance G y :=
    Budget.paid_bound geo (paired_tail A small pt) y
  have ordinary := Budget.allowance_bound geo d size
  obtain ⟨left,right⟩ := Budget.two_bounds geo d size hi need
  have bound := Budget.rounded geo d size hi need
  change Budget.allowance G y + Budget.contacts G y ≤ Budget.other G y at ordinary
  refine ⟨?_,left,?_,?_⟩
  · unfold Budget.score
    omega
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 allowed) _).trans bound
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 allowed) _).trans right

theorem crossing_total (price : ℕ) (pos : 1 ≤ price) :
    (∑ y ∈ high G, Budget.net G price y) + 24 * price ≤ 12 * price * highCount G := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have total := Budget.total_score geo (ReferenceCurvatureLocalization.fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  exact Budget.net_total price pos total
    (fun y hy => (crossing_bounds A small pt y (Finset.mem_filter.mp hy).2).1)
    (Budget.total_claim geo (routes_for_claims A small pt)).le

/-- At one point per paired flank, the ten of score eight can meet twelve. -/
theorem ten_paid (y : Face (original A small pt)) (deg : (G).degree y = 10)
    (cost : Budget.score G y = 8) :
    4 ≤ Budget.claim G y ∧ Budget.paid G y = 0 ∧ 12 ≤ Budget.net G 1 y := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have hi : 7 ≤ (G).degree y := by omega
  have count := ten_other A small pt y deg cost
  obtain ⟨u,_,adj,_⟩ := separated_neighbours A small pt y
  let d : (G).Dart := ⟨(y,u),adj⟩
  obtain ⟨_,all⟩ := no_fee_destinations A small pt d (n := 5) deg hi
    (show Budget.score G y = 2 * Budget.other G y by omega)
    (show 3 * Budget.other G y ≤ (G).degree y + 2 by omega)
  have pay : Budget.paid G y ≤ Budget.allowance G y :=
    Budget.paid_bound geo (paired_tail A small pt) y
  have zero : Budget.allowance G y = 0 := Budget.clear_allowance all
  have := (crossing_bounds A small pt y hi).2.1
  unfold Budget.net
  omega

end
end FourColor.Augment.Local.Port.Wheel
