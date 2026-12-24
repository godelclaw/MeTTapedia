import MettapediaFourColor.LocalPortCrossNative

/-!
# Five high vertices of degree at most twelve after transfers

Work in doubled units. The Euler deficit is at least 48. A high
vertex loses at most ten relative to 24. A vertex of degree at
least thirteen loses nothing. At degree twelve the loss requires
an actual arrival next to a second six, even when the initial
score is below twelve.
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
local instance crossingRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance crossingRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance crossingRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance crossingRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)


open CurvatureSixStarSupply FourColor.Augment.Local.Port.Dual

namespace Budget

variable {V : Type} [Fintype V] (H : SimpleGraph V) [H.LocallyFinite]

def below := (high H).filter fun z => net H 2 z < 24

theorem five_below (total : (∑ z ∈ high H, net H 2 z) + 24 * 2 ≤ 12 * 2 * highCount H)
    (floor : ∀ z ∈ high H, 14 ≤ net H 2 z) : 5 ≤ (below H).card := by
  have cap : (∑ _z ∈ high H, 24) ≤
      ∑ z ∈ high H, (net H 2 z + 10 * (if net H 2 z < 24 then 1 else 0)) := by
    refine Finset.sum_le_sum fun z hz => ?_
    have := floor z hz
    split <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.card_filter] at cap
  unfold highCount at total
  unfold below
  omega

end Budget

theorem crossing_supply :
    5 ≤ (Budget.below G).card ∧
    ∀ z ∈ Budget.below G, 7 ≤ (G).degree z ∧ (G).degree z ≤ 12 ∧
      Budget.score G z ≤ 15 ∧ ((G).degree z = 12 → Budget.score G z ≤ 13) ∧
      (12 ≤ (G).degree z + Budget.contacts G z ∨ 12 ≤ Budget.score G z →
        ∃ x v, Budget.Arrival G z x ∧ (G).Adj x v ∧ (G).Adj z v ∧ (G).degree v = 6) := by
  refine ⟨Budget.five_below G (crossing_total A small pt 2 (by decide)) ?_,?_⟩
  · intro z hz
    have hi : 7 ≤ (G).degree z := (Finset.mem_filter.mp hz).2
    have low := floor_eight A small pt z hi
    have lim := (crossing_bounds A small pt z hi).2.2.1
    unfold Budget.net
    omega
  intro z hz
  obtain ⟨mem,low⟩ := Finset.mem_filter.mp hz
  have hi : 7 ≤ (G).degree z := (Finset.mem_filter.mp mem).2
  obtain ⟨_,claim,lim,_⟩ := crossing_bounds A small pt z hi
  unfold Budget.net at low
  have short : (G).degree z ≤ 12 := by
    by_contra! h
    have := Budget.floor_twelve claim lim h
    omega
  refine ⟨hi,short,by omega,fun _ => by omega,?_⟩
  intro large
  have geo := Native.geometry (original A small pt) (native A small pt)
  exact Budget.shared_edge geo (paired_tail A small pt)
    (show 0 < Budget.paid G z by omega)

end
end FourColor.Augment.Local.Port.Wheel
