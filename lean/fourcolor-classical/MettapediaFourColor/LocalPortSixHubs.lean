import MettapediaFourColor.LocalPortArcTight
import MettapediaFourColor.LocalPortArcInduction
import MettapediaFourColor.LocalPortFiveHubs

/-!
# Six distinct candidates in the reference geometry

Choose a high neighbour as the retained petal. At score seven
the short side must be one of the four readings. Their joint
repairs exclude this score. The total deficit from twelve is
at least twenty-four, with at most four from each selected hub.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

open CurvatureSixStarSupply
variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}

theorem six (total : (∑ y ∈ high G, score G y) + 24 ≤ 12 * highCount G)
    (floor : ∀ y ∈ high G, 8 ≤ score G y) :
    6 ≤ (selected G).card ∧
      ((selected G).card = 6 → ∀ y ∈ selected G, score G y = 8) := by
  have sum : (∑ _y ∈ high G, 12) ≤
      ∑ y ∈ high G, (score G y + 4 * (if score G y ≤ 11 then 1 else 0)) := by
    refine Finset.sum_le_sum ?_
    intro y hy
    specialize floor y hy
    split_ifs <;> omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.card_filter] at sum
  unfold highCount at total
  unfold selected
  refine ⟨by omega,?_⟩
  intro card y hy
  obtain ⟨inH,low⟩ := Finset.mem_filter.mp hy
  by_contra ne
  have strict : (∑ _y ∈ high G, 12) <
      ∑ y ∈ high G, (score G y + 4 * (if score G y ≤ 11 then 1 else 0)) := by
    refine Finset.sum_lt_sum ?_ ⟨y,inH,?_⟩
    · intro z hz
      have := floor z hz
      split_ifs <;> omega
    rw [ite_eq_left low]
    have := floor y inH
    omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.card_filter] at strict
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget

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
local instance tightRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance tightRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tightRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance tightRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open Arc.Seven

theorem tight_open (d : (G).Dart) (deg : (G).degree d.fst = 7)
    (hit : Tile.SingleSix (Tile.degrees R d) ∨ Tile.DoubleSix (Tile.degrees R d)) : False := by
  let e := WheelNeighborhood.around R d (-(1 : Index 2)).val
  have size : (G).degree e.fst = 7 := by
    unfold e
    rw [WheelNeighborhood.around_fst]
    exact deg
  have read {k : ℕ} [NeZero k] {O : Layout 2 k} (h : ArcAt (Tile.degrees R d) O)
      (i) (ne : i ≠ Arc.last 2) : (G).degree (petal R e (-i)) = O.width i + 4 := by
    unfold e
    rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d deg]
    exact h i ne
  rcases Arc.Seven.read hit with h|h|h|h
  · exact open_rule A small pt Run555655.shell Run555655.span Run555655.allowed
      Run555655.solve (by decide +kernel) e size (read h)
  · exact open_rule A small pt Run556555.shell Run556555.span Run556555.allowed
      Run556555.solve (by decide +kernel) e size (read h)
  · exact open_rule A small pt Run556556.shell Run556556.span Run556556.allowed
      Run556556.solve (by decide +kernel) e size (read h)
  · exact open_rule A small pt Run655655.shell Run655655.span Run655655.allowed
      Run655655.solve (by decide +kernel) e size (read h)

theorem floor_eight (v : OrbitFace (original A small pt).toRotationSystem)
    (big : 7 ≤ (G).degree v) : 8 ≤ Budget.score G v := by
  by_contra low
  obtain ⟨bound,hit⟩ := score_bound A small pt v big
  obtain ⟨deg,y,e,hi⟩ := hit (by omega)
  let d : (G).Dart := ⟨(v,y),e⟩
  obtain ⟨first,count,t,w,b,eq⟩ := read_row A small pt (n := 2) d deg big
    (by change Budget.score G v ≤ 11; omega)
  apply tight_open A small pt d deg
  refine Tile.read_seven b (first.symm ▸ hi) ?_ ?_
  · rw [count,← eq]
    change Budget.score G v ≤ 7
    omega
  rw [count]
  exact reserve A small pt v

theorem six_hubs :
    6 ≤ (Budget.selected G).card ∧
    ((Budget.selected G).card = 6 → ∀ y ∈ Budget.selected G, Budget.score G y = 8) ∧
    ∀ y ∈ Budget.selected G, 7 ≤ (G).degree y ∧ (G).degree y ≤ 13 := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have total := Budget.total_score geo (ReferenceCurvatureLocalization.fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  obtain ⟨m,h⟩ := Budget.six total
    (fun y hy => floor_eight A small pt y (Finset.mem_filter.mp hy).2)
  exact ⟨m,h,(five_hubs A small pt).2.2.1⟩

end
end FourColor.Augment.Local.Port.Wheel
