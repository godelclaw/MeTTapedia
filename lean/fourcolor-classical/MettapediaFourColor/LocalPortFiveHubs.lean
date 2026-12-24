import MettapediaFourColor.LocalPortTileIsolated

/-!
# Five distinct low-score hubs

Every high petal forces the hub score up to seven. With no
high petal the floor is eight. Euler supplies a total shortfall
of at least 24 from twelve per high vertex. Each selected hub
can contribute at most five to this shortfall, and only a seven
touching another high vertex can contribute the full five.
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

def selected (G : SimpleGraph V) [G.LocallyFinite] :=
  (high G).filter fun y => score G y ≤ 11

def lowest (G : SimpleGraph V) [G.LocallyFinite] :=
  (high G).filter fun y => score G y = 7

theorem total_score (geo : WheelGeometricDomain.Data R)
    (euler : (fives G).card = 12 + negativeCurvature G)
    (need : ∀ x ∈ fives G, 1 ≤ contacts G x)
    (reserve : ∀ y ∈ high G, 2 ≤ other G y) :
    (∑ y ∈ high G, score G y) + 24 ≤ 12 * highCount G := by
  have book := account G euler need reserve
  have enough := budget geo
  have fix (y) (hy : y ∈ high G) :
      score G y = (score G y - 2 * other G y) + 2 * (other G y - 2) + 4 := by
    have := reserve y hy
    unfold score
    omega
  rw [Finset.sum_congr rfl fix,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,smul_eq_mul]
  unfold highCount at *
  omega

theorem many (total : (∑ y ∈ high G, score G y) + 24 ≤ 12 * highCount G)
    (floor : ∀ y ∈ high G, 7 ≤ score G y) :
    24 ≤ 4 * (selected G).card + (lowest G).card ∧ 5 ≤ (selected G).card := by
  have sum : (∑ _y ∈ high G, 12) ≤
      ∑ y ∈ high G, (score G y + 4 * (if score G y ≤ 11 then 1 else 0) +
        (if score G y = 7 then 1 else 0)) := by
    refine Finset.sum_le_sum ?_
    intro y hy
    specialize floor y hy
    split_ifs <;> omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.card_filter,← Finset.card_filter] at sum
  have sub : lowest G ⊆ selected G := by
    intro y hy
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨h,by omega⟩
  have le := Finset.card_le_card sub
  unfold highCount at total
  unfold lowest selected at le ⊢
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
local instance scoreRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance scoreRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance scoreRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance scoreRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

theorem score_bound (v : OrbitFace (original A small pt).toRotationSystem)
    (big : 7 ≤ (G).degree v) :
    7 ≤ Budget.score G v ∧ (Budget.score G v = 7 → (G).degree v = 7 ∧
      ∃ y, (G).Adj v y ∧ 7 ≤ (G).degree y) := by
  by_cases expensive : 8 ≤ Budget.score G v
  · exact ⟨by omega,by omega⟩
  obtain ⟨y,e,high⟩ : ∃ y, (G).Adj v y ∧ 7 ≤ (G).degree y := by
    by_contra! h
    exact expensive (isolated_score A small pt v big (fun w a => by have := h w a; omega))
  let d : (G).Dart := ⟨(v,y),e⟩
  let n := (G).degree v - 5
  have size : (G).degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ (G).degree v)).symm
  have cheap : Budget.score G v ≤ 11 := by omega
  obtain ⟨first,count,t,w,b,eq⟩ := read_row A small pt d size big cheap
  have bound := Tile.contact b (first.symm ▸ high)
  rw [count] at bound
  change Budget.score G v = 2 * Budget.other G v + _ at eq
  change n + 5 + 2 + (2 - ∑ i, w i) ≤ 3 * Budget.other G v + _ at bound
  have spare := reserve A small pt v
  change (G).degree v = n + 5 at size
  exact ⟨by omega,fun _ => ⟨by omega,y,e,high⟩⟩

theorem five_hubs :
    24 ≤ 4 * (Budget.selected G).card + (Budget.lowest G).card ∧
      5 ≤ (Budget.selected G).card ∧
      (∀ y ∈ Budget.selected G, 7 ≤ (G).degree y ∧ (G).degree y ≤ 13) ∧
      ∀ y ∈ Budget.lowest G, (G).degree y = 7 ∧ ∃ z, (G).Adj y z ∧ 7 ≤ (G).degree z := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have total := Budget.total_score geo (ReferenceCurvatureLocalization.fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  obtain ⟨bill,number⟩ := Budget.many total
    (fun y hy => (score_bound A small pt y (Finset.mem_filter.mp hy).2).1)
  refine ⟨bill,number,?_,?_⟩
  · intro y hy
    obtain ⟨m,cheap⟩ := Finset.mem_filter.mp hy
    have low : 7 ≤ (G).degree y := (Finset.mem_filter.mp m).2
    refine ⟨low,?_⟩
    by_contra! big
    obtain ⟨z,e⟩ := (degree_pos_iff_exists_adj («G» := G) (v := y)).mp (by omega)
    let d : (G).Dart := ⟨(y,z),e⟩
    have deg : (G).degree y = (G).degree y - 5 + 5 := (Nat.sub_add_cancel (by omega)).symm
    exact long_rim A small pt d deg cheap (by omega)
  intro y hy
  obtain ⟨m,eq⟩ := Finset.mem_filter.mp hy
  exact (score_bound A small pt y (Finset.mem_filter.mp m).2).2 eq

end
end FourColor.Augment.Local.Port.Wheel
