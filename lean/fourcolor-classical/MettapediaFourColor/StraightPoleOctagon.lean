import MettapediaFourColor.StraightPoleSixUnits
import MettapediaFourColor.StraightPoleSolo
import MettapediaFourColor.LocalPortTernaryPairedEight
import MettapediaFourColor.LocalPortTernarySpacingTwo
import MettapediaFourColor.LocalPortTernarySpacingThree
import MettapediaFourColor.LocalPortTernarySpacingFour

/-!
# Two pentagons anywhere on an octagon with no large neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

include geo

theorem two_marks (d : G.Dart) (num : G.degree d.fst = 3 + 5)
    (lone : ¬Touch G d.fst) (j k : Index 3) (hit : G.degree (petal R d j) = 5)
    (other : G.degree (petal R d k) = 5) (ne : j ≠ k) : FitsRim R d.fst := by
  let f (i : Index 3) := G.degree (petal R d i) = 5
  have low (i : Index 3) : f i ∨ G.degree (petal R d i) = 6 := by
    have := geo.minimum_degree (petal R d i)
    have small : G.degree (petal R d i) ≤ 6 :=
      le_of_not_gt (fun e => lone ⟨_,petal_adjacent R d _,e⟩)
    unfold f
    omega
  have apply_pair (m i : Index 3) (left : f i) (right : f (i-m))
      {L : Layout 3 14} (ord : Row.Numbered L) (win : Row.Repair L)
      (shape : ∀ t, L.width t = 1 → t = 0 ∨ t = m) : FitsRim R d.fst := by
    apply fit_rim geo ord win d num low i
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases shape t ht with rfl|rfl
    · rwa [sub_zero]
    exact right
  have choose (i m : Index 3) (hi : f i) (hm : f m)
      (s : i-1 = m ∨ i-2 = m ∨ i-3 = m ∨ i-4 = m) : FitsRim R d.fst := by
    rcases s with rfl|rfl|rfl|rfl
    · exact apply_pair 1 i hi hm pairedEight_order pairedEight_repair (by decide +kernel)
    · exact apply_pair 2 i hi hm spacingTwo_order spacingTwo_repair (by decide +kernel)
    · exact apply_pair 3 i hi hm spacingThree_order spacingThree_repair (by decide +kernel)
    · exact apply_pair 4 i hi hm spacingFour_order spacingFour_repair (by decide +kernel)
  have order : ∀ i m : Index 3, i ≠ m →
      (i-1 = m ∨ i-2 = m ∨ i-3 = m ∨ i-4 = m) ∨
      (m-1 = i ∨ m-2 = i ∨ m-3 = i ∨ m-4 = i) := by decide +kernel
  exact (order j k ne).elim (choose j k hit other) (choose k j other hit)

theorem sparse_small (h : LastRules R) (high : 7 ≤ G.degree a) (eight : G.degree a ≤ 8)
    (lone : ¬Touch G a) : (rim_fives G a).card + 7 ≤ G.degree a := by
  by_cases seven : G.degree a = 7
  · have empty : rim_fives G a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p m
      obtain ⟨adj,five⟩ := Finset.mem_filter.mp m
      exact h.bad a high lone (single_seven seven lone ((G.mem_neighborFinset _ _).mp adj) five)
    rw [empty,Finset.card_empty]
    omega
  by_contra! extra
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (show 1 < (rim_fives G a).card by omega)
  obtain ⟨mp,fp⟩ := Finset.mem_filter.mp hp
  obtain ⟨mq,fq⟩ := Finset.mem_filter.mp hq
  let d : G.Dart := ⟨(a,p),(G.mem_neighborFinset _ _).mp mp⟩
  have num : G.degree d.fst = 3 + 5 := show G.degree a = _ by omega
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ((G.mem_neighborFinset _ _).mp mq)
  exact h.bad a high lone (two_marks geo d num lone 0 j fp fq (fun e => ne (congrArg (petal R d) e)))

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
