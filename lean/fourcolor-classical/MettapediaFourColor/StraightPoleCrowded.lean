import MettapediaFourColor.StraightPoleWingsField
import MettapediaFourColor.StraightPoleLinkedFour

/-!
# Five pentagonal neighbours force both flanks of every gap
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

def Crowded (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  G.degree a = 7 ∧ 5 ≤ (atFives G a).card

omit [Fintype W] in
theorem third_mark (crowd : Crowded G a)
    (ab : G.Adj a b) (ax : G.Adj a x) (ay : G.Adj a y)
    (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (db : G.degree b ≠ 5) (dx : G.degree x ≠ 5) : G.degree y = 5 := by
  classical
  by_contra dy
  let s : Finset W := {b,x,y}
  have size : s.card = 3 := by simp [s,bx,by',xy]
  have sub : s ∪ (atFives G a) ⊆ G.neighborFinset a := by
    intro z m
    rw [G.mem_neighborFinset]
    rcases Finset.mem_union.mp m with t|t
    · simp only [s,Finset.mem_insert,Finset.mem_singleton] at t
      rcases t with rfl|rfl|rfl <;> assumption
    exact (mem_atFives.mp t).1
  have dis : Disjoint s (atFives G a) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h m
    have d := (mem_atFives.mp m).2
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> contradiction
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,size,G.card_neighborFinset_eq_degree] at le
  unfold Crowded at crowd
  omega

variable (d : G.Dart) (hub : G.degree d.fst = 2 + 5)
local notation "P" => (fun i : Index 2 => places R d i)

include geo hub in
theorem crowded_flanks (h : Guards R) (crowd : Crowded G d.fst)
    (db : G.degree (P 1) ≠ 5) (i : Index 2)
    (flank : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 6) : G.degree (P i) = 5 := by
  by_contra dx
  have adj (j : Index 2) : G.Adj d.fst (P j) := petal_adjacent R d _
  have inj : Function.Injective P := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic hub e)
  have pay (j : Index 2) (l : 1 ≠ j) (r : i ≠ j) : G.degree (P j) = 5 :=
    third_mark crowd (adj 1) (adj i) (adj j)
      (inj.ne (by rcases flank with rfl|rfl|rfl|rfl <;> decide)) (inj.ne l) (inj.ne r) db dx
  have chain (j : Index 2) (m : 1 ≠ j ∧ 1 ≠ j+1 ∧ 1 ≠ j+1+1 ∧ 1 ≠ j+1+1+1)
      (k : i ≠ j ∧ i ≠ j+1 ∧ i ≠ j+1+1 ∧ i ≠ j+1+1+1) : False :=
    linked_four geo h (by omega) hub.le (adj j) (adj (j+1)) (adj (j+1+1)) (adj (j+1+1+1))
      (pay _ m.1 k.1) (pay _ m.2.1 k.2.1) (pay _ m.2.2.1 k.2.2.1) (pay _ m.2.2.2 k.2.2.2)
      (places_adj geo d hub _) (places_adj geo d hub _) (places_adj geo d hub _)
      (inj.ne (by fin_cases j <;> decide)) (inj.ne (by fin_cases j <;> decide))
  rcases flank with rfl|rfl|rfl|rfl
  · exact chain 2 (by decide) (by decide)
  · exact chain 3 (by decide) (by decide)
  · exact chain 4 (by decide) (by decide)
  exact chain 2 (by decide) (by decide)

end
end FourColor.Augment.Local.Straight.Surround
