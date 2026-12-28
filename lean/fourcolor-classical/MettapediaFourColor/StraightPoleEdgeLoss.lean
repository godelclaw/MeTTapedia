import MettapediaFourColor.StraightPoleShareSlot

/-!
# The price of an edge joining two large vertices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


def loss (G : SimpleGraph W) [G.LocallyFinite] (z : W) := 10 - slot G z

def losses (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∑ z ∈ G.neighborFinset v, loss G z

omit [Finite W] in
theorem full_loss (high : 7 ≤ G.degree b) : loss G b = 10 := by
  simp [loss,slot,show G.degree b ≠ 5 by omega,show G.degree b ≠ 6 by omega]

omit [Finite W] in
theorem joint_loss (joint : JointAt G z) : 5 ≤ loss G z := by
  unfold loss slot
  split_ifs <;> omega

omit [Finite W] in
theorem split_loss (set : Finset W) (sub : set ⊆ G.neighborFinset v)
    (base : 20 ≤ ∑ z ∈ set, loss G z) (cheap : losses G v ≤ 20)
    (vc : G.Adj v c) (hc : 7 ≤ G.degree c) : c ∈ set := by
  by_contra no
  have large := Finset.sum_le_sum_of_subset (f := loss G)
    (show insert c set ⊆ G.neighborFinset v from Finset.insert_subset
      ((G.mem_neighborFinset _ _).mpr vc) sub)
  rw [Finset.sum_insert no,full_loss hc] at large
  unfold losses at cheap
  omega

include geo in
/-- The large neighbour consumes ten units. The two common neighbours
consume at least five apiece. Equality leaves no other large neighbour. -/
theorem edge_loss (high : 7 ≤ G.degree v) (vb : G.Adj v b) (hb : 7 ≤ G.degree b) :
    20 ≤ losses G v ∧
      (losses G v ≤ 20 → ∀ c, G.Adj v c → 7 ≤ G.degree c → c = b) := by
  obtain ⟨x,y,ne,vx,bx,vy,by'⟩ := Port.Height.Flood.twice geo vb
  have lx := joint_loss (show JointAt G x from ⟨v,b,vb.ne,vx.symm,high,bx.symm,hb⟩)
  have ly := joint_loss (show JointAt G y from ⟨v,b,vb.ne,vy.symm,high,by'.symm,hb⟩)
  have sub : ({b,x,y} : Finset W) ⊆ G.neighborFinset v := by
    intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> apply (G.mem_neighborFinset _ _).mpr <;> assumption
  have bound : 20 ≤ ∑ z ∈ ({b,x,y} : Finset W), loss G z := by
    simp only [Finset.sum_insert (by simp [bx.ne,by'.ne] : b ∉ ({x,y} : Finset W)),
      Finset.sum_pair ne,full_loss hb]
    omega
  have le := Finset.sum_le_sum_of_subset (f := loss G) sub
  refine ⟨bound.trans le,?_⟩
  intro small c vc hc
  have yes := split_loss _ sub bound small vc hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at yes
  have l := full_loss hc
  unfold losses at small
  simp only [Finset.sum_insert (by simp [bx.ne,by'.ne] : b ∉ ({x,y} : Finset W)),
    Finset.sum_pair ne,full_loss hb] at le
  rcases yes with rfl | rfl | rfl <;> first | rfl | omega

end
end FourColor.Augment.Local.Straight.Surround
