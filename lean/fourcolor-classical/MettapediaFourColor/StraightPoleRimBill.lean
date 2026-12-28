import MettapediaFourColor.StraightPoleTwoDemands

/-!
# The bill at each large vertex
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable (h : StripGuards R) {s e : W}
include geo h

def stripBill (G : SimpleGraph W) [G.LocallyFinite] (p a : W) : ℕ :=
  (if G.Adj a p then 2 else 0) + (if BareFive G p ∧ SharedRim G p a then 1 else 0)

theorem pentagon_bill (five : G.degree p = 5) : 2 ≤ ∑ a ∈ LargeFaces G, stripBill G p a := by
  classical
  by_cases touch : Touch G p
  · obtain ⟨a,e,high⟩ := touch
    have mem : a ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩
    apply le_trans _ (Finset.single_le_sum (f := stripBill G p) (fun _ _ => Nat.zero_le _) mem)
    rw [stripBill,ite_eq_left e.symm]
    omega
  have hp : BareFive G p := ⟨five,touch⟩
  obtain ⟨a,b,ha,hb,ab,sa,sb⟩ := two_demands geo h hp
  have sub : ({a,b} : Finset W) ⊆ LargeFaces G := by
    intro v m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := stripBill G p) sub
    (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_pair ab,stripBill,stripBill,ite_eq_left (And.intro hp sa),ite_eq_left (And.intro hp sb)]
  omega

variable {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
include num

omit h in
theorem shared_index (share : SharedRim G p d.fst) :
    ∃ i : Index n, G.Adj (petal R d i) p ∧ G.Adj (petal R d (i+1)) p := by
  obtain ⟨c,z,pc,pz,cz,ac,az⟩ := share
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num ac
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num az
  rcases (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial i j).mp cz
    with e|e
  · subst j
    exact ⟨i,pc.symm,pz.symm⟩
  subst i
  exact ⟨j,pz.symm,pc.symm⟩

theorem marked_bill :
    ((Fives G).filter fun p => BareFive G p ∧ SharedRim G p d.fst).card ≤
      (Finset.univ.filter fun i : Index n => BareMark G (petal R d i) (petal R d (i+1))).card := by
  classical
  let S := (Fives G).filter fun p => BareFive G p ∧ SharedRim G p d.fst
  have demand (p) (m : p ∈ S) := shared_index geo d num (Finset.mem_filter.mp m).2.2
  choose! f point using demand
  apply Finset.card_le_card_of_injOn f
  · intro p m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,(Finset.mem_filter.mp m).2.1,point p m⟩
  intro p mp q mq e
  by_contra diff
  apply h.alone (p := p) (q := q)
  have f1 := (point p mp).1.symm
  rw [e] at f1
  exact ⟨(Finset.mem_filter.mp mp).2.1,(Finset.mem_filter.mp mq).2.1,diff,_,
    f1,(point q mq).1.symm⟩

end
end FourColor.Augment.Local.Straight.Surround
