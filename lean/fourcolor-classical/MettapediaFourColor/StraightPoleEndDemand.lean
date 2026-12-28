import MettapediaFourColor.StraightPoleEndRelay

/-!
# Six units for every unburied pentagon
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

def twinEnd (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ a b, a ≠ b ∧ G.Adj a p ∧ G.Adj b p ∧ 7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧
    ¬shortPole G a ∧ ¬shortPole G b ∧ ¬interiorAt G a p ∧ ¬interiorAt G b p

theorem pair_sum {m : ℕ} (diff : a ≠ b) (ha : 7 ≤ G.degree a) (hb : 7 ≤ G.degree b)
    (va : m ≤ endPay G p a) (vb : m ≤ endPay G p b) :
    m + m ≤ ∑ v ∈ LargeFaces G, endPay G p v := by
  classical
  have sub : ({a,b} : Finset W) ⊆ LargeFaces G := by
    intro v h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := endPay G p) sub
    (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_pair diff]
  exact Nat.add_le_add va vb

theorem twin_paid (twin : twinEnd G p) :
    12 ≤ ∑ v ∈ LargeFaces G, endPay G p v := by
  obtain ⟨a,b,ab,ea,eb,ha,hb,sa,sb,va,vb⟩ := twin
  exact pair_sum ab ha hb (pay_end ea va (.inl sa)) (pay_end eb vb (.inl sb))

variable (h : StripRules R)
include geo h

theorem end_paid (five : G.degree p = 5) (free : ¬buried G p) :
    6 ≤ ∑ v ∈ LargeFaces G, endPay G p v := by
  by_cases touch : Touch G p
  · obtain ⟨a,e,high⟩ := touch
    by_cases joint : JointAt G p
    · obtain ⟨b,c,bc,pb,hb,pc,hc⟩ := joint
      by_cases tb : interiorAt G b p
      · exact relay geo h five free pb.symm hb tb
      by_cases tc : interiorAt G c p
      · exact relay geo h five free pc.symm hc tc
      exact pair_sum bc hb hc (half_end pb.symm tb) (half_end pc.symm tc)
    by_cases ta : interiorAt G a p
    · exact relay geo h five free e.symm high ta
    have m : a ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩
    exact (pay_end e.symm ta (.inr ⟨five,joint⟩)).trans
      (Finset.single_le_sum (f := endPay G p) (fun _ _ => Nat.zero_le _) m)
  have old := six_units geo h.toLastRules five
  refine old.trans (Finset.sum_le_sum fun v hv => ?_)
  have no : ¬G.Adj v p := fun e => touch ⟨_,e.symm,(Finset.mem_filter.mp hv).2⟩
  simp [endPay,pay,no]

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
