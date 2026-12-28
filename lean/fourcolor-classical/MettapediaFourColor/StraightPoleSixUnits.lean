import MettapediaFourColor.StraightPolePackedSite
import MettapediaFourColor.StraightPoleTwelveExposed

/-!
# Six units for every pentagon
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

def units (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  2 * arrivals G a + 3 * ((rim_fives G a).card + (singles G a).card)

def pay (G : SimpleGraph W) [G.LocallyFinite] (p a : W) : ℕ :=
  (if G.Adj a p then 3 else 0) +
  (if G.Adj a p ∧ privateFive G p then 3 else 0) +
  (if ¬Touch G p ∧ Via G p a then 2 else 0)

theorem read_units (a : W) : (∑ p ∈ Fives G, pay G p a) = units G a := by
  have one : (Fives G).filter (fun p => G.Adj a p) = rim_fives G a := by
    ext x; simp [Fives,rim_fives,and_comm]
  have two : (Fives G).filter (fun p => G.Adj a p ∧ privateFive G p) = singles G a := by
    ext x; simp [Fives,singles,privateFive]; tauto
  have three : (Fives G).filter (fun p => ¬Touch G p ∧ Via G p a) =
      (holes G).filter (fun p => Via G p a) := by
    rw [holes,Finset.filter_filter]
  unfold pay units arrivals
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,one,two,three]
  omega

variable (h : LastRules R)
include geo h

theorem six_units (five : G.degree p = 5) : 6 ≤ ∑ a ∈ LargeFaces G, pay G p a := by
  classical
  by_cases touch : Touch G p
  · obtain ⟨a,e,high⟩ := touch
    by_cases joint : JointAt G p
    · obtain ⟨b,c,bc,pb,hb,pc,hc⟩ := joint
      have sub : ({b,c} : Finset W) ⊆ LargeFaces G := by
        intro v m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := pay G p) sub
        (fun _ _ _ => Nat.zero_le _))
      rw [Finset.sum_pair bc,pay,pay,ite_eq_left pb.symm,ite_eq_left pc.symm]
      omega
    have mem : a ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩
    apply le_trans _ (Finset.single_le_sum (f := pay G p) (fun _ _ => Nat.zero_le _) mem)
    have u : privateFive G p := ⟨five,joint⟩
    rw [pay,ite_eq_left e.symm,ite_eq_left (And.intro e.symm u)]
    omega
  have three := lower_three geo h.cov (show BareFive G p from ⟨five,touch⟩)
  apply le_trans (b := ∑ _a ∈ (LargeFaces G).filter (Via G p), 2)
  · rw [Finset.sum_const,smul_eq_mul]
    omega
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold pay
  by_cases t : Via G p a
  · rw [ite_eq_left t,ite_eq_left (And.intro touch t)]
    omega
  rw [ite_eq_right t]
  exact Nat.zero_le _

theorem unit_demand : 6 * (Fives G).card ≤ ∑ a ∈ LargeFaces G, units G a := by
  have sum := Finset.sum_le_sum (s := Fives G) fun p m =>
    six_units geo h (p := p) (Finset.mem_filter.mp m).2
  rw [Finset.sum_const,smul_eq_mul,mul_comm,Finset.sum_comm] at sum
  simp_rw [read_units] at sum
  exact sum

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
