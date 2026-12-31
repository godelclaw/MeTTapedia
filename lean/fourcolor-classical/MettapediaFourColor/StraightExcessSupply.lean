import MettapediaFourColor.StraightExcessLocal

/-!
# Six distinct centres with pentagons and high neighbours
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Excess
open View

open Incidence

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite]

/-- Count a vertex once, regardless of the number of ways to
choose a pentagon and a large neighbour there. -/
def centres (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter fun a => 0 < cost G a

theorem mem_centres {a : W} : a ∈ centres G ↔
    7 ≤ G.degree a ∧ G.degree a ≤ 11 ∧ Touch G a ∧
    17 * G.degree a + 19 * (upper G a).card < 216 ∧
    G.degree a ≤ (rim_fives G a).card + 6 := by
  simp only [centres,LargeFaces,Finset.mem_filter,Finset.mem_univ,true_and,
    cost,budget,← upper_pos]
  split <;> omega

theorem centre_contact {a : W} (h : a ∈ centres G) :
    ∃ b p, 7 ≤ G.degree a ∧ G.Adj a b ∧ 7 ≤ G.degree b ∧
      G.Adj a p ∧ G.degree p = 5 := by
  obtain ⟨big,_,⟨b,e,hi⟩,_,many⟩ := mem_centres.mp h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (rim_fives G a).card)
  exact ⟨b,p,big,e,hi,(G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp).1,
    (Finset.mem_filter.mp hp).2⟩

omit [Fintype W] in
theorem cost_bound (a : W) (large : 7 ≤ G.degree a) : cost G a ≤ 78 := by
  unfold cost budget
  split <;> omega

theorem six_centres (bill : 432 ≤ excess G) : 6 ≤ (centres G).card := by
  have t : excess G = ∑ a ∈ centres G, cost G a := by
    unfold excess centres
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> omega
  have sum : (∑ a ∈ centres G, cost G a) ≤ ∑ _a ∈ centres G, 78 :=
    Finset.sum_le_sum fun a ha => cost_bound _ (mem_centres.mp ha).1
  rw [Finset.sum_const,smul_eq_mul] at sum
  omega

theorem supply {R : Data G} (geo : WheelGeometricDomain.Data R)
    (safe : PairChecks R) (h : StripRules R) :
    432 ≤ excess G ∧ 6 ≤ (centres G).card := by
  have t := surplus geo safe h
  exact ⟨t,six_centres t⟩

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
