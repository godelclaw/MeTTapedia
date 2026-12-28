import MettapediaFourColor.StraightPoleCentreLowTotal

/-!
# Three large neighbours of one pentagon force slack in the global sum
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

namespace Centre
def Spill (G : SimpleGraph W) [G.LocallyFinite] := ∃ x, G.degree x = 5 ∧ 3 ≤ largeDegree G x

theorem overpaid (five : G.degree x = 5) (many : 3 ≤ largeDegree G x) :
    required G x < ∑ v ∈ LargeFaces G, if G.Adj v x then spend G x else 0 := by
  have t : Touch G x := large_iff.mp (by omega)
  have j : JointAt G x := joint_iff.mp (by omega)
  have few : (nearBare G x).card ≤ 2 := by
    have sub : nearBare G x ⊆ (G.neighborFinset x).filter (fun v => ¬7 ≤ G.degree v) := by
      intro v m
      obtain ⟨h,e⟩ := Finset.mem_filter.mp m
      have low : G.degree v = 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,by omega⟩
    have eq := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun v => 7 ≤ G.degree v)
    rw [G.card_neighborFinset_eq_degree] at eq
    unfold largeDegree at many
    have le := Finset.card_le_card sub
    omega
  have at_x : spend G x = 5 := by
    simp [spend,slot,five,j,required,t]
    omega
  have same : (LargeFaces G).filter (fun v => G.Adj v x) =
      (G.neighborFinset x).filter (fun v => 7 ≤ G.degree v) := by
    ext v
    simp [LargeFaces,adj_comm (v := v), and_comm]
  rw [← Finset.sum_filter,same,Finset.sum_const,at_x,smul_eq_mul]
  simp only [required,five,t,and_self,↓reduceIte]
  unfold largeDegree at many
  omega

include geo in
theorem strict_budget (h : Guards R) (spill : Spill G) :
    (∑ a ∈ LargeFaces G, valueAt G a) + 600 < 300 * ((LargeFaces G).card : ℤ) := by
  obtain ⟨x,five,many⟩ := spill
  have charge := Finset.sum_lt_sum (s := Finset.univ) (fun z _ => enough geo h.cov z)
    ⟨x,Finset.mem_univ _,overpaid five many⟩
  rw [required_total,Finset.sum_comm] at charge
  have bill := Finset.sum_congr (s₁ := LargeFaces G) rfl fun v _ => spent (G := G) v
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← places] at bill
  have := weighted_bound geo h
  have := h.balance
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
