import MettapediaFourColor.StraightPoleLeafCredit

/-!
# Count payments in both directions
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

open EndCount

namespace LeafPay

def collectedAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ p ∈ G.neighborFinset a, pay G p a

theorem flip_pay (G : SimpleGraph W) [G.LocallyFinite] :
    ∑ p ∈ Fives G, paid G p =
      ∑ a ∈ (LargeFaces G).filter (fun a => G.degree a = 7), collectedAt G a := by
  classical
  have nbr (x) : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by ext; simp
  have f : ∑ p ∈ Fives G, paid G p = ∑ p, paid G p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x m off
    have ne : G.degree x ≠ 5 := fun e => off (Finset.mem_filter.mpr ⟨m,e⟩)
    simp [paid,pay,ne]
  rw [f]
  refine Eq.trans (b := ∑ a, collectedAt G a) ?_ ?_
  · simp only [paid,collectedAt,nbr,Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [adj_comm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a m off
  have ne : G.degree a ≠ 7 := fun e =>
    off (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,le_of_eq e.symm⟩,e⟩)
  simp [collectedAt,pay,ne]

include geo in
theorem capacity_total (h : Guards R) (quiet : QuietWings G) :
    ∑ p ∈ Fives G, credit G p ≤ 30 * sevenCount G := by
  calc
    _ ≤ ∑ p ∈ Fives G, paid G p := Finset.sum_le_sum
      fun _ hp => credit_paid geo h (Finset.mem_filter.mp hp).2
    _ = _ := flip_pay G
    _ ≤ ∑ _a ∈ (LargeFaces G).filter (fun a => G.degree a = 7), 30 :=
      Finset.sum_le_sum fun _ ha => collected geo h quiet (Finset.mem_filter.mp ha).2
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]; rfl

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
