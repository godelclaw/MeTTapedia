import MettapediaFourColor.StraightPolePairedMap

/-!
# Four exceptional rims must remain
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

/-- A difficult rim can be dropped when disjoint pairing covers it. -/
def exposedRim (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  difficult G a ∧ ¬(9 ≤ G.degree a ∧ quietRim G a ∧ ¬forkAt G a)

def exposedRims (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter (exposedRim G)

omit [Fintype W] in
theorem paired_charge (high : 7 ≤ G.degree a) :
    pairedBill G a ≤ 6 * G.degree a + if exposedRim G a then 18 else 0 := by
  unfold pairedBill exposedRim
  split
  · omega
  rename_i off
  split
  · exact local_max high
  rename_i c
  rw [add_zero]
  exact local_spare (fun m => c ⟨m,off⟩)

theorem few_exposed (few : (exposedRims G).card ≤ 3) : pairBudget G := by
  have pay := Finset.sum_le_sum (s := LargeFaces G)
    fun a m => paired_charge (G := G) (a := a) (Finset.mem_filter.mp m).2
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← degree_sum] at pay
  unfold pairBudget
  change ((LargeFaces G).filter fun a => exposedRim G a).card ≤ 3 at few
  omega

theorem independent_rims (apart : ∀ a, 7 ≤ G.degree a → ¬Touch G a)
    (smooth : ∀ a, 9 ≤ G.degree a → G.degree a < 18 →
      ∀ t, G.Adj a t → ¬contested G a t) : pairBudget G := by
  apply few_exposed
  have empty : exposedRims G = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro a m
    obtain ⟨ha,⟨_,_,cap,meet⟩,off⟩ := Finset.mem_filter.mp m
    have low := apart a (Finset.mem_filter.mp ha).2
    have tall := (meet.resolve_left low).1
    refine off ⟨tall,⟨low,smooth a tall (by omega)⟩,?_⟩
    rintro ⟨p,u,v,_,_,_,_,uv,hu,hv⟩
    exact apart u hu ⟨_,uv,hv⟩
  rw [empty,Finset.card_empty]
  decide

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
