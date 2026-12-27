import MettapediaFourColor.StraightPoleCharge

/-!
# Where the twelve units can still occur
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

def Pays (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  G.degree v ≤ 15 ∧ G.degree v < (rim_fives G v).card + 6

variable (cov : Covered G) (sparse : Sparse G) (pairs : PairedOnly G)
include geo cov sparse pairs

open Classical in
omit [Finite W] in
theorem pay_count [Fintype W]
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    4 ≤ ((LargeFaces G).filter fun x => Pays G x).card := by
  have point (v) (a : v ∈ LargeFaces G) : (rim_fives G v).card + 6 ≤
      G.degree v + (if Pays G v then 3 else 0) := by
    have d : 7 ≤ G.degree v := (Finset.mem_filter.mp a).2
    have h := rim_price geo cov sparse pairs d
    unfold Pays
    split <;> omega
  have bound := Finset.sum_le_sum (s := LargeFaces G) point
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,← places] at bound
  have h := rim_count geo cov pairs
  omega

omit sparse in
theorem pays_only (high : 7 ≤ G.degree v) (pay : Pays G v) :
    ∃ w, Only G v w := by
  have cost := pay.2
  obtain ⟨p,h⟩ := Finset.card_pos.mp (show 0 < (rim_fives G v).card by omega)
  obtain ⟨a,d⟩ := Finset.mem_filter.mp h
  obtain ⟨w,e⟩ := companion geo cov ((G.mem_neighborFinset _ _).mp a) d
  exact ⟨w,e,fun z t => Classical.byContradiction fun ne => pairs v high ⟨z,w,t,e,ne⟩⟩

end
end FourColor.Augment.Local.Straight.Surround
