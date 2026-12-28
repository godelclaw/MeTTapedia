import MettapediaFourColor.StraightPoleCentreRim

/-!
# At least four large vertices outside a large centre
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
open scoped Classical
def remote (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (LargeFaces G).filter fun x => x ≠ a ∧ ¬G.Adj a x

def neighbourBill (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ x ∈ G.neighborFinset a, bill G x

theorem split_bill (a : W) :
    (∑ x ∈ (LargeFaces G).erase a, bill G x) =
    neighbourBill G a + ∑ x ∈ remote G a, bill G x := by
  have inside : (G.neighborFinset a).filter (fun x => 7 ≤ G.degree x) =
      ((LargeFaces G).erase a).filter (G.Adj a) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase,LargeFaces,G.mem_neighborFinset,Finset.mem_univ,true_and]
    exact ⟨fun ⟨e,m⟩ => ⟨⟨e.ne.symm,m⟩,e⟩,fun ⟨⟨_,m⟩,e⟩ => ⟨e,m⟩⟩
  have outside : remote G a = ((LargeFaces G).erase a).filter fun x => ¬G.Adj a x := by
    ext x
    simp only [remote,Finset.mem_filter,Finset.mem_erase]
    tauto
  have book : neighbourBill G a = ∑ x ∈ (G.neighborFinset a).filter
      (fun x => 7 ≤ G.degree x), bill G x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x m ne
    exact ite_eq_right fun k => ne (Finset.mem_filter.mpr ⟨m,k⟩)
  rw [outside,book,inside,Finset.sum_filter_add_sum_filter_not]

variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h

theorem across (large : 7 ≤ G.degree a) :
    valueAt G a + 300 ≤ ∑ x ∈ (LargeFaces G).erase a, bill G x := by
  have eq : a ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩
  have ceiling := weighted_ceiling geo h
  have sub (x) (hx : x ∈ (LargeFaces G).erase a) : 300 ≤ valueAt G x + bill G x := by
    have high : 7 ≤ G.degree x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    rw [bill,ite_eq_left high,shortfall]
    omega
  have total := Finset.sum_le_sum sub
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at total
  rw [← Finset.sum_erase_add _ _ eq, ← Finset.card_erase_add_one eq] at ceiling
  omega

include noTurn in
theorem outside_four (large : 7 ≤ G.degree a) : 4 ≤ (remote G a).card := by
  have total := across geo h large
  rw [split_bill a] at total
  have paid : neighbourBill G a ≤ valueAt G a := pay geo h noTurn large
  have each (x) (m : x ∈ remote G a) : bill G x ≤ 75 := by
    have high : 7 ≤ G.degree x := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
    have := sharp_floor geo h noTurn high
    rw [bill,ite_eq_left high,shortfall]
    omega
  have cap := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul] at cap
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
