import MettapediaFourColor.StraightPoleCentreSix

/-!
# No vertex covers all but three large vertices in a remaining obstruction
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
theorem force_six (a : W) (small : G.degree a < 7)
    (many : 9 ≤ (LargeFaces G).card) (out : (remote G a).card ≤ 3) :
    G.degree a = 6 ∧ ∀ x, G.Adj a x → 7 ≤ G.degree x := by
  have inside : (LargeFaces G).filter (G.Adj a) ⊆ G.neighborFinset a :=
    fun _ m => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp m).2
  have outside : (LargeFaces G).filter (fun x => ¬G.Adj a x) ⊆ remote G a := by
    intro x m
    obtain ⟨big,miss⟩ := Finset.mem_filter.mp m
    have high : 7 ≤ G.degree x := (Finset.mem_filter.mp big).2
    exact Finset.mem_filter.mpr ⟨big,fun e => by subst x; omega,miss⟩
  have bound := Finset.card_le_card outside
  have both := Finset.card_filter_add_card_filter_not (s := LargeFaces G) (G.Adj a)
  have size := Finset.card_le_card inside
  rw [card_neighborFinset_eq_degree] at size
  have eq := Finset.eq_of_subset_of_card_le inside (by rw [card_neighborFinset_eq_degree]; omega)
  refine ⟨by omega,fun x ax => ?_⟩
  have m := (G.mem_neighborFinset _ _).mpr ax
  rw [← eq] at m
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2

def Hub (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ a : W, (remote G a).card ≤ 3

include geo in
theorem spread (h : Guards R) (noTurn : ¬SoleTurn G)
    (many : 9 ≤ (LargeFaces G).card) : ¬Hub G := by
  rintro ⟨a,out⟩
  by_cases high : 7 ≤ G.degree a
  · have := outside_four geo h noTurn high
    omega
  obtain ⟨six,all⟩ := force_six a (by omega) many out
  have inside (x) (m : x ∈ G.neighborFinset a) : bill G x ≤ 62 := by
    have ax := (G.mem_neighborFinset _ _).mp m
    have := around_six geo h noTurn six all ax
    rw [bill,ite_eq_left (all x ax),shortfall]
    omega
  have outside (x) (m : x ∈ remote G a) : bill G x ≤ 75 := by
    have big : 7 ≤ G.degree x := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
    have := sharp_floor geo h noTurn big
    rw [bill,ite_eq_left big,shortfall]
    omega
  have cost := Finset.sum_le_sum inside
  have left := Finset.sum_le_sum outside
  rw [Finset.sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,six] at cost
  rw [Finset.sum_const,nsmul_eq_mul] at left
  have absent : a ∉ LargeFaces G := fun m => high (Finset.mem_filter.mp m).2
  have total : (600 : ℤ) ≤ ∑ x ∈ LargeFaces G, bill G x := by
    have per (x) (m : x ∈ LargeFaces G) : 300 ≤ valueAt G x + bill G x := by
      rw [bill,ite_eq_left (show 7 ≤ G.degree x from (Finset.mem_filter.mp m).2),shortfall]
      omega
    have t := Finset.sum_le_sum per
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at t
    have := weighted_ceiling geo h
    omega
  have split := split_bill (G := G) a
  rw [Finset.erase_eq_of_notMem absent,neighbourBill] at split
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
