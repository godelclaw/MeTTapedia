import MettapediaFourColor.StraightPoleClusterCap
import MettapediaFourColor.StraightPoleFiveSeparated
import MettapediaFourColor.StraightPoleFourSparse

/-!
# The sum of positive credits forces five independent large vertices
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open Selection EndCount
variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h quiet

theorem credit_total : 1056 ≤ ∑ v ∈ LargeFaces G, credit G v := by
  have cmp (v : W) :
      net G v + (if G.degree v = 5 then 88 else 0) ≤
        if 7 ≤ G.degree v then 88 * (G.degree v : ℤ) - 528 + credit G v -
          6 * (inward G v : ℤ) + 6 * (outward G v : ℤ) else 0 := by
    by_cases high : 7 ≤ G.degree v
    · unfold credit bill
      split_ifs <;> omega
    have := low_net geo h (v := v) (by omega)
    have := geo.minimum_degree v
    split_ifs <;> omega
  have t := Finset.sum_le_sum (s := Finset.univ) fun v _ => cmp v
  rw [Finset.sum_add_distrib,net_zero,zero_add,← Finset.sum_filter,← Finset.sum_filter] at t
  change (∑ _v ∈ Fives G, (88 : ℤ)) ≤ ∑ v ∈ LargeFaces G, _ at t
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum,conserved quiet,← dirs] at t
  have := h.balance
  omega

include noTurn

theorem sparse_total : 1056 ≤ ∑ v ∈ sparseLarge G, credit G v := by
  have eq : ∑ v ∈ sparseLarge G, credit G v = ∑ v ∈ LargeFaces G, credit G v := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x m out
    have big : 5 ≤ largeDegree G x :=
      Nat.le_of_not_gt fun k => out (Finset.mem_filter.mpr ⟨m,by omega⟩)
    exact (credit_links geo h noTurn quiet (Finset.Subset.refl (LargeFaces G))
      (Finset.mem_filter.mp m).2).2.2.2.2 big
  rw [eq]
  exact credit_total geo h quiet

theorem credit_prices : Credit G (sparseLarge G) (credit G) (largeDegree G) := by
  have sub : sparseLarge G ⊆ LargeFaces G := Finset.filter_subset _ _
  have high (x) (m : x ∈ sparseLarge G) : 7 ≤ G.degree x := (Finset.mem_filter.mp (sub m)).2
  have cap (x) (m : x ∈ sparseLarge G) := credit_links geo h noTurn quiet sub (high x m)
  refine ⟨?_,fun x m => credit_cap geo h (high x m) noTurn quiet,
    fun x m => (cap x m).1,fun x m => (cap x m).2.1,fun x m => (cap x m).2.2.1,
    fun x m => (cap x m).2.2.2.1,fun _ m => (Finset.mem_filter.mp m).2⟩
  intro x _
  apply Finset.card_le_card
  intro y my
  obtain ⟨m,e⟩ := Finset.mem_filter.mp my
  exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,high y m⟩

theorem five_sparse : ∃ t ⊆ sparseLarge G, Separate G t ∧ 5 ≤ t.card :=
  Selection.five (credit_prices geo h noTurn quiet) (thin_links geo _)
    (sparse_total geo h noTurn quiet)

end Balance

end
end FourColor.Augment.Local.Straight.Surround
