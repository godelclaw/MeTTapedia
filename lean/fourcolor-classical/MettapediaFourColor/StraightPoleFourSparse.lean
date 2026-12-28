import MettapediaFourColor.StraightPoleLinkPrices

/-!
# Euler supplies four mutually nonadjacent large vertices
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

open Selection

def shortfall (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  (300 - valueAt G x).toNat

variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem shortfall_total : 600 ≤ ∑ x ∈ sparseLarge G, shortfall G x := by
  have cmp (x) (_ : x ∈ LargeFaces G) : 300 ≤ valueAt G x + (shortfall G x : ℤ) := by
    unfold shortfall
    omega
  have total := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at total
  have eq : ∑ x ∈ sparseLarge G, shortfall G x = ∑ x ∈ LargeFaces G, shortfall G x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x m out
    have big : 5 ≤ largeDegree G x :=
      Nat.le_of_not_gt fun k => out (Finset.mem_filter.mpr ⟨m,by omega⟩)
    have := (link_prices geo h noTurn (Finset.Subset.refl (LargeFaces G))
      (Finset.mem_filter.mp m).2).2.2.2 big
    unfold shortfall
    omega
  rw [eq]
  have := weighted_ceiling geo h
  omega

variable (closed : ¬OpenMove geo)
include closed

theorem shortfall_prices : Prices G (sparseLarge G) (shortfall G) (largeDegree G) := by
  have sub : sparseLarge G ⊆ LargeFaces G := Finset.filter_subset _ _
  have high (x) (m : x ∈ sparseLarge G) : 7 ≤ G.degree x := (Finset.mem_filter.mp (sub m)).2
  have cap (x) (m : x ∈ sparseLarge G) := sharp_floor geo h noTurn (high x m)
  have link (x) (m : x ∈ sparseLarge G) := link_prices geo h noTurn sub (high x m)
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ m => (Finset.mem_filter.mp m).2⟩
  · intro x _
    apply Finset.card_le_card
    intro y my
    obtain ⟨m,e⟩ := Finset.mem_filter.mp my
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,high y m⟩
  · intro x m
    have := cap x m
    unfold shortfall
    omega
  · intro x m y n xy
    have := pair_value geo h noTurn closed xy (high x m) (high y n)
    have := cap x m
    have := cap y n
    unfold shortfall
    omega
  · intro x m d l
    have := (link x m).1 d l
    unfold shortfall
    omega
  · intro x m d
    have := (link x m).2.1 d
    unfold shortfall
    omega
  intro x m d
  have := (link x m).2.2.1 d
  unfold shortfall
  omega

theorem four_sparse : ∃ t ⊆ sparseLarge G, Separate G t ∧ 4 ≤ t.card :=
  Selection.four (shortfall_prices geo h noTurn closed) (thin_links geo _)
    (shortfall_total geo h noTurn)

end
end FourColor.Augment.Local.Straight.Surround
