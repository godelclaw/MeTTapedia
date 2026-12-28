import MettapediaFourColor.StraightPoleStaggerOpen
import MettapediaFourColor.StraightPoleEquality
import MettapediaFourColor.StraightPolePacking

/-!
# A strict surcharge on adjacent large vertices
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

variable (h : Guards R) (noTurn : ¬SoleTurn G) (closed : ¬OpenMove geo)
include geo h noTurn closed

theorem pair_value (ab : G.Adj a b) (ha : 7 ≤ G.degree a) (hb : 7 ≤ G.degree b) :
    451 ≤ valueAt G a + valueAt G b := by
  have x := sharp_floor geo h noTurn ha
  have y := sharp_floor geo h noTurn hb
  by_contra fail
  have s := (cheap_staggered geo h noTurn ha (by omega)).2
  have t := (cheap_staggered geo h noTurn hb (by omega)).2
  exact isolated_ties geo closed _ _ s t ab

theorem tight_set :
    ∃ t ⊆ LargeFaces G, Separate G t ∧
      600 ≤ 74 * ((LargeFaces G).card : ℤ) + (t.card : ℤ) := by
  let t := (LargeFaces G).filter fun a => valueAt G a = 225
  refine ⟨t,Finset.filter_subset _ _,?_,?_⟩
  · intro a ha b hb ab
    obtain ⟨ma,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨mb,eb⟩ := Finset.mem_filter.mp hb
    have := pair_value geo h noTurn closed ab
      (Finset.mem_filter.mp ma).2 (Finset.mem_filter.mp mb).2
    omega
  have lower (a) (ha : a ∈ LargeFaces G) :
      (226 : ℤ) ≤ valueAt G a + (if valueAt G a = 225 then 1 else 0) := by
    have := sharp_floor geo h noTurn (Finset.mem_filter.mp ha).2
    split <;> omega
  have cmp := Finset.sum_le_sum lower
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one] at cmp
  have := weighted_ceiling geo h
  unfold t
  omega

end
end FourColor.Augment.Local.Straight.Surround
