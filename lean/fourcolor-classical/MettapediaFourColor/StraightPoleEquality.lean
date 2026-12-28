import MettapediaFourColor.StraightPoleWeighted
import MettapediaFourColor.StraightPoleOctagons
import MettapediaFourColor.StraightPoleNonagons
import MettapediaFourColor.StraightPoleStagger

/-!
# Eight large vertices force equality at all of them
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

variable (h : Guards R) (noTurn : ¬SoleTurn G)

include geo h noTurn

theorem cheap_staggered (high : 7 ≤ G.degree a) (cheap : valueAt G a < 226) :
    225 ≤ valueAt G a ∧ Staggered R a := by
  have size := value_degree geo h high
  by_cases seven : G.degree a = 7
  · exact seven_tight geo h high cheap noTurn seven
  by_cases eight : G.degree a = 8
  · exact (eight_marked geo h high cheap eight (mt joint_iff.mpr (by omega))).elim
  exact (nine_alone geo h high cheap (by omega) (mt large_iff.mpr (by omega))).elim

theorem sharp_floor (high : 7 ≤ G.degree a) : 225 ≤ valueAt G a := by
  by_cases cheap : valueAt G a < 226
  · exact (cheap_staggered geo h noTurn high cheap).1
  omega

theorem all_staggered (few : (LargeFaces G).card ≤ 8) (high : 7 ≤ G.degree a) :
    Staggered R a := by
  have cmp : ∀ v ∈ LargeFaces G, (225 : ℤ) ≤ valueAt G v :=
    fun v m => sharp_floor geo h noTurn (Finset.mem_filter.mp m).2
  have eq : (∑ _a ∈ LargeFaces G, (225 : ℤ)) = ∑ a ∈ LargeFaces G, valueAt G a := by
    have total := Finset.sum_le_sum cmp
    have := weighted_ceiling geo h
    simp only [Finset.sum_const,nsmul_eq_mul] at *
    omega
  have tight := (Finset.sum_eq_sum_iff_of_le cmp).mp eq a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩)
  exact (cheap_staggered geo h noTurn high (by omega)).2

end
end FourColor.Augment.Local.Straight.Surround
