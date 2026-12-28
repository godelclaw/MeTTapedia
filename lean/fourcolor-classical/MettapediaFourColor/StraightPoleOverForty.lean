import MettapediaFourColor.StraightPoleExtremalRim

/-!
# The transfers rule out simultaneous equality at every large vertex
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

variable (h : Guards R)
include geo h

theorem positive_forty (high : 7 ≤ G.degree a) (eq : saved G a = 40) :
    0 < proceeds G a := by
  by_contra! low
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  have num := (fail_alternates geo h high eq low d rfl deg).1
  by_cases seven : G.degree a = 7
  · exact open_seven geo h high eq low seven
  exact open_eight geo h high eq low (by omega) (fun u => by have := large_iff.mpr u; omega)

theorem exceeds_forty :
    ∃ a ∈ LargeFaces G, 41 ≤ saved G a := by
  by_contra! low
  have bill := save_budget geo h.cov h.balance
  obtain ⟨v,m⟩ := Finset.card_pos.mp (show 0 < (LargeFaces G).card by omega)
  have pay (a) (ha : a ∈ LargeFaces G) : 0 < proceeds G a := by
    have big : 7 ≤ G.degree a := (Finset.mem_filter.mp ha).2
    exact positive_forty geo h big (le_antisymm (Nat.le_of_lt_succ (low a ha))
      (forty_point geo h big))
  have pos : 0 < ∑ i, proceeds G i := by
    refine Finset.sum_pos' ?_ ⟨v,Finset.mem_univ _,pay v m⟩
    intro i _
    by_cases large : 7 ≤ G.degree i
    · exact (pay i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩)).le
    exact low_proceeds geo h (by omega)
  exact (proceeds_zero G).not_gt pos

theorem seven_or_more : 7 ≤ (LargeFaces G).card := by
  by_contra! few
  obtain ⟨a,m,large⟩ := exceeds_forty geo h
  have e := (six_tight geo h (by omega) a (Finset.mem_filter.mp m).2).1
  omega

end
end FourColor.Augment.Local.Straight.Surround
