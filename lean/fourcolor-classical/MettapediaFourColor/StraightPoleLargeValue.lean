import MettapediaFourColor.StraightPoleCheapRims

/-!
# A pointwise lower bound with no separation hypothesis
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

variable (h : Guards R) (high : 7 ≤ G.degree a)
include geo h high

theorem value_degree :
    20 * (G.degree a + (largeDegree G a : ℤ)) + 40 ≤ valueAt G a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  refine le_trans (b := 20 * (G.degree a + (largeDegree G a : ℤ)) + posted G a) ?_
    (value_floor geo d num h high)
  have := posted_least geo high
  have := forty_point geo h high
  omega

theorem value_large : 215 ≤ valueAt G a := by
  by_contra! cheap
  have size := value_degree geo h high
  by_cases seven : G.degree a = 7
  · exact seven_marked geo h high cheap seven (mt joint_iff.mpr (by omega))
  exact eight_solo geo h high cheap (by omega) (mt large_iff.mpr (by omega))

end
end FourColor.Augment.Local.Straight.Surround
