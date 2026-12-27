import MettapediaFourColor.StraightPoleShort
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# Transport of the short-face cost
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

theorem due_map (x : U) : due K x ≤ due G (f x) := by
  classical
  have sub : (rim_fives K x).image f ⊆ rim_fives G (f x) := by
    intro y m
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,d⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (f.map_adj ((K.mem_neighborFinset _ _).mp i)),(deg z).symm.trans d⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at k
  unfold due
  rw [deg x]
  omega

theorem short_map [Fintype W] [Fintype U] : shortCost K ≤ shortCost G := by
  classical
  have sub : (narrowFaces K).image f ⊆ narrowFaces G := by
    intro y m
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨d,u⟩ := mem_narrow.mp h
    exact mem_narrow.mpr ⟨d.trans_eq (deg x),fun h => u (distance_map f inj deg h)⟩
  calc
    shortCost K ≤ ∑ v ∈ (narrowFaces K).image f, due G v := by
      rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
      exact Finset.sum_le_sum fun v _ => due_map f inj deg v
    _ ≤ shortCost G := Finset.sum_le_sum_of_subset sub

end
end FourColor.Augment.Local.Straight.Surround
