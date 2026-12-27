import MettapediaFourColor.StraightPoleQuarter
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# Transport the quarter bound across an embedded degree-preserving copy
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

theorem quarter_at_map (x : U) : quarterAt K x ≤ quarterAt G (f x) := by
  classical
  have sub : (rim_fives K x).image f ⊆ rim_fives G (f x) := by
    intro y m
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,d⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (f.map_adj ((K.mem_neighborFinset _ _).mp i)),(deg z).symm.trans d⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at k
  unfold quarterAt
  split
  · exact Nat.zero_le _
  next h =>
    split
    next t =>
      exact (h ⟨(deg x).trans t.1,by
        rintro ⟨z,e,d⟩
        exact t.2 ⟨_,f.map_adj e,d.trans_eq (deg z)⟩⟩).elim
    rw [deg x]
    omega

theorem quarter_map [Fintype W] [Fintype U] :
    quarters K ≤ quarters G := by
  unfold quarters
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => quarter_at_map f inj deg v

end
end FourColor.Augment.Local.Straight.Surround
