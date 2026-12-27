import MettapediaFourColor.StraightPoleSixTotal
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# Transport the weighted bound across an embedded degree-preserving copy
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

theorem owing_map (x : U) : owingSix K x ≤ owingSix G (f x) := by
  classical
  have sub : (rim_fives K x).image f ⊆ rim_fives G (f x) := by
    intro y m
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,d⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (f.map_adj ((K.mem_neighborFinset _ _).mp i)),(deg z).symm.trans d⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at k
  unfold owingSix
  split
  next h =>
    have u : 8 ≤ G.degree (f x) ∧ ¬Touch G (f x) :=
      ⟨h.1.trans_eq (deg x),fun t => h.2 (touch_pull f inj deg t)⟩
    rw [deg x]
    simp only [u,not_false_eq_true,and_self,↓reduceIte]
    omega
  exact Nat.zero_le _

theorem debt_map [Fintype W] [Fintype U] :
    debtSix K ≤ debtSix G := by
  unfold debtSix
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => owing_map f inj deg v

end
end FourColor.Augment.Local.Straight.Surround
