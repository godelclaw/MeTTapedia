import MettapediaFourColor.StraightPolePaidTotal
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# Transport the joint charge across an embedded degree-preserving copy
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

theorem charge_map (x : U) : charge K x ≤ charge G (f x) := by
  classical
  unfold charge
  split
  next h =>
    have u : 8 ≤ G.degree (f x) ∧ ¬Touch G (f x) :=
      ⟨h.1.trans_eq (deg x),fun t => h.2 (touch_pull f inj deg t)⟩
    rw [deg x,ite_eq_left u]
  exact Nat.zero_le _

theorem deficit_map [Fintype W] [Fintype U] :
    deficit K ≤ deficit G := by
  unfold deficit
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => charge_map f inj deg v

end
end FourColor.Augment.Local.Straight.Surround
