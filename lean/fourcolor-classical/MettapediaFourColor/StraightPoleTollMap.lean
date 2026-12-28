import MettapediaFourColor.StraightPoleSharedPayment
import MettapediaFourColor.StraightPoleExposureMap

/-!
# The score for intersections survives projection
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

theorem toll_zero
    (safe : ∀ a, 7 ≤ G.degree a → SoloAt G a ∨ (G.degree a ≤ 8 ∧ ¬Touch G a) ∨
      (rim_fives G a).card + 7 ≤ G.degree a) : toll G = 0 := by
  apply Finset.sum_eq_zero
  intro a m
  unfold shared
  split
  · rfl
  rename_i meet
  unfold exposed
  rcases safe a (Finset.mem_filter.mp m).2 with solo|small|s
  · contradiction
  · rw [ite_eq_left small]
  split <;> omega

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

omit [Fintype W] in
theorem shared_map (x : U) : shared K x ≤ shared G (f x) := by
  unfold shared
  split
  · exact Nat.zero_le _
  rename_i meet
  have relay : ¬SoloAt G (f x) := by
    intro solo
    apply meet
    intro b y hx hb yx yb
    exact inj (solo (hx.trans_eq (deg x)) (hb.trans_eq (deg b)) (f.map_adj yx) (f.map_adj yb))
  rw [ite_eq_right relay]
  exact exposed_map f inj deg x

theorem toll_map [Fintype U] : toll K ≤ toll G := by
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  unfold toll
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => shared_map f inj deg v

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
