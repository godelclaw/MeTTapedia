import MettapediaFourColor.StraightPoleEulerDeficit
import MettapediaFourColor.StraightPoleLoadMap

/-!
# Moving the exposure test through the sphere projection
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

def total (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, exposed G a

theorem protected_sum
    (safe : ∀ a, 7 ≤ G.degree a → (G.degree a ≤ 8 ∧ ¬Touch G a) ∨
      (rim_fives G a).card + 7 ≤ G.degree a) : total G = 0 := by
  apply Finset.sum_eq_zero
  intro a m
  unfold exposed
  rcases safe a (Finset.mem_filter.mp m).2 with small|s
  · rw [ite_eq_left small]
  split <;> omega

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

omit [Fintype W] in
theorem exposed_map (x : U) : exposed K x ≤ exposed G (f x) := by
  classical
  have sub : (rim_fives K x).image f ⊆ rim_fives G (f x) := by
    intro y m
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,d⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (f.map_adj ((K.mem_neighborFinset _ _).mp i)),(deg z).symm.trans d⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at k
  unfold exposed
  split
  · exact Nat.zero_le _
  rename_i off
  have no : ¬(G.degree (f x) ≤ 8 ∧ ¬Touch G (f x)) := by
    rintro ⟨d,t⟩
    exact off ⟨(deg x).trans_le d,fun ⟨z,e,h⟩ => t ⟨_,f.map_adj e,h.trans_eq (deg z)⟩⟩
  rw [ite_eq_right no,deg x]
  omega

theorem total_map [Fintype U] : total K ≤ total G := by
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  unfold total
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => exposed_map f inj deg v

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
