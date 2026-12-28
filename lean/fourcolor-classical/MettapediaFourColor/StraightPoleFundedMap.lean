import MettapediaFourColor.StraightPoleAllowanceMap

/-!
# Every saving counts on a connected sphere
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

theorem degree_sum :
    (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
  rw [Directions,Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg


theorem funded_map [Fintype U] (conn : G.Connected) (budget : funded G) :
    funded K := by
  classical
  by_cases empty : LargeFaces K = ∅
  · unfold funded
    rw [empty,Finset.sum_empty]
    omega
  obtain ⟨x,_⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have onto := onto_of_vertex f inj deg conn x
  have total : (LargeFaces K).image f = LargeFaces G := by
    ext a
    obtain ⟨b,rfl⟩ := onto a
    simp [Finset.mem_image,LargeFaces,inj.eq_iff,deg]
  unfold funded at *
  rw [degree_sum,← total,Finset.sum_image (fun _ _ _ _ e => inj e),
      Finset.sum_image (fun _ _ _ _ e => inj e)] at budget
  rw [degree_sum]
  simp only [← deg] at budget
  exact lt_of_le_of_lt (Finset.sum_le_sum fun v _ => allowance_map f inj deg v) budget

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
