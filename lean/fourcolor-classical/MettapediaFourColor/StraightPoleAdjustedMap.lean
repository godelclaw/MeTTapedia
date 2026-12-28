import MettapediaFourColor.StraightPoleAdjusted
import MettapediaFourColor.StraightPoleContestedMap

/-!
# Carry savings and exceptional sites along the same map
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

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

omit [Fintype W] in
theorem adjusted_map (x : U) : adjusted K x ≤ adjusted G (f x) := by
  have prior := allowance_map f inj deg x
  by_cases a : 9 ≤ G.degree (f x) ∧ clearRim G (f x)
  · have b : 9 ≤ K.degree x ∧ clearRim K x :=
      ⟨a.1.trans_eq (deg x).symm,clear_pull f inj deg a.2⟩
    rw [adjusted,adjusted,ite_eq_left a,ite_eq_left b,deg]
    exact min_le_min le_rfl prior
  rw [adjusted,adjusted,ite_eq_right a]
  split <;> omega

theorem enough_map [Fintype U] (conn : G.Connected) (budget : enough G) :
    enough K := by
  classical
  by_cases empty : LargeFaces K = ∅
  · unfold enough
    rw [empty,Finset.sum_empty]
    omega
  obtain ⟨x,_⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have onto := onto_of_vertex f inj deg conn x
  have total : (LargeFaces K).image f = LargeFaces G := by
    ext a
    obtain ⟨b,rfl⟩ := onto a
    simp [Finset.mem_image,LargeFaces,inj.eq_iff,deg]
  unfold enough at *
  rw [degree_sum,← total,Finset.sum_image (fun _ _ _ _ e => inj e),
      Finset.sum_image (fun _ _ _ _ e => inj e)] at budget
  rw [degree_sum]
  simp only [← deg] at budget
  exact lt_of_le_of_lt (Finset.sum_le_sum fun v _ => adjusted_map f inj deg v) budget

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
