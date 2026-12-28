import MettapediaFourColor.StraightPoleEndMap

/-!
# Comparing the two double counts on the spherical projection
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

theorem end_map [Fintype U] (conn : G.Connected) (budget : endBudget G) :
    endBudget K := by
  classical
  by_cases empty : LargeFaces K = ∅
  · have off : doubleMiddles K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p m
      obtain ⟨a,_,_,_,_,ha,_⟩ := (Finset.mem_filter.mp m).2
      have ma : a ∈ LargeFaces K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      simp [empty] at ma
    unfold endBudget
    rw [empty,Finset.sum_empty,off,Finset.card_empty]
    omega
  obtain ⟨x,_⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have onto := onto_of_vertex f inj deg conn x
  have total : (LargeFaces K).image f = LargeFaces G := by
    ext a
    obtain ⟨b,rfl⟩ := onto a
    simp [Finset.mem_image,LargeFaces,inj.eq_iff,deg]
  have middle : (doubleMiddles K).card ≤ (doubleMiddles G).card := by
    rw [← Finset.card_image_of_injective _ inj]
    apply Finset.card_le_card
    intro v m
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨five,hit⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨by simpa [Fives,← deg] using five,map_buried f inj deg hit⟩
  have twins : (doubleEnds G).card ≤ (doubleEnds K).card := by
    rw [← Finset.card_image_of_injective (doubleEnds K) inj]
    apply Finset.card_le_card
    intro v m
    obtain ⟨p,rfl⟩ := onto v
    obtain ⟨five,hit⟩ := Finset.mem_filter.mp m
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨by simpa [Fives,← deg] using five,pull_twin f inj deg onto hit⟩,rfl⟩
  unfold endBudget at *
  rw [degree_sum,← total,Finset.sum_image (fun _ _ _ _ e => inj e),
      Finset.sum_image (fun _ _ _ _ e => inj e)] at budget
  rw [degree_sum]
  simp only [← deg] at budget
  have costs := Finset.sum_le_sum (s := LargeFaces K) fun a _ => end_limit_map f inj deg a
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
