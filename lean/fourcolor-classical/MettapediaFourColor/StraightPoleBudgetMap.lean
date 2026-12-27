import MettapediaFourColor.StraightPoleMap
import MettapediaFourColor.StraightPoleBudget

/-!
# Transport closed sets and the branching budget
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

theorem forest_map (h : Acyclic G) : Acyclic K := by
  classical
  intro X t
  apply h (X.image f)
  refine ⟨t.1.image _,?_⟩
  intro y m
  obtain ⟨x,n,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨d,a,b,u,v,ne,i,j⟩ := t.2 x n
  exact ⟨d.trans_eq (deg x),_,_,partner_map f inj (fun z => (deg z).le) u,
    partner_map f inj (fun z => (deg z).le) v,fun e => ne (inj e),
    Finset.mem_image_of_mem f i,Finset.mem_image_of_mem f j⟩

theorem budget_map [Fintype W] [Fintype U] : budget K ≤ budget G := by
  classical
  have sub : (branches K).image f ⊆ branches G := by
    intro y m
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨d,a,b,u,v,ne⟩ := mem_branches.mp h
    exact mem_branches.mpr ⟨d.trans_eq (deg x),_,_,partner_map f inj (fun z => (deg z).le) u,
      partner_map f inj (fun z => (deg z).le) v,fun e => ne (inj e)⟩
  calc
    budget K = ∑ v ∈ (branches K).image f, capacity (G.degree v) := by
      rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
      exact Finset.sum_congr rfl fun v _ => congrArg capacity (deg v)
    _ ≤ budget G := Finset.sum_le_sum_of_subset sub

end
end FourColor.Augment.Local.Straight.Surround
