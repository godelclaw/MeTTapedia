import MettapediaFourColor.StraightPoleMap
import MettapediaFourColor.StraightPoleNarrow

/-!
# Distances pull back along an injective degree-preserving homomorphism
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

theorem distance_map {a : U} {r : ℕ} (h : FanDistance G (f a) r) :
    FanDistance K a r := by
  rintro b c u v ⟨t,l⟩
  apply inj
  exact h _ _ (partner_map f inj (fun z => (deg z).le) u)
    (partner_map f inj (fun z => (deg z).le) v) ⟨t.map f,by simpa using l⟩

theorem separated_map {r : ℕ} (h : Separated G r) : Separated K r :=
  fun a d => distance_map f inj deg (h _ (d.trans_eq (deg a)))

theorem narrow_map [Fintype W] [Fintype U] : narrowCost K ≤ narrowCost G := by
  classical
  have sub : (narrowFaces K).image f ⊆ narrowFaces G := by
    intro y m
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨d,u⟩ := mem_narrow.mp h
    exact mem_narrow.mpr ⟨d.trans_eq (deg x),fun h => u (distance_map f inj deg h)⟩
  calc
    narrowCost K = ∑ v ∈ (narrowFaces K).image f, capacity (G.degree v) := by
      rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
      exact Finset.sum_congr rfl fun v _ => congrArg capacity (deg v)
    _ ≤ narrowCost G := Finset.sum_le_sum_of_subset sub

end
end FourColor.Augment.Local.Straight.Surround
