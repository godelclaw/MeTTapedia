import MettapediaFourColor.StraightPoleLossRim

/-!
# A degree test that can be pulled back along a degree-preserving embedding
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

def room (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ v ∈ LargeFaces G, (20 - G.degree v)

theorem room_lt (small : room G < 40) :
    20 * (LargeFaces G).card < (Directions G).card + 40 := by
  have b := Finset.sum_le_sum (s := LargeFaces G)
    (f := fun _ => 20) (g := fun z => G.degree z + (20 - G.degree z)) (by
      intro i _
      omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at b
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  unfold room at small
  omega

theorem three_room (few : (LargeFaces G).card ≤ 3) : room G < 40 := by
  have b := Finset.sum_le_sum (s := LargeFaces G) (f := fun z => 20 - G.degree z)
    (g := fun _ => 13) (by
      intro z m
      have := (Finset.mem_filter.mp m).2
      omega)
  rw [Finset.sum_const,smul_eq_mul] at b
  unfold room
  omega

theorem room_map {U : Type} [Fintype U] {K : SimpleGraph U} [K.LocallyFinite]
    (f : K →g G) (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a)) :
    room K ≤ room G := by
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  unfold room
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact le_of_eq (Finset.sum_congr rfl fun x _ => congrArg (20 - ·) (deg x))

end
end FourColor.Augment.Local.Straight.Surround
