import MettapediaFourColor.StraightPoleRemaining
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# No unrecorded large neighbour under a degree-preserving inclusion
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

theorem touch_pull {v : U} (h : Touch G (f v)) : Touch K v := by
  classical
  have eq : (K.neighborFinset v).image f = G.neighborFinset (f v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a m
      obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp m
      exact (G.mem_neighborFinset _ _).mpr (f.map_adj ((K.mem_neighborFinset _ _).mp t))
    rw [Finset.card_image_of_injective _ inj,card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree,deg v]
  obtain ⟨x,e,d⟩ := h
  have m := (G.mem_neighborFinset _ _).mpr e
  rw [← eq] at m
  obtain ⟨u,i,rfl⟩ := Finset.mem_image.mp m
  exact ⟨u,(K.mem_neighborFinset _ _).mp i,d.trans_eq (deg u).symm⟩

theorem unpaid_map {v : U} (h : Unpaid K v) : Unpaid G (f v) := by
  obtain ⟨d,l,free,p,y,q,vp,vy,vq,yp,yq,n,dp,dy,dq⟩ := h
  exact ⟨d.trans_eq (deg _),(deg _).symm.trans_le l,
    fun t => free (touch_pull f inj deg t),_,_,_,f.map_adj vp,f.map_adj vy,
    f.map_adj vq,f.map_adj yp,f.map_adj yq,fun e => n (inj e),
    (deg _).symm.trans dp,(deg _).symm.trans dy,(deg _).symm.trans dq⟩

theorem load_map (x : U) : loadAt K x ≤ loadAt G (f x) := by
  classical
  by_cases a : Unpaid K x
  · have sub : (rim_fives K x).image f ⊆ rim_fives G (f x) := by
      intro y m
      obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨i,d⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (f.map_adj ((K.mem_neighborFinset _ _).mp i)),(deg z).symm.trans d⟩
    have k := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at k
    simp only [loadAt,a,unpaid_map f inj deg a,↓reduceIte,deg x]
    omega
  simp [loadAt,a]

theorem triangle_pull (h : NoTriangle G) : NoTriangle K :=
  fun v d => distance_map f inj deg (r := 3) (h (f v) (d.trans_eq (deg v)))

theorem load_sum_map [Fintype W] [Fintype U] :
    ∑ v ∈ LargeFaces K, loadAt K v ≤ ∑ v ∈ LargeFaces G, loadAt G v := by
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => load_map f inj deg v

theorem remaining_map [Fintype W] [Fintype U] : remaining K ≤ remaining G := by
  classical
  have sub : (holes K).image f ⊆ holes G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(deg y).symm.trans (Finset.mem_filter.mp u).2⟩,
      fun p => t (touch_pull f inj deg p)⟩
  have lhs := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at lhs
  exact Nat.add_le_add lhs (load_sum_map f inj deg)

end
end FourColor.Augment.Local.Straight.Surround
