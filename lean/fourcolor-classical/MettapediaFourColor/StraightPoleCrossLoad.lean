import MettapediaFourColor.StraightPoleCrossPair
import MettapediaFourColor.StraightPoleLoadMap

/-!
# Count only pentagons whose two hexagons reach a common site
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

attribute [local instance] Classical.propDecidable

def crossed (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (holes G).filter (CrossPair G)

def crossLoad (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (crossed G).card + ∑ v ∈ LargeFaces G, loadAt G v

theorem SeparateStars.clear (s : SeparateStars G) : ¬CrowdedHigh G := by
  rintro ⟨X,⟨a,m⟩,h⟩
  obtain ⟨_,_,_,⟨e,b,n,ne,t⟩,_⟩ := (h a m).2.1
  exact ne (s (h b n).1 (h a m).1 t e.symm)

theorem SeparateStars.empty [Fintype W] (s : SeparateStars G) : crossed G = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  exact fun _ t => s.no_cross (Finset.mem_filter.mp t).2

theorem cross_load_eq [Fintype W] (geo : WheelGeometricDomain.Data R)
    (cov : Covered G) (free : NoTriangle G) : remaining G = crossLoad G := by
  have eq : crossed G = holes G := by
    refine Finset.filter_true_of_mem ?_
    intro p m
    obtain ⟨k,t⟩ := Finset.mem_filter.mp m
    exact cross_pair geo cov free (Finset.mem_filter.mp k).2 t
  rw [remaining,crossLoad,eq]

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

theorem cross_map {p : U} (h : CrossPair K p) : CrossPair G (f p) := by
  obtain ⟨z,t,y,a,b,pz,pt,zt,dz,dt,zy,ty,off,za,tb,ya,yb,ha,hb,ab⟩ := h
  exact ⟨f z,f t,f y,f a,f b,f.map_adj pz,f.map_adj pt,f.map_adj zt,(deg z).symm.trans dz,
    (deg t).symm.trans dt,f.map_adj zy,f.map_adj ty,inj.ne off,f.map_adj za,
    f.map_adj tb,f.map_adj ya,f.map_adj yb,ha.trans_eq (deg a),hb.trans_eq (deg b),inj.ne ab⟩

theorem cross_load_map [Fintype W] [Fintype U] : crossLoad K ≤ crossLoad G := by
  classical
  have sub : (crossed K).image f ⊆ crossed G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,h⟩ := Finset.mem_filter.mp m
    obtain ⟨u,t⟩ := Finset.mem_filter.mp k
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(deg y).symm.trans (Finset.mem_filter.mp u).2⟩,
      fun p => t (touch_pull f inj deg p)⟩,cross_map f inj deg h⟩
  have lhs := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at lhs
  exact Nat.add_le_add lhs (load_sum_map f inj deg)

end
end FourColor.Augment.Local.Straight.Surround
