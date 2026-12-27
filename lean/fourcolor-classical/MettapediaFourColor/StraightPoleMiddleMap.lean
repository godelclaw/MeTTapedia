import MettapediaFourColor.StraightPoleMiddleSupply
import MettapediaFourColor.StraightPoleNarrowMap

/-!
# Transport of the metric and starting field conditions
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

theorem middle_map (h : OpenRims G) : OpenRims K := by
  intro v d
  obtain ⟨dist,clear⟩ := h (f v) (d.trans_eq (deg _))
  refine ⟨distance_map f inj deg (r := 3) dist,?_⟩
  rintro a b t s ⟨p,q,u,l,vp,pq,dp,dq,au,up,uq,bl,lp,lq⟩
  apply inj
  exact clear _ _ (partner_map f inj (fun z => (deg z).le) t)
    (partner_map f inj (fun z => (deg z).le) s)
    ⟨_,_,_,_,f.map_adj vp,f.map_adj pq,(deg p).symm.trans_le dp,
      (deg q).symm.trans_le dq,f.map_adj au,f.map_adj up,f.map_adj uq,
      f.map_adj bl,f.map_adj lp,f.map_adj lq⟩

theorem crowd_map (clear : ¬CrowdedHigh G) : ¬CrowdedHigh K := by
  classical
  rintro ⟨X,m,t⟩
  apply clear
  refine ⟨X.image f,m.image f,?_⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,⟨i,j,e,r,s⟩,a,b,ne,k,l⟩ := t v hv
  have shared {u} (u' : Shared K X v u) : Shared G (X.image f) (f v) (f u) := by
    obtain ⟨vu,y,my,yn,uy⟩ := u'
    exact ⟨f.map_adj vu,_,Finset.mem_image_of_mem f my,fun h => yn (inj h),f.map_adj uy⟩
  have close {u} (u' : CloseTo K X v u) : CloseTo G (X.image f) (f v) (f u) := by
    refine ⟨Finset.mem_image_of_mem f u'.1,fun h => u'.2.1 (inj h),?_⟩
    rcases u'.2.2 with z|⟨w,z,g⟩
    · exact .inl (f.map_adj z)
    exact .inr ⟨_,f.map_adj z,f.map_adj g⟩
  exact ⟨d.trans_eq (deg _),⟨_,_,fun h => e (inj h),shared r,shared s⟩,
    _,_,fun h => ne (inj h),close k,close l⟩

end
end FourColor.Augment.Local.Straight.Surround
