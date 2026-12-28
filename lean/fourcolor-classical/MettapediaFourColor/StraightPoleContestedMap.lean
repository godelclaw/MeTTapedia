import MettapediaFourColor.StraightPoleSubsetBound

/-!
# Transport the location of contested hexagons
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
theorem map_bare {p : U} (hp : BareFive K p) : BareFive G (f p) := by
  classical
  refine ⟨(deg p).symm.trans hp.1,?_⟩
  rintro ⟨y,e,tall⟩
  have m := (G.mem_neighborFinset _ _).mpr e
  rw [← map_neighbours f inj deg p] at m
  obtain ⟨x,v,rfl⟩ := Finset.mem_image.mp m
  exact hp.2 ⟨_,(K.mem_neighborFinset _ _).mp v,tall.trans_eq (deg x).symm⟩

omit [Fintype W] in
theorem map_contested {a t : U} (c : contested K a t) : contested G (f a) (f t) := by
  obtain ⟨⟨d,⟨x,y,n,tx,hx,ty,hy⟩,w,aw,tw,dw⟩,trouble⟩ := c
  refine ⟨⟨(deg t).symm.trans d,
    ⟨_,_,fun eq => n (inj eq),f.map_adj tx,hx.trans_eq (deg x),f.map_adj ty,hy.trans_eq (deg y)⟩,
    _,f.map_adj aw,f.map_adj tw,(deg w).symm.trans dw⟩,?_⟩
  rcases trouble with ⟨l,r,al,ar,tl,tr,ne,dl,dr⟩|⟨p,hp,e⟩
  · exact .inl ⟨_,_,f.map_adj al,f.map_adj ar,f.map_adj tl,f.map_adj tr,
      fun eq => ne (inj eq),(deg l).symm.trans dl,(deg r).symm.trans dr⟩
  refine .inr ⟨_,map_bare f inj deg hp,?_⟩
  rcases e with e|⟨b,ab,tb,bp⟩
  · exact .inl (f.map_adj e)
  exact .inr ⟨_,f.map_adj ab,f.map_adj tb,f.map_adj bp⟩

omit [Fintype W] in
theorem clear_pull {a : U} (clear : clearRim G (f a)) : clearRim K a := by
  refine ⟨fun ⟨x,e,h⟩ => clear.1 ⟨_,f.map_adj e,h.trans_eq (deg x)⟩,?_,
    fun _ e c => clear.2.2 _ (f.map_adj e) (map_contested f inj deg c)⟩
  rintro ⟨x,y,z,w,ax,ay,az,aw,xy,yz,zw,xz,yw,dx,dy,dz,dw⟩
  exact clear.2.1 ⟨_,_,_,_,f.map_adj ax,f.map_adj ay,f.map_adj az,f.map_adj aw,
    f.map_adj xy,f.map_adj yz,f.map_adj zw,fun eq => xz (inj eq),fun eq => yw (inj eq),
    (deg x).symm.trans dx,(deg y).symm.trans dy,(deg z).symm.trans dz,(deg w).symm.trans dw⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
