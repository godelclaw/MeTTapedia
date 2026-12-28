import MettapediaFourColor.StraightPoleDoubleMiddles

/-!
# Transferring the end tests through a degree-preserving graph map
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
theorem map_interior {a p : U} (inside : interiorAt K a p) :
    interiorAt G (f a) (f p) := by
  obtain ⟨x,y,n,ax,ay,px,py,dx,dy⟩ := inside
  exact ⟨_,_,fun e => n (inj e),f.map_adj ax,f.map_adj ay,f.map_adj px,f.map_adj py,
    (deg x).symm.trans dx,(deg y).symm.trans dy⟩

omit [Fintype W] in
theorem map_buried {p : U} (both : buried K p) : buried G (f p) := by
  obtain ⟨a,b,n,ap,bp,da,db,u,v⟩ := both
  exact ⟨_,_,fun e => n (inj e),f.map_adj ap,f.map_adj bp,da.trans_eq (deg a),
    db.trans_eq (deg b),map_interior f inj deg u,map_interior f inj deg v⟩

omit [Fintype W] in
theorem end_limit_map (x : U) : endLimit K x ≤ endLimit G (f x) := by
  have move : ¬Touch G (f x) → ¬Touch K x :=
    fun m ⟨z,e,h⟩ => m ⟨_,f.map_adj e,h.trans_eq (deg z)⟩
  have safe : shortPole G (f x) ∨ quietRim G (f x) → shortPole K x ∨ quietRim K x := by
    rintro (s|s)
    · exact .inl ⟨(deg x).trans_le s.1,move s.2⟩
    exact .inr ⟨move s.1,fun t e q => s.2 _ (f.map_adj e) (map_contested f inj deg q)⟩
  unfold endLimit
  rw [deg]
  split_ifs <;> first | omega | exact absurd (safe (by assumption)) (by assumption)

omit [Fintype W] in
theorem pull_twin (onto : Function.Surjective f) {p : U} (twin : twinEnd G (f p)) :
    twinEnd K p := by
  classical
  have back {s t : U} (h : G.Adj (f s) (f t)) : K.Adj s t := by
    have m := (G.mem_neighborFinset _ _).mpr h
    rw [← map_neighbours f inj deg s] at m
    obtain ⟨z,mem,eq⟩ := Finset.mem_image.mp m
    exact inj eq ▸ (K.mem_neighborFinset _ _).mp mem
  have small {s : U} (low : shortPole K s) : shortPole G (f s) := by
    refine ⟨(deg s).symm.trans_le low.1,?_⟩
    rintro ⟨v,e,h⟩
    obtain ⟨w,rfl⟩ := onto v
    exact low.2 ⟨_,back e,h.trans_eq (deg w).symm⟩
  obtain ⟨a,b,n,ap,bp,ha,hb,sa,sb,va,vb⟩ := twin
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  exact ⟨_,_,fun e => n (congrArg f e),back ap,back bp,ha.trans_eq (deg a).symm,
    hb.trans_eq (deg b).symm,fun m => sa (small m),fun m => sb (small m),
    fun m => va (map_interior f inj deg m),fun m => vb (map_interior f inj deg m)⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
