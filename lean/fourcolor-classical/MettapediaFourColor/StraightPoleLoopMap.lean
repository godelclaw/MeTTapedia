import MettapediaFourColor.StraightPoleWheelBeyond

/-!
# Carry the degree-eight restriction through a degree-preserving embedding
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

theorem loop_map (clear : ¬EightLoop G) : ¬EightLoop K := by
  classical
  rintro ⟨X,m,t⟩
  apply clear
  refine ⟨X.image f,m.image f,?_⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,a,b,ne,k,l⟩ := t v hv
  have close {u} (u' : CloseTo K X v u) : CloseTo G (X.image f) (f v) (f u) := by
    refine ⟨Finset.mem_image_of_mem f u'.1,fun h => u'.2.1 (inj h),?_⟩
    rcases u'.2.2 with z|⟨w,z,g⟩
    · exact .inl (f.map_adj z)
    exact .inr ⟨_,f.map_adj z,f.map_adj g⟩
  exact ⟨d.trans_eq (deg _),_,_,fun h => ne (inj h),close k,close l⟩

end
end FourColor.Augment.Local.Straight.Surround
