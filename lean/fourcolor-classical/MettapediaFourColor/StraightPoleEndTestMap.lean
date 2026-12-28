import MettapediaFourColor.StraightPoleEndTest

/-!
# Transporting the two classes of exceptions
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
theorem map_doubleRun {p : U} (s : doubleRun K p) : doubleRun G (f p) := by
  classical
  obtain ⟨count,a,b,x,ne,ea,eb,ha,hb,u,v,ax,bx,px,dx,l⟩ := s
  refine ⟨?_,_,_,_,fun e => ne (inj e),f.map_adj ea,f.map_adj eb,
    ha.trans_eq (deg a),hb.trans_eq (deg b),map_interior f inj deg u,map_interior f inj deg v,
    f.map_adj ax,f.map_adj bx,f.map_adj px,(deg x).symm.trans dx,map_interior f inj deg l⟩
  unfold rim_fives at *
  rw [← map_neighbours f inj deg p,Finset.filter_image]
  simp only [← deg,Finset.card_image_of_injective _ inj]
  exact count

theorem end_test_map [Fintype U] (size : endTest G) : endTest K := by
  classical
  have one : (longBranches K).card ≤ (longBranches G).card := by
    rw [← Finset.card_image_of_injective _ inj]
    apply Finset.card_le_card
    intro w m
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨five,hit⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨by simpa [Fives,← deg] using five,map_doubleRun f inj deg hit⟩
  have two : (roughRims K).card ≤ (roughRims G).card := by
    rw [← Finset.card_image_of_injective _ inj]
    apply Finset.card_le_card
    intro w m
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨high,low,hit⟩ := Finset.mem_filter.mp ma
    refine Finset.mem_filter.mpr ⟨by simpa [LargeFaces,← deg] using high,by rwa [← deg],?_⟩
    rcases hit with ⟨z,e,h⟩|⟨tall,t,e,s⟩
    · exact .inl ⟨_,f.map_adj e,h.trans_eq (deg z)⟩
    exact .inr ⟨tall.trans_eq (deg a),_,f.map_adj e,map_contested f inj deg s⟩
  unfold endTest at *
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
