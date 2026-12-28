import MettapediaFourColor.StraightPoleAllowanceBound
import MettapediaFourColor.StraightPoleTollMap

/-!
# Compare the rim counts under a degree-preserving injection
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
theorem map_neighbours [DecidableEq W] (a : U) :
    (K.neighborFinset a).image f = G.neighborFinset (f a) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x l
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp l
    exact (G.mem_neighborFinset _ _).mpr (f.map_adj ((K.mem_neighborFinset _ _).mp h))
  rw [Finset.card_image_of_injective _ inj,card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree,deg]

omit [Fintype W] in
theorem allowance_map (x : U) : allowance K x ≤ allowance G (f x) := by
  classical
  have cmp : (hinges K x).card ≤ (hinges G (f x)).card := by
    rw [← Finset.card_image_of_injective _ inj]
    apply Finset.card_le_card
    intro w m
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨e,dy,⟨a,b,ne,ya,ha,yb,hb⟩,z,xz,yz,dz⟩ := Finset.mem_filter.mp v
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (f.map_adj ((K.mem_neighborFinset _ _).mp e)),
      (deg y).symm.trans dy,
      ⟨_,_,fun eq => ne (inj eq),f.map_adj ya,ha.trans_eq (deg a),f.map_adj yb,hb.trans_eq (deg b)⟩,
      _,f.map_adj xz,f.map_adj yz,(deg z).symm.trans dz⟩
  have big : (largeRim K x).card = (largeRim G (f x)).card := by
    unfold largeRim
    rw [← map_neighbours f inj deg x,Finset.filter_image]
    simp only [← deg,Finset.card_image_of_injective _ inj]
  have pay := shared_map f inj deg x
  unfold allowance
  rw [deg,big]
  omega

omit [Fintype W] in
theorem onto_of_vertex (conn : G.Connected) (start : U) : Function.Surjective f := by
  classical
  have lift {v w : W} (path : G.Walk v w) : (∃ x, f x = v) → ∃ x, f x = w := by
    induction path with
    | nil => exact id
    | cons adj _ ih =>
      rintro ⟨x,rfl⟩
      apply ih
      have m := (G.mem_neighborFinset _ _).mpr adj
      rw [← map_neighbours f inj deg x] at m
      obtain ⟨y,_,eq⟩ := Finset.mem_image.mp m
      exact ⟨y,eq⟩
  intro v
  obtain ⟨path⟩ := conn.preconnected (f start) v
  exact lift path ⟨start,rfl⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
