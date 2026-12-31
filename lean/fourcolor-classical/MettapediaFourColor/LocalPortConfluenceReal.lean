import MettapediaFourColor.LocalPortConfluenceSimple

/-!
# Erasing the five interior vertices leaves the actual exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 10 → W} {f : Fin 5 → W} {v u : W}

variable [G.LocallyFinite] (r : Rows R z f) (geo : WheelGeometricDomain.Data R)
include r geo

theorem Rows.far (i) : ¬ inner f (z i) := by
  rintro ⟨j,h⟩
  have e := r.injective geo (a₁ := .inr j) (a₂ := .inl i) h
  contradiction

theorem Rows.ext : Function.Injective z := fun i j e =>
  Sum.inl.inj (r.injective geo (a₁ := .inl i) (a₂ := .inl j) e)

theorem Rows.real : Real patch (erase G (inner f)) G z f where
  unique := fun i j e => Sum.inr.inj (r.injective geo (a₁ := .inr i) (a₂ := .inr j) e)
  away i j e := r.far geo j ⟨i,e⟩
  free _ _ h i eq := h.1 ⟨i,eq⟩
  adj a b := by
    constructor
    · intro adj
      by_cases ha : inner f a
      · obtain ⟨i,rfl⟩ := ha
        obtain ⟨t,e,rfl⟩ := (r.adjacent i _).mp adj
        exact .inr ⟨_,_,e,rfl,rfl⟩
      by_cases hb : inner f b
      · obtain ⟨i,rfl⟩ := hb
        obtain ⟨t,e,rfl⟩ := (r.adjacent i _).mp adj.symm
        exact .inr ⟨t,.inr i,Or.symm e,rfl,rfl⟩
      exact .inl ⟨ha,hb,adj⟩
    · rintro (ad|⟨i,j,e,rfl,rfl⟩)
      · exact ad.2.2
      · exact r.link e

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
