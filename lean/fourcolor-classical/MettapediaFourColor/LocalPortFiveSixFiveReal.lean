import MettapediaFourColor.LocalPortFiveSixFiveSimple

/-!
# Erasure and the reflected chart

Read the same graph from either end. The inner vertices
change names. The exterior graph and the predicate on actual
colourings stay fixed.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 9 → W} {f : Fin 4 → W} {v u : W}

attribute [local instance] decEdge

def revF : Fin 4 → Fin 4 := ![0,3,2,1]
def revZ (i : Fin 9) := 4 - i
def revS : S → S := Sum.map revZ revF

theorem rev_link (i j : S) : patch.edge (revS i) (revS j) ↔ patch.edge i j := by
  decide +revert +kernel

theorem rename (i : S) :
    paste (z ∘ revZ) (f ∘ revF) i = paste z f (revS i) := by cases i <;> rfl

theorem reflected {H : SimpleGraph W} (real : Real patch H G z f) :
    Real patch H G (z ∘ revZ) (f ∘ revF) where
  unique := real.unique.comp fun i j h => by
    have invol : ∀ i, revF (revF i) = i := by decide +kernel
    rw [← invol i, ← invol j, h]
  away i j := real.away _ _
  free _ _ h i := real.free h _
  adj x y := by
    rw [real.adj]
    apply or_congr_right'
    intro _
    constructor
    · rintro ⟨i,j,e,rfl,rfl⟩
      have invol : ∀ i, revS (revS i) = i := by decide +kernel
      exact ⟨_,_,(rev_link i j).mpr e,by rw [rename,invol],by rw [rename,invol]⟩
    · rintro ⟨i,j,e,rfl,rfl⟩
      exact ⟨_,_,(rev_link i j).mpr e,(rename i).symm,(rename j).symm⟩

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

end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
