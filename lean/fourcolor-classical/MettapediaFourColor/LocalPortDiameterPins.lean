import MettapediaFourColor.LocalPortDiameterRows

/-!
# Testing a proposed bond by odd closed walks
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

/-- Three sources of required inequalities. The pins are edges of the
test graph and need not be edges of the embedded graph. -/
def testGraph (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (u : W → F2) (t : Pins) : SimpleGraph W where
  Adj x y := (chains H p (ink 3)).Adj x y ∨ H.Adj x y ∧ u x ≠ u y ∨
    x ≠ y ∧ ∃ k l, z k = x ∧ z l = y ∧ t k ≠ t l
  symm := by
    constructor
    rintro x y (e|⟨g,n⟩|⟨n,k,l,a,b,m⟩)
    · exact .inl e.symm
    · exact .inr (.inl ⟨g.symm,n.symm⟩)
    exact .inr (.inr ⟨n.symm,l,k,b,a,m.symm⟩)
  loopless := by
    constructor
    rintro x (e|⟨_,m⟩|⟨m,_⟩)
    · exact e.ne rfl
    · exact m rfl
    exact m rfl

def Clear (G : SimpleGraph W) := ∀ v, ∀ w : G.Walk v v, w.length % 2 ≠ 1

theorem clear_iff (G : SimpleGraph W) :
    Clear G ↔ ∃ c : W → F2, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  let f := fun _ : W => (0 : F2)
  have h : graph G f = G := by
    ext x y
    exact ⟨fun g => g.1,fun e => ⟨e,rfl⟩⟩
  have good := viable_iff (H := G) (b := f)
  rw [h] at good
  rw [← good]
  constructor
  · intro test
    by_contra fail
    obtain ⟨i,w,no⟩ := odd_walk fail
    rw [← h] at test
    exact test i w no
  rintro ok
  rw [← h]
  intro v t odd
  obtain ⟨_,_,diff⟩ := must_use t odd ok
  exact diff rfl

variable {u : W → F2} {t : Pins}

theorem pinned (sep : Moment.Chamber.Layer.Batch.Separates H p (ink 3) u) {b : W → F2}
    (cut : respects H u b) : Clear (testGraph H p z b (u ∘ z)) := by
  apply (clear_iff _).mpr
  refine ⟨u,?_⟩
  rintro x y (e|⟨h,n⟩|⟨_,k,l,rfl,rfl,n⟩)
  · exact sep e
  · exact fun eq => n (cut h eq)
  exact n

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
