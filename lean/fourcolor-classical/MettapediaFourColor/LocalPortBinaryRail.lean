import MettapediaFourColor.LocalPortBinaryCorner
import MettapediaFourColor.LocalPortBinaryArea

/-!
# Choosing any set of two-colour tracks in the same exterior
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Tracks

variable {i j l : W} {s : W → W → F2}

/-- A mark continues from one crossed side to the other at a triangle.
It vanishes on an uncut side. -/
structure Coherent (H : SimpleGraph W) (X : W → F2) (s : W → W → F2) : Prop where
  swap : ∀ i j, s i j = s j i
  off : ∀ ⦃i j⦄, H.Adj i j → X i = X j → s i j = 0
  follows : ∀ ⦃i j l⦄, H.Adj i j → H.Adj j l → H.Adj l i →
    X i = X l → s i j = s j l

private theorem twice : ∀ a : F2, a+a = 0 := by decide +kernel

theorem Coherent.flat (t : Coherent H X s) : Contour.Flat H s := by
  intro i j k e f g
  rcases (show ∀ x y z : F2, x = y ∨ y = z ∨ z = x by decide +kernel)
    (X i) (X j) (X k) with a | b | c
  · rw [t.off e a,t.follows f g e a.symm,twice,zero_add]
  · rw [t.off f b,zero_add,t.follows g e f b.symm,twice]
  · rw [t.off g c,add_zero,t.follows e f g c.symm,twice]

def Realizes (H : SimpleGraph W) (s : W → W → F2) (Y Z : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → s i j = (Y i + Y j) + (Z i + Z j)

theorem Coherent.realize (t : Coherent H X s) (int : Contour.Integrates H)
    (f : Fits H X Y) : ∃ Z, Fits H X Z ∧ Realizes H s Y Z := by
  obtain ⟨v,h⟩ := int s t.swap t.flat
  have keep : ∀ ⦃i j⦄, (graph H X).Adj i j → v i = v j := by
    intro i j e
    exact (show ∀ x y : F2, x+y = 0 → x = y by decide +kernel)
      _ _ ((h e.1).trans (t.off e.1 e.2))
  refine ⟨_,f.shift keep,fun i j e => ?_⟩
  rw [← h e]
  exact (show ∀ a b x y : F2, x+y = (a+b)+(a+x+(b+y)) by decide +kernel) _ _ _ _

theorem Coherent.route [Finite W] (t : Coherent H X s) (int : Contour.Integrates H)
    (ok : Vertex.Proper H p) (a : Has H p X) (f : Fits H X Y) :
    ∃ Z, Vertex.Route H p (pair X Z) ∧ Realizes H s Y Z := by
  obtain ⟨Z,g,r⟩ := t.realize int f
  exact ⟨Z,a.move ok g,r⟩

theorem iff_realizable (int : Contour.Integrates H) (f : Fits H X Y)
    (sym : ∀ i j, s i j = s j i) :
    Coherent H X s ↔ ∃ Z, Fits H X Z ∧ Realizes H s Y Z := by
  refine ⟨fun h => h.realize int f,?_⟩
  rintro ⟨Z,g,r⟩
  refine ⟨sym,?_,?_⟩
  · intro i j e a
    rw [r e]
    exact (show ∀ x y u v : F2, x ≠ y → u ≠ v → x+y+(u+v) = 0 by decide +kernel)
      _ _ _ _ (f e a) (g e a)
  intro i j l e b c a
  rw [r e,r b]
  exact (show ∀ x y z u v w : F2, z ≠ x → w ≠ u →
    x+y+(u+v) = y+z+(v+w) by decide +kernel) _ _ _ _ _ _ (f c a.symm) (g c a.symm)

end Tracks

end
end FourColor.Augment.Local.Port.Vertex.Binary
