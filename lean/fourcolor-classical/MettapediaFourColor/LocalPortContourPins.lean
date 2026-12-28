import MettapediaFourColor.LocalPortContourWheel
import MettapediaFourColor.LocalPortDiameterArc

/-!
# Encode the whole bond and the prescribed rim using only actual edges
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

open Contour
variable {u : W → F2} {t : Pins} {c : W → F2}

/-- Request a change across the cut and prescribe the rim transitions.
Every request uses an edge of the exterior, even on a rim with chords. -/
def orders (H : SimpleGraph W) (z : Fin 6 → W) (u : W → F2) (t : Pins)
    (x y : W) (a : F2) :=
  H.Adj x y ∧ ((u x ≠ u y ∧ a = 1) ∨ ∃ i j, x = z i ∧ y = z j ∧ a = t i + t j)

theorem orders_rev {x y : W} {a : F2} (e : orders H z u t x y a) : orders H z u t y x a := by
  rcases e with ⟨adj,⟨d,r⟩|⟨i,j,s,h,b⟩⟩
  · exact ⟨adj.symm,.inl ⟨d.symm,r⟩⟩
  exact ⟨adj.symm,.inr ⟨j,i,h,s,b.trans (add_comm _ _)⟩⟩

theorem rim_read (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (f : Meets (orders H z u t) c) (k l) : c (z k) + c (z l) = t k + t l := by
  have one (i) : c (z i) + t i = c (z (i+1)) + t (i+1) :=
    (show ∀ x y a b : F2, x+y=a+b → x+a=y+b by decide +kernel) _ _ _ _
      (f ⟨ring i,.inr ⟨i,i+1,rfl,rfl,rfl⟩⟩)
  have all (r) : c (z 0) + t 0 = c (z r) + t r := by
    have a := one 0
    have b := a.trans (one 1)
    have h := b.trans (one 2)
    have d := h.trans (one 3)
    have e := d.trans (one 4)
    fin_cases r
    · rfl
    · exact a
    · exact b
    · exact h
    · exact d
    · exact e
  exact (show ∀ x y a b : F2, x+a=y+b → x+y=a+b by decide +kernel) _ _ _ _
    ((all k).symm.trans (all l))

theorem offset_rim (inj : Function.Injective z)
    (h : ∀ ⦃x y⦄, (testGraph H p z u t).Adj x y → c x ≠ c y)
    (sep : t 1 ≠ t 2) (k l) : c (z k) + c (z l) = t k + t l := by
  have diff (x y) (d : t x ≠ t y) : c (z x) ≠ c (z y) :=
    h (.inr (.inr ⟨fun e => d (congrArg t (inj e)),x,y,rfl,rfl,d⟩))
  by_cases a : t k = t l
  · obtain ⟨m,ne⟩ : ∃ m, t k ≠ t m := by
      by_cases b : t k = t 1
      · exact ⟨2,b ▸ sep⟩
      exact ⟨1,b⟩
    exact (show ∀ i j x y s : F2, x = y → i ≠ s → j ≠ s → i+j=x+y by decide +kernel)
      _ _ _ _ _ a (diff _ _ ne) (diff _ _ (a ▸ ne))
  exact (show ∀ x y s t : F2, s ≠ t → x ≠ y → x+y=s+t by decide +kernel)
    _ _ _ _ a (diff _ _ a)

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
