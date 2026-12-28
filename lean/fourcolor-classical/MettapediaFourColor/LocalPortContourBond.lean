import MettapediaFourColor.LocalPortContourPins

/-!
# A failed bond always has a one or two request certificate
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
variable {u : W → F2} {t : Pins}

def Collision (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (u : W → F2) (t : Pins) :=
  Blocked H p (ink 3) (ink 1) (orders H z u t)

theorem clear_orders (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (inj : Function.Injective z) (sep : t 1 ≠ t 2) :
    Clear (testGraph H p z u t) ↔
      ∃ c, Batch.Separates H p (ink 3) c ∧ Meets (orders H z u t) c := by
  rw [clear_iff]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun _ _ e => h (.inl e),?_⟩
    rintro x y a ⟨e,⟨cross,rfl⟩|⟨i,j,rfl,rfl,rfl⟩⟩
    · exact (show ∀ x y : F2, x ≠ y → x+y=1 by decide +kernel) _ _ (h (.inr (.inl ⟨e,cross⟩)))
    exact offset_rim inj h sep i j
  rintro ⟨c,s,f⟩
  refine ⟨c,?_⟩
  rintro x y (e|⟨edge,off⟩|⟨_,i,j,rfl,rfl,diff⟩)
  · exact s e
  · exact (show ∀ x y : F2, x+y=1 → x ≠ y by decide +kernel) _ _ (f ⟨edge,.inl ⟨off,rfl⟩⟩)
  exact (show ∀ x y a b : F2, x+y=a+b → a ≠ b → x ≠ y by decide +kernel)
    _ _ _ _ (rim_read ring f i j) diff

theorem clear_collision (disk : Integrates H)
    (ring : ∀ i, H.Adj (z i) (z (i + 1))) (inj : Function.Injective z)
    (ok : Vertex.Proper H p) (sep : t 1 ≠ t 2) :
    Clear (testGraph H p z u t) ↔ ¬ Collision H p z u t := by
  rw [clear_orders ring inj sep]
  exact Contour.separates_iff disk ok (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ _ _ e => orders_rev e) (fun _ _ _ e => e.1)

theorem odd_iff_collision (disk : Integrates H)
    (ring : ∀ i, H.Adj (z i) (z (i + 1))) (inj : Function.Injective z)
    (ok : Vertex.Proper H p) (sep : t 1 ≠ t 2) :
    (∃ x, ∃ w : (testGraph H p z u t).Walk x x, w.length % 2 = 1) ↔
      Collision H p z u t := by
  have h := not_congr (clear_collision (u := u) disk ring inj ok sep)
  unfold Clear at h
  push Not at h
  exact h

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
