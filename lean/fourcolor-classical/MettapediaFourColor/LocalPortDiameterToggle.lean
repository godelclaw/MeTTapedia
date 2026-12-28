import MettapediaFourColor.LocalPortDiameterReverse

/-!
# Reversible motions of the full exterior fields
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

def Home (H : SimpleGraph W) (z : Fin 6 → W) (p q : W → Ink) :=
  Vertex.Route H p q ∧ q ∘ z = w0

def motion (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  if Axis H z q then play H z q six.reverse else play H z q six

/-- All six seeds and all differences are fixed once the direction
of travel has been chosen. Reversing restores even remote colours. -/
theorem toggle (s : Arena H z p) (e : Home H z p q) :
    Home H z p (motion H z q) ∧
    (Axis H z (motion H z q) ↔ ¬Axis H z q) ∧ motion H z (motion H z q) = q := by
  have hp := route_proper s.proper e.1
  by_cases k : Axis H z q
  · obtain ⟨h,r,n⟩ := reverse_travel s e.1 e.2 k
    unfold motion
    rw [ite_eq_left k,ite_eq_right n]
    exact ⟨⟨h,r⟩,iff_of_false n (not_not.mpr k),
      by simpa only [List.reverse_reverse] using unplay hp z six.reverse⟩
  obtain ⟨h,r,n⟩ := travel s e.1 e.2 k
  unfold motion
  rw [ite_eq_right k,ite_eq_left n]
  exact ⟨⟨h,r⟩,iff_of_true n k,unplay hp z six⟩

/-- Conjugate a motion by a change of coordinates on the fields. -/
structure Toggle {X : Type} (P A : X → Prop) (f : X → X) : Prop where
  act : ∀ q, P q → P (f q) ∧ (A (f q) ↔ ¬ A q) ∧ f (f q) = q

theorem main_axis (s : Arena H z p) :
    Toggle (Home H z p) (Axis H z) (motion H z) := ⟨fun _ h => toggle s h⟩

theorem Toggle.pull {X : Type} {P Q A B : X → Prop} {f : X → X}
    (m : Toggle Q B f) (g h : X → X) (left : Function.LeftInverse h g)
    (right : Function.RightInverse h g) (src : ∀ x, P x → Q (g x))
    (dst : ∀ x, Q x → P (h x)) (e : ∀ x, B (g x) ↔ A x) :
    Toggle P A (h ∘ f ∘ g) := by
  constructor
  intro x b
  obtain ⟨c,d,t⟩ := m.act _ (src x b)
  refine ⟨dst _ c,?_,?_⟩
  · rw [← e, Function.comp_apply, Function.comp_apply,right _,d,e]
  simp only [Function.comp_apply,right _,t,left _]

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
