import MettapediaFourColor.LocalPortDiameterJunction

/-!
# Two incompatible connection patterns in a single class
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

open Growth

theorem Toggle.balance {X : Type} [Fintype X] {P A : X → Prop} {f : X → X}
    (m : Toggle P A f) :
    (Finset.univ.filter (fun x => P x ∧ A x)).card =
    (Finset.univ.filter (fun x => P x ∧ ¬ A x)).card := by
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨f x,((m.act x x.property.1).1),fun h =>
      (m.act x x.property.1).2.1.mp h x.property.2⟩
    invFun := fun y => ⟨f y,(m.act y y.property.1).1,
      (m.act y y.property.1).2.1.mpr y.property.2⟩
    left_inv := fun x => Subtype.ext (m.act x x.property.1).2.2
    right_inv := fun y => Subtype.ext (m.act y y.property.1).2.2 }

theorem balanced [Fintype W] [DecidableEq W] (s : Arena H z p) (e : Fin 3) :
    (Finset.univ.filter (fun x => Home H z p x ∧ tests H z e x)).card =
    (Finset.univ.filter (fun x => Home H z p x ∧ ¬tests H z e x)).card :=
  (toggles s e).balance

/-- Two journeys with the same initial field. The desired simultaneous
connection and simultaneous separation can require different final fields. -/
def Visits (H : SimpleGraph W) (z : Fin 6 → W) (p q : W → Ink) :=
  Home H z p q ∧
  (∃ n ≤ 2 * Nat.card W + 1, ∃ u, Journey H z q n u ∧ Home H z p u ∧
    Junction H z u) ∧
  (∃ n ≤ 2 * Nat.card W + 1, ∃ v, Journey H z q n v ∧ Home H z p v ∧
    Double (fun i r => ¬tests H z i r) v)

variable [Finite W]

theorem visits (s : Arena H z p) (start : Home H z p q) : Visits H z p q := by
  obtain ⟨n,k,r,t,h,d⟩ := two_links (toggles s) start
  exact ⟨start,⟨n,k,r,t,h,junction s.disk h.2 d⟩,two_links (gaps s) start⟩

theorem from_class (disk : Divides H z) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (hp : Vertex.Proper H p) (h : FullClass H z p) :
    (∃ q, Home H z p q) ∧ ∀ q, Home H z p q → Visits H z p q := by
  have a : Arena H z p :=
    ⟨disk,ring,hp,fun _ e => (h.exact_words _).mp ⟨_,e,rfl⟩⟩
  exact ⟨(h.exact_words w0).mpr (by decide +kernel),fun _ => visits a⟩

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
