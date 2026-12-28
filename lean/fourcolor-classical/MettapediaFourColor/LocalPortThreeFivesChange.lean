import MettapediaFourColor.LocalPortThreeFivesReturn

/-!
# Detect a change without fixing the names of the unused colours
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

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


variable {S : Finset W} {v : W}

/-- Only the equality relation on live vertices matters. -/
def Same (S : Finset W) (p q : W → Ink) :=
  ∀ x ∈ S, ∀ y ∈ S, (p x = p y ↔ q x = q y)

def Short (H : SimpleGraph W) (p q : W → Ink) :=
  Vertex.Step H p q ∨ ∃ u v, Vertex.Step H p u ∧ Vertex.Step H u v ∧ Vertex.Step H v q

theorem Short.route (s : Short H p q) : Vertex.Route H p q := by
  rcases s with h|⟨u,v,h,i,j⟩
  · exact .single h
  exact ((Relation.ReflTransGen.single h).tail i).tail j

structure Rigid (H : SimpleGraph W) (z : Fin 6 → W) (S : Finset W) (p : W → Ink)
    : Prop extends Watch H p z where
  good : Vertex.Proper H p
  rim : ∀ i, z i ∈ S
  ends : ∀ ⦃x y⦄, H.Adj x y → x ∈ S
  fixed : ∀ q, Short H p q → q ∘ z = stripe → Same S p q

theorem hit_rim (h : Rigid H z S p) (e : v ∈ S) (nz : a ≠ 0) (t : Fin 6)
    (pair : p v = stripe t ∨ p v = stripe t + a) :
    ∃ j, (chains H p a).Reachable v (z j) := by
  by_contra! no
  have eq : Vertex.flip H p a v ∘ z = stripe := by
    funext l
    exact (ite_eq_right (no l)).trans (congrFun h.initial l)
  have w := h.fixed _ (.inl ⟨a,nz,v,rfl⟩) eq v e _ (h.rim t)
  rw [Vertex.flip,Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right (no t),
    show p (z t) = stripe t from congrFun h.initial t] at w
  exact (show ∀ x y a : Ink, a ≠ 0 → x = y ∨ x = y + a →
    ¬(x = y ↔ x+a = y) by decide +kernel) _ _ _ nz pair w

theorem hit_tip (h : Rigid H z S p) (e : v ∈ S) (f : Free a)
    (pair : p v = 0 ∨ p v = a) : ∃ i, Tip i ∧ (chains H p a).Reachable (z i) v := by
  obtain ⟨i,walk⟩ := hit_rim h e f.1 0 (by rw [show stripe 0 = 0 from rfl,zero_add]; exact pair)
  have eq := two_colours walk
  rw [show p (z i) = stripe i from congrFun h.initial i] at eq
  exact ⟨i,(show ∀ i x a, Free a → x = 0 ∨ x = a → stripe i = x ∨ stripe i = x+a →
    Tip i by decide +kernel) _ _ _ f pair eq,walk.symm⟩

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
