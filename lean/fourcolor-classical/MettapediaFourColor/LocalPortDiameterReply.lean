import MettapediaFourColor.LocalPortDiameterBlock

/-!
# Forcing the next switch by the opposite block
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

structure Arena (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) : Prop where
  disk : Divides H z
  ring : ∀ i, H.Adj (z i) (z (i+1))
  proper : Vertex.Proper H p
  read : ∀ q, Vertex.Route H p q → Request (q ∘ z)

abbrev Forces (w : Word 6) (a : Ink) (j l : Fin 6) :=
  a ≠ 0 ∧ TwoBlocks w a j l ∧ ¬Request (change w a j)

abbrev Reply (w v : Word 6) (a : Ink) (i k j l t : Fin 6) :=
  Forces w a j l ∧ Across i j k l t ∧
  (∀ c : Ink, c = w i ∨ c = w i + a → c ≠ w j ∧ c ≠ w j + a) ∧
  TwoBlocks w a i k ∧ ∀ r, change w a i r = v r

variable {w v : Word 6} {t : Fin 6} (s : Arena H z p)
include s

theorem force (path : Vertex.Route H p q) (eq : q ∘ z = w) (h : Forces w a j l) :
    Through H q z a j l := by
  by_contra miss
  have act := s.read _ (path.tail (show Vertex.Step H q (Vertex.flip H q a (z j)) from
    ⟨a,h.1,z j,rfl⟩))
  rw [read_change s.ring eq h.2.1 miss] at act
  exact h.2.2 act

theorem reply (path : Vertex.Route H p q) (eq : q ∘ z = w) (h : Reply w v a i k j l t) :
    Vertex.flip H q a (z i) ∘ z = v := by
  refine (read_change s.ring eq h.2.2.2.1 ?_).trans (funext h.2.2.2.2)
  intro ik
  obtain ⟨x,u,y⟩ := intersect s.disk h.2.1 (K := chains H q a) (L := chains H q a)
    (fun _ _ e => e.1) (fun _ _ e => e.1) ik (force s path eq h.1)
  have m := two_colours u
  have n := two_colours y
  rw [show q (z i) = w i from congrFun eq _] at m
  rw [show q (z j) = w j from congrFun eq _] at n
  exact (h.2.2.1 _ m).2 (n.resolve_left (h.2.2.1 _ m).1)

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
