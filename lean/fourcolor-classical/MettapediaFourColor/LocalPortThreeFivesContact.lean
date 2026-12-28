import MettapediaFourColor.LocalPortThreeFivesJoin

/-!
# Detecting an obligatory edge before either switch

Trace the new path from an unchanged endpoint. At the first
changed vertex its old colour was a and the preceding vertex
has colour b. The prefix still belongs to the old b-component.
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

variable {r x y : W}

def Contact (H : SimpleGraph W) (p : W → Ink) (a b : Ink) (r x : W) :=
  ∃ u v, (chains H p a).Reachable r u ∧ (chains H p b).Reachable x v ∧
    p u = a ∧ p v = b ∧ H.Adj u v

theorem first_contact (zero : p r = 0) (start : p x = 0)
    (diff : a ≠ b) (nz : a ≠ 0) (away : ¬ (chains H p a).Reachable r x)
    (old : ¬ (chains H p b).Reachable x y)
    (fresh : (chains H (Vertex.flip H p a r) b).Reachable x y) :
    Contact H p a b r x := by
  let T (v : W) := (chains H p a).Reachable r v
  by_contra no
  apply old
  suffices ∀ z, (chains H (Vertex.flip H p a r) b).Reachable x z →
      (chains H p b).Reachable x z ∧ ¬ T z from (this y fresh).1
  intro z path
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact ⟨Reachable.rfl,away⟩
  | @tail u v _ step ih =>
    have e := step.2
    rw [Vertex.flip,Vertex.flip,ite_eq_right ih.2] at e
    by_cases changed : T v
    · rw [ite_eq_left changed] at e
      have pre := two_colours ih.1
      have last := two_colours changed
      rw [start,zero_add] at pre
      rw [zero,zero_add] at last
      have val : p v = a ∧ p u = b :=
        (show ∀ a b t s : Ink, a ≠ b → a ≠ 0 → t = 0 ∨ t = b → s = 0 ∨ s = a →
          t + (s + a) = b → s = a ∧ t = b by decide +kernel) _ _ _ _ diff nz pre last e
      exact False.elim (no ⟨v,u,changed,ih.1,val.1,val.2,step.1.symm⟩)
    rw [ite_eq_right changed] at e
    have link : (chains H p b).Adj u v := ⟨step.1,e⟩
    exact ⟨ih.1.trans link.reachable,changed⟩

theorem cross_contact (s : TriangleLock H p z) (f : Free a) (g : Free b) (ab : a ≠ b)
    (u : Tip i) (v : Tip j) (ij : i ≠ j) : Contact H p a b (z i) (z j) := by
  obtain ⟨k,w,jk,ik⟩ :=
    (show ∀ i j, Tip i → Tip j → i ≠ j → ∃ k, Tip k ∧ j ≠ k ∧ i ≠ k
      by decide +kernel) i j u v ij
  exact first_contact (at_tip s u) (at_tip s v) ab f.1 (tips_apart s f u v ij)
    (tips_apart s g v w jk) (must_join s f g ab u v w ij jk ik)

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
