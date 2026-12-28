import MettapediaFourColor.LocalPortThreeFivesWindow

/-!
# The two unused colours at an alternating six-site boundary

Every switch must keep the rim in the same language.
The odd sites stay linked in each complementary colour pair.
A cut between a corner and the following odd site then isolates
that corner from the other two for the chosen difference.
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

abbrev Tip (i : Fin 6) := i = 0 ∨ i = 2 ∨ i = 4
abbrev Mid (i : Fin 6) := i = 1 ∨ i = 3 ∨ i = 5
abbrev Free (a : Ink) := a ≠ 0 ∧ a ≠ ink 1

def stripe : Word 6 := ![0,ink 1,0,ink 1,0,ink 1]

structure TriangleLock (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) : Prop where
  disk : Divides H z
  initial : p ∘ z = stripe
  stays : ∀ q, Vertex.Route H p q → Request (q ∘ z)

structure Watch (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) : Prop where
  disk : Divides H z
  initial : p ∘ z = stripe
  stays : ∀ q, Few H p q → NoExit (q ∘ z)

theorem TriangleLock.watch (s : TriangleLock H p z) : Watch H p z :=
  ⟨s.disk,s.initial,fun q r => Or.inl (s.stays q r.route)⟩

abbrev Linked (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (a : Ink) (i j : Fin 6) := (chains H p a).Reachable (z i) (z j)

theorem at_tip (s : Watch H p z) (u : Tip i) : p (z i) = 0 :=
  (congrFun s.initial i).trans ((show ∀ j, Tip j → stripe j = 0 by decide +kernel) i u)

theorem at_mid (s : Watch H p z) (u : Mid i) : p (z i) = ink 1 :=
  (congrFun s.initial i).trans ((show ∀ j, Mid j → stripe j = ink 1 by decide +kernel) i u)

theorem other_layer (s : Watch H p z) (f : Free a) (u : Tip i) (v : Mid j) :
    ¬Linked H p z a i j := by
  intro con
  have t := two_colours con
  rw [at_tip s u,at_mid s v,zero_add] at t
  exact t.elim (by decide : ink 1 ≠ 0) f.2.symm

theorem mids_together (s : Watch H p z) (f : Free a) (u : Mid i) (v : Mid j) :
    Linked H p z a i j := by
  let q := Vertex.flip H p a (z i)
  have path : Few H p q := Or.inl ⟨a,f.1,_,rfl⟩
  have stay (t) (ht : Tip t) : q (z t) = 0 :=
    (ite_eq_right (fun l => other_layer s f ht u (Reachable.symm l))).trans (at_tip s ht)
  have nz (t) (ht : Mid t) : q (z t) ≠ 0 := by
    unfold q Vertex.flip
    rw [at_mid s ht]
    split
    · exact (show ∀ a, Free a → ink 1 + a ≠ 0 by decide +kernel) _ f
    decide
  have h : q (z 1) = q (z 3) ∧ q (z 3) = q (z 5) := uniform_mids (s.stays q path)
    (stay 0 (by decide)) (stay 2 (by decide)) (stay 4 (by decide))
    (nz 1 (by decide)) (nz 3 (by decide)) (nz 5 (by decide))
  have eq : q (z i) = q (z j) := by
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;> grind
  by_contra miss
  change Vertex.flip H p a (z i) (z i) = Vertex.flip H p a (z i) (z j) at eq
  rw [Vertex.flip,Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right miss,
    at_mid s u,at_mid s v] at eq
  exact f.1 (add_left_cancel (eq.trans (add_zero _).symm))

private theorem side : ∀ i j k : Fin 6, Tip i → Tip j → i ≠ j → k ≠ i →
    (between i k 1 ↔ between i k 3) → (between i k 3 ↔ between i k 5) →
    ¬ (between i k i ↔ between i k j) := by decide +kernel

theorem tips_apart (s : Watch H p z) (f : Free a) (u : Tip i) (v : Tip j)
    (ne : i ≠ j) : ¬Linked H p z a i j := by
  have step : Turn (p ∘ z) a i := by
    rw [s.initial]
    exact (show ∀ t a, Free a → Tip t → Turn stripe a t by decide +kernel) i a f u
  obtain ⟨k,d,_,b⟩ := s.disk p a i step
  exact fun l => side i j k u v ne d
    (b.fixed (mids_together s f (by decide) (by decide)))
    (b.fixed (mids_together s f (by decide) (by decide))) (b.fixed l)

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
