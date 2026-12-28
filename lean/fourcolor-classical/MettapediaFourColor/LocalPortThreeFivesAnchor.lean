import MettapediaFourColor.LocalPortThreeFivesChange

/-!
# Two fixed rim names and one off-rim witness fix the fourth name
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


variable {S : Finset W} {v x : W}

theorem Rigid.live (h : Rigid H z S p) (e : v ∈ S)
    (walk : (chains H q a).Reachable v x) : x ∈ S := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact e
  | tail _ adj _ => exact h.ends adj.1.symm

theorem Rigid.still (h : Rigid H z S p) (e : v ∈ S) (out : x ∉ S) :
    Vertex.flip H q a v x = q x := by
  rw [Vertex.flip,ite_eq_right (fun k => out (h.live e k))]

theorem Rigid.identical (h : Rigid H z S p) (f : Free a) (eq : q ∘ z = stripe)
    (same : Same S p q) (out : ∀ x ∉ S, q x = p x)
    (w : ∃ t ∈ S, p t = a ∧ (q t = a ∨ q t = 0)) : q = p := by
  obtain ⟨t,mt,pt,qt⟩ := w
  have pq (x) (m : x ∈ S) (i) : p x = stripe i ↔ q x = stripe i := by
    have d := same x m _ (h.rim i)
    rwa [show p (z i) = stripe i from congrFun h.initial i,
      show q (z i) = stripe i from congrFun eq i] at d
  have qt : q t = a := qt.resolve_right fun u => f.1 (pt.symm.trans ((pq t mt 0).mpr u))
  funext x
  by_cases m : x ∈ S
  · have l := same x m t mt
    rw [pt,qt] at l
    exact (show ∀ x y a : Ink, Free a → (x = stripe 0 ↔ y = stripe 0) →
      (x = stripe 1 ↔ y = stripe 1) → (x = a ↔ y = a) → y = x
      by decide +kernel) _ _ _ f (pq x m 0) (pq x m 1) l
  exact out x m

theorem Rigid.witness (h : Rigid H z S p) (f : Free a) (g : Free b)
    (ab : a ≠ b) (u : Tip i) :
    ∃ t ∈ S, p t = a ∧ Vertex.flip H p a (z i) t = a := by
  obtain ⟨j,v,ij⟩ := (show ∀ i, Tip i → ∃ j, Tip j ∧ i ≠ j by decide +kernel) i u
  obtain ⟨t,w,l,_,col,_,adj⟩ := cross_contact h.toWatch f g ab v u ij.symm
  have no : ¬ (chains H p a).Reachable (z i) t := fun k =>
    ij (unique_source (network h.toWatch) f u v k l)
  exact ⟨t,h.ends adj,col,(ite_eq_right no).trans col⟩

theorem undo (hp : Vertex.Proper H p) (a : Ink) (x : W) :
    Vertex.flip H (Vertex.flip H p a x) a x = p := by
  funext y
  have e := Moment.chains_eq (a := a) hp x
  rw [Vertex.flip,e,Vertex.flip]
  split <;> simp [add_assoc]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
