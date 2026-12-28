import MettapediaFourColor.LocalPortThreeFivesSplit

/-!
# Changing one connection forces the next connection

Switch from 0 to a at one corner. Switching from 0 to b at
a second corner must now affect the third one. Otherwise all
three corners differ while all three intervening sites agree.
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

theorem tipped (s : TriangleLock H p z) (f : Free a) (u : Tip i) :
    Vertex.flip H p a (z i) ∘ z = fun t => if t = i then a else stripe t := by
  funext t
  change Vertex.flip H p a (z i) (z t) = _
  rw [Vertex.flip]
  by_cases e : t = i
  · subst t
    rw [ite_eq_left Reachable.rfl,at_tip s u,zero_add,ite_eq_left rfl]
  have miss : ¬Linked H p z a i t := by
    rcases (show ∀ l, Tip l ∨ Mid l by decide +kernel) t with v|v
    · exact tips_apart s f u v (Ne.symm e)
    exact other_layer s f u v
  rw [ite_eq_right miss,ite_eq_right e]
  exact congrFun s.initial _

private theorem clash : ∀ i j k : Fin 6, Tip i → Tip j → Tip k →
    i ≠ j → j ≠ k → i ≠ k → ∀ a b, Free a → Free b → a ≠ b →
    ¬ Request (fun t => if t = j then b else if t = i then a else stripe t) := by
  decide +kernel

theorem must_join (s : TriangleLock H p z) (f : Free a) (g : Free b) (ab : a ≠ b)
    (u : Tip i) (v : Tip j) (w : Tip k) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Linked H (Vertex.flip H p a (z i)) z b j k := by
  by_contra miss
  let q := Vertex.flip H p a (z i)
  have path : Vertex.Route H p q := Relation.ReflTransGen.single ⟨a,f.1,_,rfl⟩
  have pq (t) : q (z t) = if t = i then a else stripe t := congrFun (tipped s f u) t
  have qj : q (z j) = 0 := by
    rw [pq,ite_eq_right ij.symm]
    exact (show ∀ l, Tip l → stripe l = 0 by decide +kernel) j v
  have data := s.stays (Vertex.flip H q b (z j)) (path.tail ⟨b,g.1,_,rfl⟩)
  apply clash i j k u v w ij jk ik a b f g ab
  suffices eq : Vertex.flip H q b (z j) ∘ z =
      fun t => if t = j then b else if t = i then a else stripe t by
    rw [← eq]
    exact data
  funext t
  change Vertex.flip H q b (z j) (z t) = _
  rw [Vertex.flip]
  by_cases e : t = j
  · subst t
    rw [ite_eq_left Reachable.rfl,qj,zero_add,ite_eq_left rfl]
  have no : ¬Linked H q z b j t := by
    intro walk
    have link := two_colours walk
    rw [qj,zero_add,pq] at link
    by_cases h : t = i
    · rw [ite_eq_left h] at link
      exact link.elim f.1 ab
    rw [ite_eq_right h] at link
    have tip : Tip t := (show ∀ l b, Free b → stripe l = 0 ∨ stripe l = b → Tip l
      by decide +kernel) t b g link
    have tk : t = k := by
      have comb : Tip i → Tip j → Tip k → Tip t → i ≠ j → j ≠ k → i ≠ k →
          t ≠ i → t ≠ j → t = k := by
        unfold Tip
        grind
      exact comb u v w tip ij jk ik h e
    exact miss (tk ▸ walk)
  rw [ite_eq_right no,ite_eq_right e,pq]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
