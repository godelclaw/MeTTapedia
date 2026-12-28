import MettapediaFourColor.LocalPortThreeFivesNetwork

/-!
# A three-switch excursion from an alternating field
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


abbrev one : Ink := ink 1

def marked (a : Ink) (i : Fin 6) (t : Fin 6) := if t = i then a else stripe t

private theorem neighbours : ∀ i a, Tip i → Free a → ∀ x y v,
    (x = one ∨ x = one + a) → (y = one ∨ y = one + a) → (v = one ∨ v = one + a) →
    let w := picture (marked a i 0) (marked a i 2) (marked a i 4) x y v
    NoExit w → w (i + 1) = w (i - 1) := by
  decide +kernel

theorem marked_together (s : Watch H p z) (u : Tip i) (f : Free a)
    (r : ∃ t, Vertex.Step H p t ∧ Vertex.Step H t q) (e : q ∘ z = marked a i) :
    Linked H q z a (i + 1) (i - 1) := by
  obtain ⟨t,l,m⟩ := r
  let j := i + 1
  let k := i - 1
  have x : Mid j := (show ∀ i, Tip i → Mid (i + 1) by decide +kernel) i u
  have y : Mid k := (show ∀ i, Tip i → Mid (i - 1) by decide +kernel) i u
  let d := Vertex.flip H q a (z j)
  have stay := s.stays d (.inr ⟨t,l,.inr ⟨q,m,⟨a,f.1,_,rfl⟩⟩⟩)
  have val (t) : q (z t) = marked a i t := congrFun e t
  have mid (t) (ht : Mid t) : q (z t) = one :=
    (val t).trans ((show ∀ i a t, Tip i → Mid t → marked a i t = one
      by decide +kernel) i a t u ht)
  have same (t) (ht : Tip t) : d (z t) = marked a i t := by
    have no : ¬Linked H q z a j t := by
      intro h
      have pair := two_colours h
      rw [mid j x,val t] at pair
      exact (show ∀ i a t, Tip i → Free a → Tip t →
        ¬(marked a i t = one ∨ marked a i t = one + a)
        by decide +kernel) i a t u f ht pair
    exact (ite_eq_right no).trans (val t)
  have either (t) (ht : Mid t) : d (z t) = one ∨ d (z t) = one + a := by
    unfold d Vertex.flip
    rw [mid t ht]
    split <;> simp
  have look := neighbours i a u f _ _ _ (either 1 (by decide)) (either 3 (by decide))
    (either 5 (by decide))
  have read := picture_read (d ∘ z)
  simp only [Function.comp_apply,same 0 (by decide),same 2 (by decide),same 4 (by decide)] at read
  dsimp only at look
  rw [read] at look
  have eq : d (z j) = d (z k) := look stay
  by_contra no
  unfold d Vertex.flip at eq
  rw [ite_eq_left Reachable.rfl,ite_eq_right no,mid j x,mid k y] at eq
  exact f.1 (add_left_cancel (eq.trans (add_zero _).symm))

theorem return_tip (s : Watch H p z) (u : Tip i) (f : Free a)
    (r : ∃ t, Vertex.Step H p t ∧ Vertex.Step H t q) (e : q ∘ z = marked a i) :
    Vertex.flip H q a (z i) ∘ z = stripe := by
  have step : Turn (q ∘ z) a i := by
    rw [e]
    exact (show ∀ i a, Tip i → Free a → Turn (marked a i) a i
      by decide +kernel) i a u f
  obtain ⟨k,d,_,b⟩ := s.disk q a i step
  have t := marked_together s u f r e
  funext j
  change Vertex.flip H q a (z i) (z j) = _
  have val (x) : q (z x) = marked a i x := congrFun e x
  rw [Vertex.flip]
  by_cases eq : j = i
  · subst j
    rw [ite_eq_left Reachable.rfl,val,marked,ite_eq_left rfl]
    exact (show ∀ i a, Tip i → a + a = stripe i by decide +kernel) i a u
  have no : ¬Linked H q z a i j := by
    intro walk
    have col := two_colours walk
    rw [val,val] at col
    exact (show ∀ i j k a, Tip i → Free a → j ≠ i → k ≠ i →
      (marked a i j = marked a i i ∨ marked a i j = marked a i i + a) →
      (between i k (i + 1) ↔ between i k (i - 1)) →
      ¬ (between i k i ↔ between i k j) by decide +kernel)
      i j k a u f eq d col (b.fixed t) (b.fixed walk)
  rw [ite_eq_right no,val,marked,ite_eq_right eq]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
