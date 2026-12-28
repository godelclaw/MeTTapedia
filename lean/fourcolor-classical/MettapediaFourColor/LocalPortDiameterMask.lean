import MettapediaFourColor.LocalPortDiameterSingle

/-!
# The rim mask of a batch of switches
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

def triggers (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  ∃ i j, Row (bits (q ∘ z)) i j ∧ ¬ Through H q z (ink 1) i j

variable {r : W → Ink}

theorem reachable_mask (t : Round H q r (ink 1)) {x y : W}
    (h : (chains H q (ink 1)).Reachable x y) : (q x = r x ↔ q y = r y) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | @tail a b _ e ih =>
    exact ih.trans ((show ∀ x y a b : Ink, x+y = ink 1 → a+b = ink 1 →
      (x = a ↔ y = b) by decide +kernel) _ _ _ _ e.2 ((t.preserves e.1).mp e.2))

theorem need (ring : ∀ i, H.Adj (z i) (z (i + 1))) (start : p ∘ z = w0)
    (s : Round H p q (ink 3)) (t : Round H q r (ink 1)) (win : Direct (r ∘ z)) :
    triggers H z q := by
  let m := fun i => decide (q (z i) ≠ r (z i))
  have read : changed (q ∘ z) m = r ∘ z := by
    funext i
    have d := t.step (z i)
    simp only [changed,m,Function.comp_apply,decide_eq_true_eq]
    split <;> tauto
  have check := row_check (w := q ∘ z) (fun i => s.last (ring i))
    (fun i => by rw [← start]; exact s.step (z i)) m
  unfold Check at check
  rw [read] at check
  obtain ⟨i,j,row,ne⟩ := cases_iff.mp ((check (fun i => t.last (ring i))).1 win)
  refine ⟨i,j,row,fun path => ne ?_⟩
  have same := reachable_mask t path
  simp only [m,ne_eq,same]

theorem enough (ring : ∀ i, H.Adj (z i) (z (i + 1))) (start : p ∘ z = w0)
    (s : Round H p q (ink 3)) (test : triggers H z q) :
    ∃ i, Direct (Vertex.flip H q (ink 1) (z i) ∘ z) := by
  obtain ⟨i,j,row,no⟩ := test
  let m := fun k => decide (Through H q z (ink 1) i k)
  have read : changed (q ∘ z) m = Vertex.flip H q (ink 1) (z i) ∘ z := by
    funext k
    simp only [changed,m,Through,decide_eq_true_eq,Vertex.flip,Function.comp_apply]
  have check := row_check (w := q ∘ z) (fun i => s.last (ring i))
    (fun i => by rw [← start]; exact s.step (z i)) m
  unfold Check at check
  rw [read] at check
  refine ⟨i,(check (fun k => flip_proper s.last (ring k))).2 ?_
    (cases_iff.mpr ⟨i,j,row,?_⟩)⟩
  · have one (k) (e : m k = true) : bits (q ∘ z) k = bits (q ∘ z) i := by
      have g : Through H q z (ink 1) i k := of_decide_eq_true e
      exact (show ∀ x y : Ink, y = x ∨ y = x + ink 1 →
        bit (ink 1) y = bit (ink 1) x by decide +kernel) (q (z i)) (q (z k)) (two_colours g)
    rcases (show ∀ x : F2, x = 0 ∨ x = 1 by decide +kernel) (bits (q ∘ z) i) with h|h
    · exact .inl (fun k e => (one k e).trans h)
    exact .inr (fun k e => (one k e).trans h)
  exact ne_of_eq_of_ne (show m i = true from decide_eq_true Reachable.rfl)
    (by simp [m,no])

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
