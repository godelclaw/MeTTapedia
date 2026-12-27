import MettapediaFourColor.StraightPalette

/-!
# One exchange per requested component, with no fixed bound on component size
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

def perform (H : SimpleGraph V) (d : Ink) (p : V → Ink) : List V → (V → Ink)
  | [] => p
  | x :: xs => Vertex.flip H (perform H d p xs) d x

theorem perform_walk (l : List V) : Walk H p (perform H d p l) d := by
  induction l with
  | nil => exact .refl
  | cons x _ ih => exact ih.tail ⟨x,rfl⟩

theorem perform_graph (ok : Vertex.Proper H p) (l : List V) :
    Vertex.chains H (perform H d p l) d = Vertex.chains H p d := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    refine Eq.trans ?_ ih
    have e := (walk ok (perform_walk (d := d) xs)).1
    ext a b
    change (H.Adj a b ∧ _ = d) ↔ (H.Adj a b ∧ _ = d)
    exact ⟨fun h => ⟨h.1,(Vertex.flip_at e h.1).2.mpr h.2⟩,
      fun h => ⟨h.1,(Vertex.flip_at e h.1).2.mp h.2⟩⟩

variable {I : Type} {site : I → V} {delta : I → Ink}

def Consistent (H : SimpleGraph V) (p : V → Ink) (d : Ink)
    (site : I → V) (delta : I → Ink) : Prop :=
  ∀ i j, (Vertex.chains H p d).Reachable (site i) (site j) → delta i = delta j

theorem schedule (ok : Vertex.Proper H p)
    (choice : ∀ i, delta i = 0 ∨ delta i = d)
    (agree : Consistent H p d site delta) (l : List I) :
    ∃ moves : List V, moves.length ≤ l.length ∧
      ∀ i ∈ l, perform H d p moves (site i) = p (site i) + delta i := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨moves,le,done⟩ := ih
    let a := perform H d p moves
    have h := walk ok (perform_walk (d := d) moves)
    by_cases hit : a (site i) = p (site i) + delta i
    · refine ⟨moves,by simp; omega,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|e
      · exact hit
      exact done j e
    have apart (j) (m : j ∈ l) : ¬(Vertex.chains H a d).Reachable (site i) (site j) := by
      intro e
      rw [show Vertex.chains H a d = _ from perform_graph ok moves] at e
      have z := h.2.preserve h.1 e
      rw [done j m,← agree _ _ e] at z
      apply hit
      refine add_right_cancel (b := a (site j)) ?_
      rw [show a (site j) = _ from done j m,← agree _ _ e]
      exact z.trans (by rw [add_add_add_comm,ink_twice,add_zero])
    refine ⟨site i :: moves,by simpa using le,?_⟩
    intro j m
    change Vertex.flip H a d (site i) (site j) = _
    rcases List.mem_cons.mp m with rfl|m
    · simp only [Vertex.flip,Reachable.refl,↓reduceIte]
      exact (show ∀ x y r d : Ink, (y=x ∨ y=x+d) → (r=0 ∨ r=d) →
        y ≠ x+r → y+d=x+r by decide +kernel) _ _ _ _ (h.2 _) (choice _) hit
    simp only [Vertex.flip,apart j m,↓reduceIte]
    exact done j m

end Window

end
end FourColor.Augment.Local.Straight
