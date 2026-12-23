import MettapediaFourColor.LocalPortPentagon

/-!
# Exact induced pentagon on the five selected vertices

From any stage, at most four further whole exchanges suffice to
give equal colours to the ends of any prescribed diagonal. Together with the
forced sides this identifies the entire induced graph on the five
sites in the closure of a Kempe class.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


namespace Pentagon
variable {s : Fin 5 → Fin k} (b : Pentagon H p z s) {e : Fin 5}
include b

theorem repeated (path : Vertex.Route H p q) : ∃ e, repeatAt z s q e := by
  let w := q ∘ z ∘ s
  have next (i) : w i ≠ w (i+1) := b.side i q path
  have small : ¬ Function.Injective w := by
    intro h
    exact (show ¬ Fintype.card (Fin 5) ≤ Fintype.card Ink by decide)
      (Fintype.card_le_of_injective w h)
  obtain ⟨i,j,h,ne⟩ : ∃ i j, w i = w j ∧ i ≠ j := by
    by_contra! e
    exact small fun i j eq => e i j eq
  have cases := (show ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2
    by decide +kernel) i j ne
  rcases cases with rfl|rfl|rfl|rfl
  · exact (next _ h).elim
  · exact (next _ h.symm).elim
  · exact ⟨_,h⟩
  exact ⟨_,h.symm⟩

def few (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ x y v, (p = x ∨ Vertex.Step H p x) ∧ (x = y ∨ Vertex.Step H x y) ∧
    (y = v ∨ Vertex.Step H y v) ∧ (v = q ∨ Vertex.Step H v q)

omit b in
theorem few.route (h : few H p q) : Vertex.Route H p q := by
  have single {x y : W → Ink} : x = y ∨ Vertex.Step H x y → Vertex.Route H x y := by
    rintro (rfl|e)
    · exact .refl
    exact .single e
  obtain ⟨x,y,v,h,g,k,t⟩ := h
  exact ((single h).trans (single g)).trans ((single k).trans (single t))

theorem diagonal (path : Vertex.Route H p q) (e : Fin 5) :
    ∃ r, few H q r ∧ repeatAt z s r e := by
  obtain ⟨i,u⟩ := b.repeated path
  obtain ⟨r,h,v⟩ := b.shift path u
  obtain ⟨t,j,x⟩ := b.shift (path.tail h) v
  obtain ⟨o,l,y⟩ := b.shift ((path.tail h).tail j) x
  obtain ⟨m,n,k⟩ := b.shift (((path.tail h).tail j).tail l) y
  rcases (show ∀ e i : Fin 5, e = i ∨ e = i+3 ∨ e = i+3+3 ∨
      e = i+3+3+3 ∨ e = i+3+3+3+3 by decide +kernel) e i with f|f|f|f|f <;> subst e
  · exact ⟨q,⟨q,q,q,.inl rfl,.inl rfl,.inl rfl,.inl rfl⟩,u⟩
  · exact ⟨r,⟨r,r,r,.inr h,.inl rfl,.inl rfl,.inl rfl⟩,v⟩
  · exact ⟨t,⟨r,t,t,.inr h,.inr j,.inl rfl,.inl rfl⟩,x⟩
  · exact ⟨o,⟨r,t,o,.inr h,.inr j,.inr l,.inl rfl⟩,y⟩
  exact ⟨m,⟨r,t,o,.inr h,.inr j,.inr l,.inr n⟩,k⟩

theorem induced (i j : Fin 5) :
    (Vertex.forced H p).Adj (z (s i)) (z (s j)) ↔ j = i+1 ∨ i = j+1 := by
  constructor
  · intro edge
    have ne : i ≠ j := fun h => edge.ne (congrArg (fun x => z (s x)) h)
    rcases (show ∀ i j : Fin 5, i ≠ j → (j = i+1 ∨ i = j+1) ∨ j = i+2 ∨ i = j+2
      by decide +kernel) i j ne with yes|rfl|rfl
    · exact yes
    · obtain ⟨q,r,h⟩ := b.diagonal .refl i
      exact (edge _ r.route h).elim
    obtain ⟨q,r,h⟩ := b.diagonal .refl j
    exact (edge.symm _ r.route h).elim
  rintro (rfl|rfl)
  · exact b.side i
  exact (b.side j).symm

theorem distinct : Function.Injective (z ∘ s) := by
  intro i j h
  have eq (l : Fin 5) : (l = i+1 ∨ i = l+1) ↔ (l = j+1 ∨ j = l+1) := by
    rw [← b.induced,← b.induced,show z (s i) = z (s j) from h]
  exact (show ∀ i j : Fin 5, (∀ l, (l = i+1 ∨ i = l+1) ↔ (l = j+1 ∨ j = l+1)) →
    i = j by decide +kernel) _ _ eq

end Pentagon
end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
