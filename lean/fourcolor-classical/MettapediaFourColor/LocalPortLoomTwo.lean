import MettapediaFourColor.LocalPortLoomInsert

/-!
# Two individual switches suffice on the opened graph
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {U : Type} {H : SimpleGraph U} {p q : U → Ink} {s : Ink} {x : U}

theorem one_component (ok : Vertex.Proper H p) (e : Phase H p q s)
    (moved : p x ≠ q x)
    (all : ∀ i, p i ≠ q i → (Vertex.chains H p s).Reachable x i) :
    q = Vertex.flip H p s x := by
  funext i
  unfold Vertex.flip
  split
  next b =>
    have d := e.constant ok b
    have ne : p i ≠ q i := by
      intro c
      exact moved ((show ∀ u v a b : Ink, u + v = a + b → a = b → u = v by
        decide +kernel) _ _ _ _ d c)
    exact ((e.2.2 i).resolve_left ne).symm
  next b => exact (not_not.mp (mt (all i) b)).symm

namespace Hexagon
variable (n : Bool → ℕ)

theorem start_ok : Vertex.Proper (opened n) (initial n) :=
  fun ⦃_ _⦄ h => legal n (interior n h)

theorem at_old (r : V → Colour) (v : V) : fill n r (.inl v) = letter (r v) := rfl
theorem at_cell (r : V → Colour) i (j : Fin (n i)) (k : Fin 6) :
    fill n r (.inr ⟨i,j,k⟩) = letter (fresh i k) := rfl
theorem init_old (v : V) : initial n (.inl v) = paint 0 v := rfl

theorem first_phase : Phase (opened n) (initial n) (fill n middle) (letter 2) := by
  refine ⟨by decide,ready n,?_⟩
  rintro (v|⟨i,j,k⟩)
  · exact (show ∀ r, paint 0 r = letter (middle r) ∨ paint 0 r + letter 2 = letter (middle r)
      by decide +kernel) v
  · exact (show ∀ a b, paint 0 (pitch (support.rail a) b) = letter (fresh a b) ∨
      paint 0 (pitch (support.rail a) b) + letter 2 = letter (fresh a b) by decide +kernel) i k

theorem second_phase : Phase (opened n) (fill n middle) (fill n finalRow) (letter 1) := by
  refine ⟨by decide,fun ⦃_ _⦄ e => finished n e.2.2,?_⟩
  rintro (v|⟨i,j,k⟩)
  · exact (show ∀ r, letter (middle r) = letter (finalRow r) ∨
      letter (middle r) + letter 1 = letter (finalRow r) by decide +kernel) v
  · exact .inl ((at_cell n middle i j k).trans (at_cell n finalRow i j k).symm)

theorem first_flip :
    fill n middle = Vertex.flip (opened n) (initial n) (letter 2) (.inl 6) := by
  refine one_component (start_ok n) (first_phase n) (x := .inl 6) ?_ ?_
  · rw [init_old,at_old]; decide
  let C := Vertex.chains (opened n) (initial n) (letter 2)
  have f : C.Adj (.inl 1) (.inl 6) :=
    ⟨pin n (by decide) (by decide) (by decide),by rw [init_old,init_old]; decide⟩
  have g : C.Adj (.inl 1) (.inl 8) :=
    ⟨pin n (by decide) (by decide) (by decide),by rw [init_old,init_old]; decide⟩
  have h : C.Adj (.inl 5) (.inl 6) :=
    ⟨pin n (by decide) (by decide) (by decide),by rw [init_old,init_old]; decide⟩
  have l : C.Adj (.inl 5) (.inl 12) :=
    ⟨pin n (by decide) (by decide) (by decide),by rw [init_old,init_old]; decide⟩
  rintro (v|⟨i,j,k⟩) diff
  · have t := (show ∀ r, paint 0 r ≠ letter (middle r) →
        r = 1 ∨ r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 12 by decide +kernel) v diff
    rcases t with rfl|rfl|rfl|rfl|rfl
    · exact f.symm.reachable
    · exact h.symm.reachable
    · exact .rfl
    · exact f.symm.reachable.trans g.reachable
    · exact h.symm.reachable.trans l.reachable
  · have t := (show ∀ a b, paint 0 (pitch (support.rail a) b) ≠ letter (fresh a b) →
        b = pick a by decide +kernel) i k diff
    subst k
    have pe : C.Adj (.inr ⟨i,j,pick i⟩) (.inl 6) :=
      ⟨peg n i j,by cases i <;> exact (show letter 1 + letter 3 = letter 2 by decide)⟩
    exact pe.symm.reachable

theorem second_flip :
    fill n finalRow = Vertex.flip (opened n) (fill n middle) (letter 1) (.inl 5) := by
  refine one_component (ready n) (second_phase n) (x := .inl 5) ?_ ?_
  · rw [at_old,at_old]; decide
  rintro (v|⟨i,j,k⟩) diff
  · have t := (show ∀ r, letter (middle r) ≠ letter (finalRow r) →
        r = 5 ∨ r = 13 by decide +kernel) v diff
    rcases t with rfl|rfl
    · exact .rfl
    · exact (show (Vertex.chains (opened n) (fill n middle) (letter 1)).Adj (.inl 5) (.inl 13)
        from ⟨pin n (by decide) (by decide) (by decide),by rw [at_old,at_old]; decide⟩).reachable
  · exact (diff ((at_cell n middle i j k).trans (at_cell n finalRow i j k).symm)).elim

/-- Keeping the initial colour at the freed site already suffices. -/
theorem two_flips : ∃ t q, Vertex.Step (opened n) (initial n) t ∧
    Vertex.Step (opened n) t q ∧ Vertex.Proper (whole n) q ∧
    q (left n) = initial n (left n) :=
  ⟨_,_,⟨letter 2,by decide,_,first_flip n⟩,⟨letter 1,by decide,_,second_flip n⟩,finished n,rfl⟩

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
