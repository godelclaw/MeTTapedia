import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceExtract

/-!
# Any condition on the complete sequence of positions may price a history
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B} {l : Finset (J × B)} {k : ℕ}
omit [Fintype J] in
theorem ordered {l : List (Site J B)} (h : Resolves l.toFinset k) :
    ∃ p : Strategy (Site J B) (Finset (J × B)), Correct p k ∧ ∀ x, (run x p).1 = l := by
  let V (x : Data J B) (a : Finset (J × B)) := a.card ≤ k ∧ (yes x = true → Hits x a)
  have he (x : Data J B) : ∃ a, ∀ y, Matches l.toFinset x y → V y a := by
    obtain ⟨a,hs,hv⟩ := h x
    exact ⟨a,fun y hy => ⟨hs,hv y hy⟩⟩
  obtain ⟨p,hp⟩ := ordered_panel (V := V) l he
  exact ⟨p,fun x hx => ⟨(hp x).1.1,(hp x).1.2 hx⟩,fun x => (hp x).2⟩

variable [Nonempty J] [Nonempty B]

theorem fixed_iff : Resolves s k ↔ Enough s k := by
  refine ⟨fun h => ?_,enough⟩
  obtain ⟨p,hp,he⟩ := ordered (l := s.toList) (by simpa using h)
  obtain ⟨x,_,hx⟩ := extract hp
  simpa [he] using hx

theorem reuse {q : Strategy (Site J B) (Finset (J × B))} (h : Correct q k) :
    ∃ x, yes x = true ∧ ∃ p : Strategy (Site J B) (Finset (J × B)),
      Correct p k ∧ ∀ y, (run y p).1 = (run x q).1 := by
  obtain ⟨x,hx,he⟩ := extract h
  exact ⟨x,hx,ordered (enough he)⟩

theorem transfer (C : List (Site J B) → Prop) :
    (∃ q : Strategy (Site J B) (Finset (J × B)),
      Correct q k ∧ ∀ x, yes x = true → C (run x q).1) ↔
    ∃ l, C l ∧ Enough l.toFinset k := by
  constructor
  · rintro ⟨q,hq,hc⟩
    obtain ⟨x,hx,he⟩ := extract hq
    exact ⟨_,hc x hx,he⟩
  rintro ⟨l,hc,he⟩
  obtain ⟨p,hp,hr⟩ := ordered (enough he)
  exact ⟨p,hp,fun x _ => by rwa [hr]⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
