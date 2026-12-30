import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionBefore

/-!
# A section with a constant public observation transfers any reconstruction criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {X Y P M Z Ω : Type}
variable {ok : X → Prop} {view : X → Y} {side : X → P}


/-- Every target value has a legal realization with the same public observation. -/
def FixedSection (ok : X → Prop) (view : X → Y) (side : X → P) :=
  ∃ (s : Y → X) (p : P), ∀ y, ok (s y) ∧ view (s y) = y ∧ side (s y) = p

/-- A common seed is available at both ends. The criterion may inspect the entire
    function from seeds to answers, including its distribution under any fixed law. -/
def Protocol (ok : X → Prop) (view : X → Y) (side : X → P) (M : Type)
    (accept : Y → (Ω → Z) → Prop) :=
  ∃ (send : X → Ω → M) (read : P → M → Ω → Z),
    ∀ x, ok x → accept (view x) (fun w => read (side x) (send x w) w)

def Direct (M : Type) (accept : Y → (Ω → Z) → Prop) :=
  ∃ (send : Y → Ω → M) (read : M → Ω → Z),
    ∀ y, accept y (fun w => read (send y w) w)

theorem FixedSection.transfer (h : FixedSection ok view side) (M : Type)
    (accept : Y → (Ω → Z) → Prop) :
    Protocol ok view side M accept ↔ Direct M accept := by
  obtain ⟨s,p,hs⟩ := h
  constructor
  · rintro ⟨f,g,hg⟩
    refine ⟨fun y => f (s y),g p,fun y => ?_⟩
    obtain ⟨hx,hv,he⟩ := hs y
    have hh := hg _ hx
    rwa [hv,he] at hh
  rintro ⟨f,g,hg⟩
  exact ⟨fun x => f (view x),fun _ => g,fun x _ => hg (view x)⟩

theorem FixedSection.forget (h : FixedSection ok view side) :
    FixedSection ok view (fun _ => ()) := by
  obtain ⟨s,_,hs⟩ := h
  exact ⟨s,(),fun y => ⟨(hs y).1,(hs y).2.1,rfl⟩⟩

theorem FixedSection.recover [Fintype Y] [Fintype M] (h : FixedSection ok view side)
    [Nonempty Y] :
    (∃ (f : X → M) (g : P → M → Y), ∀ x, ok x → g (side x) (f x) = view x) ↔
      Fintype.card Y ≤ Fintype.card M := by
  constructor
  · rintro ⟨f,g,hg⟩
    obtain ⟨s,p,hs⟩ := h
    have hh (y) : g p (f (s y)) = y := by
      obtain ⟨hx,hv,he⟩ := hs y
      have hh := hg _ hx
      rwa [hv,he] at hh
    exact Fintype.card_le_of_injective (f ∘ s)
      (show Function.LeftInverse (g p) (f ∘ s) from hh).injective
  intro hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun x => e (view x),fun _ => Function.invFun e,fun x _ =>
    Function.leftInverse_invFun e.injective (view x)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
