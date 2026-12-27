import MettapediaFourColor.LocalPortSpreadHall

/-!
# Match all vertices of maximum degree on both sides at once
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

structure Pick (R : X → Y → Prop) (n : ℕ) (H : X → Y → Prop) : Prop where
  ok : ∀ {i j}, H i j → R i j
  luniq : ∀ {i j k}, H i j → H i k → j = k
  runiq : ∀ {i j k}, H i k → H j k → i = j
  left : ∀ i, (row R i).card = n → ∃ j, H i j
  right : ∀ j, (col R j).card = n → ∃ i, H i j

theorem pick (R : X → Y → Prop) (pos : 0 < n)
    (a : ∀ x, (row R x).card ≤ n) (b : ∀ y, (col R y).card ≤ n) :
    ∃ H, Pick R n H := by
  obtain ⟨f,hit⟩ := supported (pad R n) pos (line R a b)
    (fun j => by simp_rw [fun i => symmetric R n i j]; exact line R a b j)
  refine ⟨fun i j => f (.inl i) = .inr j,?_,?_,?_,?_,?_⟩
  · intro i j h
    have z := hit (.inl i)
    rw [h,pad] at z
    split at z
    · assumption
    contradiction
  · exact fun h k => Sum.inr.inj (h.symm.trans k)
  · exact fun h k => Sum.inl.inj (f.injective (h.trans k.symm))
  · intro i eq
    have z := hit (.inl i)
    cases e : f (.inl i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j => simp [e,pad,eq] at z
  intro j eq
  obtain ⟨x,h⟩ := f.surjective (.inr j)
  have z := hit x
  rw [h,symmetric] at z
  cases x with
  | inl i => exact ⟨i,h⟩
  | inr i => simp [pad,eq] at z

end Sheets

end
end FourColor.Augment.Local.Port.Height
