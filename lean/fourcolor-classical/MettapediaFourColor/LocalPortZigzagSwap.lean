import MettapediaFourColor.LocalPortZigzagCell

/-!
# A third colour anywhere permits an adjacent exchange
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {a b c d x y : Colour} {l r s t : Ribbon}

/-- Once two carries are possible we retain both and gain
every colour encountered from here to the end of the line. -/
theorem access (S : Colour → Prop) (two : ∀ i, ∃ j, S j ∧ j ≠ i)
    (endpt : S d ∨ d ∈ l) : ∃ a r, S a ∧ Line a d l r := by
  induction l generalizing S with
  | nil => exact ⟨d,[],by simpa using endpt,.nil _⟩
  | cons x l ih =>
    let T := fun i => S i ∨ i = x
    have both (i) : ∃ j, T j ∧ j ≠ i := by
      obtain ⟨j,u,v⟩ := two i
      exact ⟨j,.inl u,v⟩
    obtain ⟨j,r,h,w⟩ := ih T both (by simpa [T,or_assoc] using endpt)
    by_cases v : j = x
    · subst j
      obtain ⟨k,s,n⟩ := two x
      exact ⟨k,k :: r,s,.step ⟨n,.inr ⟨rfl,rfl⟩⟩ w⟩
    exact ⟨j,x :: r,h.resolve_right v,.step ⟨v,.inl ⟨rfl,rfl⟩⟩ w⟩

theorem pair_options (n : a ≠ b) (i : Colour) : ∃ j, (j = a ∨ j = b) ∧ j ≠ i := by
  by_cases h : a = i
  · exact ⟨b,.inr rfl,by rw [← h]; exact n.symm⟩
  exact ⟨a,.inl rfl,h⟩

theorem run (l : Ribbon) : ∃ r, Row l r := by
  cases l with
  | nil => exact ⟨[],0,.nil _⟩
  | cons x l =>
    obtain ⟨c,ne⟩ := exists_ne x
    obtain ⟨a,r,h,w⟩ := access (l := l) (d := c) _ (pair_options ne) (.inl (.inl rfl))
    rcases h with rfl|rfl
    · exact ⟨x :: r,_,.step ⟨ne,.inl ⟨rfl,rfl⟩⟩ w⟩
    exact ⟨c :: r,c,.step ⟨ne,.inr ⟨rfl,rfl⟩⟩ w⟩

def Meet (l r : Ribbon) := ∃ w, Row l w ∧ Row r w

theorem stay (l : Ribbon) : Meet l l := by
  obtain ⟨w,z⟩ := run l
  exact ⟨_,z,z⟩

theorem exchange (u : Rich (a :: b :: l)) : Meet (a :: b :: l) (b :: a :: l) := by
  by_cases eq : a = b
  · rw [eq]; exact stay _
  obtain ⟨c,s,t⟩ := (show ∀ x y : Colour, ∃ z, z ≠ x ∧ z ≠ y by decide +kernel) a b
  have v : c ∈ l := by simpa [s,t] using u c
  obtain ⟨d,r,h,w⟩ := access _ (pair_options eq) (.inr v)
  rcases h with rfl|rfl
  · exact ⟨c :: b :: r,⟨c,.step ⟨s,.inr ⟨rfl,rfl⟩⟩
        (.step ⟨eq,.inl ⟨rfl,rfl⟩⟩ w)⟩,
      c,.step ⟨t,.inr ⟨rfl,rfl⟩⟩ (.step ⟨Ne.symm eq,.inr ⟨rfl,rfl⟩⟩ w)⟩
  exact ⟨c :: a :: r,⟨c,.step ⟨s,.inr ⟨rfl,rfl⟩⟩
      (.step ⟨eq,.inr ⟨rfl,rfl⟩⟩ w)⟩,
    c,.step ⟨t,.inr ⟨rfl,rfl⟩⟩ (.step ⟨Ne.symm eq,.inl ⟨rfl,rfl⟩⟩ w)⟩

end Zigzag

end
end FourColor.Augment.Local.Port.Height
