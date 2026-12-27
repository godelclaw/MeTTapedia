import MettapediaFourColor.LocalPortLevelingSupply

/-!
# Wire segments which can be run side by side
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r s t : Ribbon} {a b d : Colour}

/-- One input carry, with the freedom to choose the exit later.
Within this segment both input words have exactly the same output. -/
def Flexible (l r : Ribbon) :=
  ∃ a, ∀ b, ∃ t, Line a b l t ∧ Line a b r t

theorem Flexible.symm (p : Flexible l r) : Flexible r l := by
  obtain ⟨x,h⟩ := p
  refine ⟨x,fun y => ?_⟩
  obtain ⟨t,u,v⟩ := h y
  exact ⟨t,v,u⟩

theorem Flexible.link (p : Flexible l r) (q : Flexible s t) :
    Flexible (l ++ s) (r ++ t) := by
  obtain ⟨x,h⟩ := p
  obtain ⟨y,k⟩ := q
  obtain ⟨o,w,z⟩ := h y
  refine ⟨x,fun i => ?_⟩
  obtain ⟨a,u,v⟩ := k i
  exact ⟨_,w.append u,z.append v⟩

theorem Flexible.close (p : Flexible l r) : Meet l r := by
  obtain ⟨x,h⟩ := p
  obtain ⟨o,t,u⟩ := h x
  exact ⟨o,⟨_,t⟩,⟨_,u⟩⟩

theorem Flexible.prepend (p : Flexible l r) (s : Ribbon) :
    Flexible (s ++ l) (s ++ r) := by
  obtain ⟨x,h⟩ := p
  obtain ⟨a,w,_,z⟩ := access (l := s) (d := x) (fun _ => True)
    (fun i => (exists_ne i).imp fun _ e => ⟨trivial,e⟩) (.inl trivial)
  refine ⟨a,fun i => ?_⟩
  obtain ⟨t,u,v⟩ := h i
  exact ⟨_,z.append u,z.append v⟩

theorem idle (u : Rich l) : Flexible l l := by
  cases l with
  | nil => simp [Rich] at u
  | cons x l =>
    obtain ⟨c,ne⟩ := exists_ne x
    refine ⟨c,fun i => ?_⟩
    have e : (i = c ∨ i = x) ∨ i ∈ l := by
      exact or_assoc.mpr (.inr (List.mem_cons.mp (u i)))
    obtain ⟨a,r,h,w⟩ := access _ (pair_options ne) e
    rcases h with rfl|rfl
    · have t := Line.step (a := a) (x := x) (y := x) ⟨ne,.inl ⟨rfl,rfl⟩⟩ w
      exact ⟨_,t,t⟩
    have t := Line.step (a := c) (x := a) (y := c) ⟨ne,.inr ⟨rfl,rfl⟩⟩ w
    exact ⟨_,t,t⟩

theorem exchange (u : Rich l) : Flexible (a :: b :: l) (b :: a :: l) := by
  by_cases eq : a = b
  · subst b; exact idle fun i => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (u i))
  obtain ⟨c,s,t⟩ := (show ∀ x y : Colour, ∃ z, z ≠ x ∧ z ≠ y by decide +kernel) a b
  refine ⟨c,fun i => ?_⟩
  obtain ⟨d,r,h,w⟩ := access (d := i) _ (pair_options eq) (.inr (u i))
  rcases h with rfl|rfl
  · exact ⟨c :: b :: r,.step ⟨s,.inr ⟨rfl,rfl⟩⟩
      (.step ⟨eq,.inl ⟨rfl,rfl⟩⟩ w),
      .step ⟨t,.inr ⟨rfl,rfl⟩⟩ (.step ⟨Ne.symm eq,.inr ⟨rfl,rfl⟩⟩ w)⟩
  exact ⟨c :: a :: r,.step ⟨s,.inr ⟨rfl,rfl⟩⟩
    (.step ⟨eq,.inr ⟨rfl,rfl⟩⟩ w),
    .step ⟨t,.inr ⟨rfl,rfl⟩⟩ (.step ⟨Ne.symm eq,.inl ⟨rfl,rfl⟩⟩ w)⟩

end Leveling

end
end FourColor.Augment.Local.Port.Height
