import MettapediaFourColor.LocalPortLevelingTiles

/-!
# Closing the schedule at the last block
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r s t : Ribbon} {B : ℕ}

theorem Tiles.last (p : Tiles B l r) :
    (l = [] ∧ r = []) ∨
    ∃ a b x y, l = a ++ x ∧ r = b ++ y ∧ Tiles B a b ∧ Tile B x y := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @next a b r s h _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨c,d,x,y,rfl,rfl,z,t⟩
    · exact ⟨[],[],a,b,by simp,by simp,.nil,h⟩
    exact ⟨a ++ c,b ++ d,x,y,by simp,by simp,.next h z,t⟩

theorem Tiles.plan (p : Tiles B l r) : Plan (3 * B.choose 2) l r := by
  rcases p.last with ⟨rfl,rfl⟩|⟨a,b,x,y,rfl,rfl,v,h⟩
  · exact (Plan.zero _).pad (Nat.zero_le _)
  have f := (v.guarded h.symm.colours).plan
  have t := order b (extra b h.symm.colours) h.perm
  rw [show 3 * B.choose 2 = 2 * B.choose 2 + B.choose 2 by omega]
  exact f.then_do (t.pad (Nat.choose_le_choose 2 h.short))

theorem error_add (x y : Ribbon) (c : Colour) : error (x ++ y) c = error x c + error y c := by
  simp only [error,List.count_append,List.length_append,Nat.cast_add]
  omega

theorem at_cut (h : Uniform (l ++ r)) (d : Colour) : (error l d).natAbs ≤ 9 := by
  simpa only [List.take_left] using h l.length d

theorem dense (h : Uniform (l ++ r ++ s)) (k : 19 ≤ r.length) : Rich r := by
  intro d
  rw [← List.count_pos_iff]
  have x := at_cut h d
  have y := at_cut (l := l) (r := r ++ s) (by rwa [← List.append_assoc]) d
  rw [error_add] at x
  unfold error at x y
  omega

theorem diff_counts (h : Uniform (l ++ r)) (k : Uniform (s ++ t))
    (size : l.length + 18 ≤ s.length) (c : Colour) : l.count c ≤ s.count c := by
  have a := at_cut h c
  have b := at_cut k c
  unfold error at a b
  omega

end Leveling

end
end FourColor.Augment.Local.Port.Height
