import MettapediaFourColor.LocalPortLevelingLast

/-!
# Staggered cuts for a common intermediate word
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r : Ribbon}

theorem extract (h : ∀ c, r.count c ≤ l.count c) : ∃ t, l.Perm (r ++ t) := by
  induction r generalizing l with
  | nil => exact ⟨l,.refl _⟩
  | cons a r ih =>
    have u := h a
    rw [List.count_cons_self] at u
    obtain ⟨i,j,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < l.count a))
    have less (c) : r.count c ≤ (i ++ j).count c := by
      have t := h c
      simp only [List.count_append,List.count_cons] at t ⊢
      omega
    obtain ⟨v,e⟩ := ih less
    exact ⟨v,List.perm_middle.trans (e.cons _)⟩

/-- At each step the intermediate prefix has the multiset of one
bank's prefix. The next cut uses the opposite bank, eighteen positions
later. The discrepancy bound puts every old colour count below the new
one. The difference is the next piece of the intermediate word. -/
theorem weave (a b x y c : Ribbon)
    (u : Uniform (a ++ x)) (v : Uniform (b ++ y))
    (p : (a ++ x).Perm (b ++ y)) (q : (a ++ c).Perm b)
    (d : c.length ≤ 18) (start : a = [] ∨ 1 ≤ c.length) (room : 19 ≤ y.length) :
    ∃ t, Tiles 54 x (c ++ t) ∧ Tiles 54 y t := by
  have s := q.length_eq
  have f := p.length_eq
  simp only [List.length_append] at s f
  by_cases small : x.length ≤ 54
  · have e : x.Perm (c ++ y) := by
      apply List.perm_iff_count.mpr
      intro i
      have h := p.count_eq i
      have g := q.count_eq i
      simp only [List.count_append] at h g ⊢
      omega
    have r : Rich y := dense (l := b) (s := []) (by simpa using v) room
    have l : Tile 54 x (c ++ y) := ⟨e,by rw [← e.length_eq]; exact small,extra c r⟩
    have z : Tile 54 y y := ⟨.refl _,by omega,r⟩
    exact ⟨y,by simpa using Tiles.next l .nil,by simpa using Tiles.next z .nil⟩
  let i := x.take (c.length+18)
  let j := x.drop (c.length+18)
  have size : i.length = c.length + 18 := by
    simp [i,List.length_take,show c.length+18 ≤ x.length by omega]
  have cut : x = i ++ j := (List.take_append_drop _ _).symm
  have next : Uniform (a ++ i ++ j) := by rw [List.append_assoc,← cut]; exact u
  have h : ∀ z, c.count z ≤ i.count z := by
    intro z
    have t := diff_counts v next (by rw [List.length_append]; omega) z
    have g := q.count_eq z
    simp only [List.count_append] at t g
    omega
  obtain ⟨r,e⟩ := extract h
  have piece : (b ++ r).Perm (a ++ i) := by
    have w := q.symm.append_right r
    rw [List.append_assoc] at w
    exact w.trans (e.symm.append_left _)
  have short : r.length ≤ 18 := by
    have t := e.length_eq
    rw [List.length_append] at t
    omega
  have right : (b ++ y).Perm (a ++ i ++ j) := by
    rw [List.append_assoc,← cut]
    exact p.symm
  have spare : 19 ≤ j.length := by
    have := congrArg List.length cut
    rw [List.length_append] at this
    omega
  obtain ⟨t,rh,lh⟩ := weave b (a ++ i) y j r v next right piece short (.inr (by
    have g := e.length_eq
    rw [List.length_append] at g
    omega)) spare
  have rich : Rich i := by
    by_cases w : 19 ≤ i.length
    · exact dense next w
    intro z
    have k := at_cut next z
    have first : a = [] := start.resolve_right (by omega)
    rw [first,List.nil_append] at k
    unfold error at k
    rw [← List.count_pos_iff]
    omega
  have tile : Tile 54 i (c ++ r) :=
    ⟨e,by rw [← e.length_eq]; omega,fun z => e.mem_iff.mp (rich z)⟩
  refine ⟨r ++ t,?_,rh⟩
  rw [cut,← List.append_assoc]
  exact .next tile lh
termination_by x.length + y.length
decreasing_by
  simp only [List.length_drop]
  omega

end Leveling

end
end FourColor.Augment.Local.Port.Height
