import MettapediaFourColor.LocalPortZigzagPlan

/-!
# Every sufficiently long stack realizes any permutation with all three colours
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {l r : Ribbon} {n : ℕ}

theorem order (s : Ribbon) (u : Rich (s ++ l)) (p : l.Perm r) :
    Plan (r.length.choose 2) (s ++ l) (s ++ r) := by
  induction r generalizing l s with
  | nil =>
    have : l = [] := List.eq_nil_of_length_eq_zero p.length_eq
    subst l
    exact Plan.zero _
  | cons a r ih =>
    obtain ⟨i,j,rfl⟩ := List.append_of_mem (p.mem_iff.mpr List.mem_cons_self)
    have e : (i ++ j).Perm r := (List.perm_middle.symm.trans p).cons_inv
    have q := pull (s := s) (l := i) (a := a) (r := j) (by rwa [List.append_assoc])
    rw [List.append_assoc] at q
    have t : Rich (s ++ [a] ++ (i ++ j)) := by
      intro x
      simpa only [List.append_assoc,List.singleton_append] using q.perm.mem_iff.mp (u x)
    have z := ih (s ++ [a]) t e
    simp only [List.append_assoc,List.singleton_append] at z
    have b := e.length_eq
    rw [List.length_append] at b
    rw [List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
    exact (q.pad (show i.length ≤ r.length by omega)).then_do z

theorem even_layers (u : Rich l) (p : l.Perm r) (large : r.length.choose 2 ≤ n) :
    Passage (2*n) l r := by
  let k := r.length - n % r.length
  have pos : 0 < r.length := List.length_pos_of_mem (p.mem_iff.mp (u 0))
  have undo : (r.rotate k).rotate n = r := by
    rw [← List.rotate_mod _ n,List.length_rotate,List.rotate_rotate,
      Nat.sub_add_cancel (Nat.mod_lt n pos).le,List.rotate_length]
  have z := order [] (by simpa using u : Rich ([] ++ l)) (p.trans (r.rotate_perm k).symm)
  simp only [List.nil_append,List.length_rotate] at z
  exact undo ▸ (show Passage (2*n) l ((r.rotate k).rotate n) from z.pad large)

theorem mixing (u : Rich l) (p : l.Perm r) (large : r.length * (r.length - 1) ≤ n) :
    Passage n l r := by
  have h : r.length.choose 2 ≤ n/2 := by rw [Nat.choose_two_right]; omega
  by_cases even : n = 2 * (n/2)
  · exact even.symm ▸ even_layers u p h
  obtain ⟨w,z⟩ := run l
  have t := even_layers (fun a => z.perm.mem_iff.mp (u a) : Rich w) (z.perm.symm.trans p) h
  convert Passage.step z t using 1
  omega

end Zigzag

end
end FourColor.Augment.Local.Port.Height
