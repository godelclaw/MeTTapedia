import MettapediaFourColor.LocalPortLevelingFlexible

/-!
# Running the same number of ring pairs in parallel
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

inductive Stages : ℕ → Ribbon → Ribbon → Prop
  | nil (l) : Stages 0 l l
  | step {n l r s} : Flexible l r → Stages n r s → Stages (n+1) l s

variable {l r s t : Ribbon} {m n : ℕ} {a : Colour}

theorem Stages.link (p : Stages n l r) (q : Stages n s t) :
    Stages n (l ++ s) (r ++ t) := by
  induction p generalizing s with
  | nil => cases q; exact .nil _
  | step h _ ih =>
    cases q with
    | step z y => exact .step (h.link z) (ih y)

theorem Stages.then_do (p : Stages n l r) (q : Stages m r s) : Stages (n+m) l s := by
  induction p with
  | nil => simpa
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih q)

theorem Stages.symm (p : Stages n l r) : Stages n r l := by
  induction p with
  | nil => exact .nil _
  | step h _ ih => exact ih.then_do (.step h.symm (.nil _))

theorem Stages.plan (p : Stages n l r) : Plan n l r := by
  induction p with
  | nil => exact .zero _
  | step h _ ih => rw [Nat.add_comm]; exact h.close.plan.then_do ih

theorem Stages.pad (p : Stages n l r) (u : n ≤ m) (h : Rich r) : Stages m l r := by
  induction u with
  | refl => exact p
  | step _ ih => exact ih.then_do (.step (idle h) (.nil _))

theorem Stages.wait (h : Rich l) (n) : Stages n l l := (Stages.nil l).pad (Nat.zero_le n) h

theorem extra (s : Ribbon) (u : Rich l) : Rich (s ++ l) :=
  fun i => List.mem_append.mpr (.inr (u i))

theorem move (u : Rich r) :
    Stages l.length (s ++ l ++ a :: r) (s ++ a :: (l ++ r)) := by
  induction l generalizing s with
  | nil => simpa using Stages.nil (s ++ a :: r)
  | cons b l ih =>
    have q := ih (s := s ++ [b])
    simp only [List.append_assoc,List.singleton_append] at q
    rw [List.length_cons,List.append_assoc,List.cons_append]
    exact q.then_do (.step ((exchange (extra l u)).prepend _) (.nil _))

theorem sorting (s : Ribbon) (u : Rich t) (p : l.Perm r) :
    Stages (r.length.choose 2) (s ++ l ++ t) (s ++ r ++ t) := by
  induction r generalizing l s with
  | nil =>
    have : l = [] := List.eq_nil_of_length_eq_zero p.length_eq
    subst l; exact .nil _
  | cons a r ih =>
    obtain ⟨i,j,rfl⟩ := List.append_of_mem (p.mem_iff.mpr List.mem_cons_self)
    have e : (i ++ j).Perm r := (List.perm_middle.symm.trans p).cons_inv
    have q := move (s := s) (l := i) (a := a) (extra j u)
    have z := ih (s ++ [a]) e
    simp only [List.append_assoc,List.cons_append] at z q ⊢
    have b := e.length_eq
    rw [List.length_append] at b
    rw [List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
    exact (q.pad (show i.length ≤ r.length by omega)
      (extra s (extra [a] (extra i (extra j u))))).then_do z

end Leveling

end
end FourColor.Augment.Local.Port.Height
