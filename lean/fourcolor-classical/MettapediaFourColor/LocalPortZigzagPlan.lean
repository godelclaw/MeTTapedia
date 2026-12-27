import MettapediaFourColor.LocalPortZigzagBack

/-!
# One pair of rings per adjacent exchange
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

inductive Passage : ℕ → Ribbon → Ribbon → Prop
  | nil (l) : Passage 0 l l
  | step {n l r s} (h : Row l r) (u : Passage n r s) : Passage (n+1) l s

/-- After two rings the indexing moves one place, even on an idle move. -/
def Plan (n : ℕ) (l r : Ribbon) := Passage (2*n) l (r.rotate n)

variable {l r s t : Ribbon} {n m : ℕ} {a b : Colour}

theorem Passage.perm (p : Passage n l r) : l.Perm r := by
  induction p with
  | nil => exact .refl _
  | step h _ ih => exact h.perm.trans ih

theorem Passage.rotate (p : Passage n l r) (k : ℕ) :
    Passage n (l.rotate k) (r.rotate k) := by
  induction p with
  | nil => exact .nil _
  | step h _ ih => exact .step (h.rotate _) ih

theorem Passage.then_do (p : Passage n l r) (q : Passage m r s) :
    Passage (n+m) l s := by
  induction p with
  | nil => simpa
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih q)

theorem Meet.plan (p : Meet l r) : Plan 1 l r := by
  obtain ⟨_,u,v⟩ := p
  exact .step u (.step v.reverse (.nil _))

theorem Plan.zero (l : Ribbon) : Plan 0 l l := by
  simp only [Plan,Nat.mul_zero,List.rotate_zero]
  exact .nil _

theorem Plan.perm (p : Plan n l r) : l.Perm r :=
  (Passage.perm p).trans (r.rotate_perm n)

theorem Plan.then_do (p : Plan n l r) (q : Plan m r s) :
    Plan (n+m) l s := by
  unfold Plan at *
  have h := p.then_do (q.rotate n)
  rw [List.rotate_rotate,Nat.add_comm m n,← Nat.mul_add] at h
  exact h

theorem Plan.pad (p : Plan n l r) (u : n ≤ m) : Plan m l r := by
  induction u with
  | refl => exact p
  | step _ ih => exact ih.then_do (stay _).plan

theorem pull (u : Rich (s ++ l ++ a :: r)) :
    Plan l.length (s ++ l ++ a :: r) (s ++ a :: (l ++ r)) := by
  induction l generalizing s with
  | nil => simpa using Plan.zero (s ++ a :: r)
  | cons b l ih =>
    have w : Rich (s ++ [b] ++ l ++ a :: r) := by simpa [List.append_assoc] using u
    have q := ih w
    simp only [List.append_assoc,List.singleton_append] at q
    rw [List.length_cons,List.append_assoc,List.cons_append]
    refine q.then_do (adjacent ?_).plan
    exact fun i => q.perm.mem_iff.mp (by simpa [List.append_assoc] using u i)

end Zigzag

end
end FourColor.Augment.Local.Port.Height
