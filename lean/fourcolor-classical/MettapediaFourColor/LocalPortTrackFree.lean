import MettapediaFourColor.LocalPortTrackCircle

/-!
# A free list at each position of a bipartite cycle
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen.Track
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Fin.NatCast
variable {C : Type} {n : ℕ} {B : Fin (n + 1) → C → Prop}

theorem fresh (choice : ∀ i c, ∃ d, B i d ∧ c ≠ d)
    {i : Fin (n + 1)} {c : C} (here : B (next i) c) (before : ¬B i c) :
    ∃ r, Solves next B r := by
  choose pick pick_ok diff using choice
  let a := next i
  let r (j : ℕ) := Nat.rec (motive := fun _ => C) c
    (fun k last => pick (next^[k+1] a) last) j
  have ok : ∀ j, B (next^[j] a) (r j) := by
    rintro (_|j)
    · exact here
    exact pick_ok _ _
  refine close (p := r) (a := a) (fun j _ => ok j) (fun j _ => diff _ _) ?_
  have last : next^[n] a = i :=
    (Function.iterate_succ_apply next n i).symm.trans
      ((Function.iterate_succ_apply' next n i).trans (back i))
  have b := ok n
  rw [last] at b
  intro e
  exact before ((show r n = c from e) ▸ b)

theorem uniform (sub : ∀ i c, B (next i) c → B i c)
    {c : C} {a : Fin (n + 1)} (ok : B a c) (i : Fin (n + 1)) : B i c := by
  have pull (k : ℕ) : B (next^[k] i) c → B i c := by
    induction k with
    | zero => exact id
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun q => ih (sub _ _ q)
  apply pull (a-i).val
  rwa [advance,Fin.cast_val_eq_self,add_sub_cancel]

theorem free (choice : ∀ i c, ∃ d, B i d ∧ c ≠ d)
    (somewhere : ∃ c, B 0 c)
    (bip : ∃ p : Fin (n + 1) → Bool, ∀ i, p i ≠ p (next i)) :
    ∃ r, Solves next B r := by
  by_cases sub : ∀ i c, B (next i) c → B i c
  · obtain ⟨x,hx⟩ := somewhere
    obtain ⟨y,hy,d⟩ := choice 0 x
    obtain ⟨p,hp⟩ := bip
    refine ⟨fun i => if p i then x else y,fun i => ?_⟩
    have e := hp i
    have a := uniform sub hx i
    have b := uniform sub hy i
    cases t : p i <;> cases u : p (next i) <;> simp_all only [Bool.false_eq_true,
      Bool.true_eq_false,ite_false,ite_true,ne_eq,not_true_eq_false,not_false_eq_true,
      and_self, Ne.symm d]
  push Not at sub
  obtain ⟨i,c,h,e⟩ := sub
  exact fresh choice h e

end
end FourColor.Augment.Local.Port.Vertex.Widen.Track
