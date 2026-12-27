import MettapediaFourColor.LocalPortLevelingRestore

/-!
# One sign assignment simultaneously bounds all prefix sums
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I A : Type} [DecidableEq A]

/-- Every tag occurs evenly often. We can prescribe the parity of the
negative signs independently on each tag. The running sum is at most
three in absolute value, including prefixes that split a pair. -/
theorem flatten (l : List I) (tag : I → A) (d : A → F2) (z : ℤ)
    (p : l.Nodup) (e : EvenTags l tag) (s : Enough l tag d) (init : z = 0 ∨ z = 2) :
    ∃ t, bounded l t z ∧ ∀ a, tally l tag t a = d a := by
  match l with
  | [] =>
    refine ⟨fun _ => 0,fun _ => ?_,fun a => ?_⟩
    · simp; omega
    rw [s a (by simp)]
    simp [tally]
  | [i] =>
    have u := e (tag i)
    simp [tally] at u
  | i :: j :: l =>
    have tail := (List.nodup_cons.mp (List.nodup_cons.mp p).2).2
    by_cases n : tag i = tag j
    · obtain ⟨x,y,h,r⟩ := same_bits (d (tag i)) init
      obtain ⟨f,b,q⟩ := flatten l tag _ _ tail (equal_tail e n) (equal_enough s n) r
      refine attach p init x y f b (fun a => ?_)
      rw [q,← n]
      by_cases a' : tag i = a
      · subst a; simpa using h
      simp [a',Ne.symm a']
    obtain ⟨f,b,q⟩ := flatten l _ _ _ tail (fuse_even e n) (fuse_enough e s n) init
    have r := q (tag i)
    rw [fuse_at n,fused,ite_eq_left rfl] at r
    obtain ⟨x,y,h,u,v⟩ := split_bits _ _ _ _ r
    refine attach p init x y f (by rwa [h,add_zero]) (fun a => ?_)
    by_cases a' : a = tag i
    · subst a; simpa [Ne.symm n] using u
    by_cases b' : a = tag j
    · subst a; simpa [n] using v
    have w := q a
    rw [fuse_other a' b',fused,ite_eq_right a',ite_eq_right b'] at w
    simpa [Ne.symm a',Ne.symm b'] using w
termination_by l.length

end Leveling

end
end FourColor.Augment.Local.Port.Height
