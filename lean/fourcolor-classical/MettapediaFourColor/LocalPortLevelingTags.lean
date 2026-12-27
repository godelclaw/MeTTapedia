import MettapediaFourColor.LocalPortZigzagEscape

/-!
# Counting marked positions modulo two, with two tags identified
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I A : Type} [DecidableEq A]

def tally (l : List I) (tag : I → A) (f : I → F2) (a : A) : F2 :=
  (l.map fun i => if tag i = a then f i else 0).sum

def Enough (l : List I) (tag : I → A) (d : A → F2) :=
  ∀ a, (∀ i ∈ l, tag i ≠ a) → d a = 0

def EvenTags (l : List I) (tag : I → A) :=
  ∀ a, tally l tag (fun _ => 1) a = 0

def glue (x y : A) (a : A) := if a = y then x else a

/-- Two original demands become one. The deleted pair will contribute one bit. -/
def fused (x y : A) (d : A → F2) (a : A) :=
  if a = x then d x + d y + 1 else if a = y then 0 else d a

variable {l : List I} {x y : A} {tag : I → A} {f : I → F2}

theorem cons (i : I) (a : A) : tally (i :: l) tag f a =
    (if tag i = a then f i else 0) + tally l tag f a := by
  simp [tally]

theorem unused (e : ∀ i ∈ l, tag i ≠ x) : tally l tag f x = 0 := by
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    rw [cons,ite_eq_right (e i (.head _)),zero_add]
    exact ih fun j h => e j (.tail _ h)

theorem fuse_at (n : x ≠ y) :
    tally l (glue x y ∘ tag) f x = tally l tag f x + tally l tag f y := by
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    rw [cons,cons (tag := tag),cons (tag := tag) (a := y),ih]
    by_cases q : tag i = y
    · simp [Function.comp,glue,q,n.symm,add_left_comm]
    simp [Function.comp,glue,q,add_assoc]

theorem fuse_other {z : A} (u : z ≠ x) (v : z ≠ y) :
    tally l (glue x y ∘ tag) f z = tally l tag f z := by
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    rw [cons,cons (tag := tag),ih]
    by_cases q : tag i = y
    · simp [Function.comp,glue,q,u.symm,v.symm]
    simp [Function.comp,glue,q]

theorem fuse_even {i j : I} (e : EvenTags (i :: j :: l) tag) (n : tag i ≠ tag j) :
    EvenTags l (glue (tag i) (tag j) ∘ tag) := by
  intro z
  by_cases a : z = tag i
  · subst z
    have u := e (tag i)
    have v := e (tag j)
    rw [fuse_at n]
    simp only [cons,n,n.symm,ite_true,ite_false,zero_add] at u v
    exact (by decide +kernel : ∀ p q : F2, 1 + p = 0 → 1 + q = 0 → p + q = 0) _ _ u v
  by_cases b : z = tag j
  · subst z
    apply unused
    intro k _
    simp only [Function.comp_apply,glue]
    split <;> assumption
  rw [fuse_other a b]
  simpa only [cons,Ne.symm a,Ne.symm b,ite_false,zero_add] using e z

end Leveling

end
end FourColor.Augment.Local.Port.Height
