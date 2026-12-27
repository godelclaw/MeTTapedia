import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Two wings of a pentagonal pair share all four central choices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open Ternary

abbrev Site := Fin (9 + 1)
abbrev Rim := Word (9 + 1)

def Away (w : Rim) (i j k : Site) (t : Ink) :=
  w i ≠ t ∧ w j ≠ t ∧ w k ≠ t

/-- A and X are the common neighbours of P and Q.
The side from A through P to X sees five consecutive sites,
with one site shared between its two interior vertices. -/
def Wing (w : Rim) (i j k m n : Site) (a x p : Ink) :=
  ∃ l u : Ink, l ≠ a ∧ l ≠ p ∧ u ≠ x ∧ u ≠ p ∧ l ≠ u ∧
    Away w i j k l ∧ Away w k m n u

def Ready (w : Rim) :=
  ∃ p q a x : Ink, q ≠ p ∧ a ≠ p ∧ a ≠ q ∧ x ≠ p ∧ x ≠ q ∧
    Away w 0 1 2 a ∧ w 6 ≠ x ∧
    Wing w 2 3 4 5 6 a x p ∧ Wing w 0 9 8 7 6 a x q

def triple (i j k : Site) (t : Ink) :=
  Ternary.away 9 (Ternary.mark (k := 9) i t ||| Ternary.mark (k := 9) j t ||| Ternary.mark (k := 9) k t)

def branch (i j k m n : Site) (a x p : Ink) :=
  someOf (Parallel.next a p) fun l =>
  someOf (Parallel.next x p) fun u =>
    if l = u then 0 else triple i j k l &&& triple k m n u

def joined :=
  someOf palette fun p =>
  someOf (Parallel.next p p) fun q =>
  someOf (Parallel.next p q) fun a =>
  someOf (Parallel.next p q) fun x =>
    triple 0 1 2 a &&& Ternary.away 9 (Ternary.mark (k := 9) 6 x) &&&
      branch 2 3 4 5 6 a x p &&& branch 0 9 8 7 6 a x q

variable {w : Rim} (hw : Fixed.Anchored w) (ok : Proper w)
include hw ok

theorem read_triple (i j k : Site) (t : Ink) :
    Seen (triple i j k t) w ↔ Away w i j k t := by
  unfold triple Away
  rw [seen_away,seen_or,seen_or,seen_mark hw ok,seen_mark hw ok,seen_mark hw ok]
  tauto

theorem read_branch (i j k m n : Site) (a x p : Ink)
    (yes : Seen (branch i j k m n a x p) w) : Wing w i j k m n a x p := by
  simp only [branch,seen_some,Parallel.next,List.mem_filter,decide_eq_true_eq] at yes
  obtain ⟨l,⟨_,la,lp⟩,u,⟨_,ux,up⟩,h⟩ := yes
  by_cases eq : l = u
  · simp [eq,Seen,Ternary.Read] at h
  rw [ite_eq_right eq,seen_and,read_triple hw ok,read_triple hw ok] at h
  exact ⟨l,u,la,lp,ux,up,eq,h⟩

omit hw ok in
theorem joined_sound : Ternary.Sound (k := 9) Ready joined := by
  intro t h good yes
  simp only [joined,seen_some,Parallel.next,List.mem_filter,decide_eq_true_eq,seen_and,
    seen_away,seen_mark h good,read_triple h good] at yes
  obtain ⟨p,_,q,⟨_,ne,_⟩,a,⟨_,ap,aq⟩,x,⟨_,xp,xq⟩,⟨⟨ra,rx⟩,l⟩,r⟩ := yes
  exact stop ⟨p,q,a,x,ne,ap,aq,xp,xq,ra,rx,read_branch h good _ _ _ _ _ _ _ _ l,
    read_branch h good _ _ _ _ _ _ _ _ r⟩

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
