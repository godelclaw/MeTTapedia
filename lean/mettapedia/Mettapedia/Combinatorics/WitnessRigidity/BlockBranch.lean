import Mettapedia.Combinatorics.WitnessRigidity.BlockRectangles

/-!
# Completing the product at a branching gate

A live singleton in one child fixes its whole outside word
while testing the other child. At most one child can be the
unique supplier of a required absorber. Fill the other slice
first, then transfer the remaining witness across that slice.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}
variable {P : (node a D E).Out → Prop} {x : D.Out} {y : E.Out}
variable {i : D.Live} {j : E.Live}

theorem Displays.left (p : Displays (node a D E) q P) (d : Formula D)
    (h : Complete (node a D E) P) (u : UniqueAt E y (.inr j))
    (other : q a → ¬ E.Forced a → ∃ x, ∀ v, P (x,v)) :
    Displays D (child a q E) (fun x => P (x,y)) := by
  constructor
  · intro i
    obtain ⟨⟨w,v⟩,m,e⟩ := p.live (.inr (.inr (i,j)))
    obtain ⟨l,r⟩ := (pair_iff (x := D.cut w) (y := E.cut v) i j).mp e
    obtain rfl := u.2 v r
    exact ⟨w,m,l⟩
  rintro _ (rfl|⟨rfl,b,ne⟩)
  · obtain ⟨⟨w,v⟩,m,e⟩ := p.live (.inr (.inl j))
    obtain ⟨l,r⟩ := (right_iff (x := D.cut w) (y := E.cut v) j).mp e
    obtain rfl := u.2 v r
    exact ⟨w,m,l⟩
  obtain ⟨x,g⟩ := other b ne
  obtain ⟨⟨w,v⟩,m,e⟩ := p.forced _ b
  have l := (absorb_iff (x := D.cut w) (y := E.cut v)).mp e
  exact ⟨w,h.cross d m (g _) (g _),l.resolve_right (fun k => ne ⟨v,k⟩)⟩

theorem Displays.right (p : Displays (node a D E) q P) (d : Formula D)
    (h : Complete (node a D E) P) (t : UniqueAt D x (.inr i))
    (other : q a → ¬ D.Forced a → ∃ y, ∀ u, P (u,y)) :
    Displays E (child a q D) (fun y => P (x,y)) := by
  constructor
  · intro j
    obtain ⟨⟨w,v⟩,m,e⟩ := p.live (.inr (.inr (i,j)))
    obtain ⟨l,r⟩ := (pair_iff (x := D.cut w) (y := E.cut v) i j).mp e
    obtain rfl := t.2 w l
    exact ⟨v,m,r⟩
  rintro _ (rfl|⟨rfl,b,ne⟩)
  · obtain ⟨⟨w,v⟩,m,e⟩ := p.live (.inl i)
    obtain ⟨l,r⟩ := (left_iff (x := D.cut w) (y := E.cut v) i).mp e
    obtain rfl := t.2 w l
    exact ⟨v,m,r⟩
  obtain ⟨y,g⟩ := other b ne
  obtain ⟨⟨w,v⟩,m,e⟩ := p.forced _ b
  have r := (absorb_iff (x := D.cut w) (y := E.cut v)).mp e
  exact ⟨v,h.cross d (g _) m (g _),r.resolve_left (fun k => ne ⟨w,k⟩)⟩

theorem Rigid.join (l : Rigid D (child a q E)) (r : Rigid E (child a q D))
    (d : Formula D) (s : Serves (node a D E) q) : Rigid (node a D E) q := by
  obtain ⟨x,i,t⟩ := l.anchor
  obtain ⟨y,j,u⟩ := r.anchor
  refine ⟨⟨_,_,t.both u a⟩,?_⟩
  intro P h p
  by_cases b : q a ∧ ¬ E.Forced a
  · have g := (s.forced _ b.1).absorber.resolve_right b.2
    have right := r.spans (h.right x) (p.right d h t (fun _ m => (m g).elim))
    have left := l.spans (h.left y) (p.left d h u (fun _ _ => ⟨x,right⟩))
    exact h.all d left right
  have left := l.spans (h.left y) (p.left d h u (fun z m => (b ⟨z,m⟩).elim))
  have right := r.spans (h.right x) (p.right d h t (fun _ _ => ⟨y,left⟩))
  exact h.all d left right

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
