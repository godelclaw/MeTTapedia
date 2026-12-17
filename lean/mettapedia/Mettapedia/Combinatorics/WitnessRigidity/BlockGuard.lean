import Mettapedia.Combinatorics.WitnessRigidity.BlockBranch

/-!
# Essential guards in an optimal tree

A block-free sibling must cost one outside leaf.
Every required live outcome selects its neutral setting.
A demanded absorber needs the other setting.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}
variable {P : (node a D E).Out → Prop} {x : D.Out} {y : E.Out}

structure Toggle (E : Diagram) (a : Bool) (x y : E.Out) : Prop where
  keep : UniqueAt E x (.inl (!a))
  kill : UniqueAt E y (.inl a)
  only : ∀ v, v = x ∨ v = y

theorem toggle_exists (e : Formula E) (z : E.c = 0) (n : E.n = 1) (a : Bool) :
    ∃ x y, Toggle E a x y := by
  have empty : ¬ Nonempty E.Live := by simp [e.positive,z]
  have onto : E.Full := by
    rintro (b|i)
    · exact force_guard e z b
    exact (empty ⟨i⟩).elim
  have inj := ((Fintype.bijective_iff_surjective_and_card E.cut).mpr
    ⟨onto,by rw [env_card e,e.code_card,z,n]; decide⟩).1
  obtain ⟨x,u⟩ := onto.forced (!a)
  obtain ⟨y,v⟩ := onto.forced a
  refine ⟨x,y,⟨u,fun w t => inj (t.trans u.symm)⟩,⟨v,fun w t => inj (t.trans v.symm)⟩,?_⟩
  intro w
  rcases h : E.cut w with b|i
  · rcases bool_split a b with rfl|rfl
    · exact .inr (inj (h.trans v.symm))
    exact .inl (inj (h.trans u.symm))
  exact (empty ⟨i⟩).elim

theorem Rigid.guard_right (l : Rigid D (dropAt q a)) (d : Formula D)
    {u v : E.Out} (t : Toggle E a u v) (b : q a) (m : ¬ D.Forced a) :
    Rigid (node a D E) q := by
  obtain ⟨x,i,r⟩ := l.anchor
  refine ⟨⟨(x,u),.inl i,(left_iff (x := D.cut x) (y := E.cut u) i).mpr
    ⟨r.1,t.keep.1⟩,?_⟩,?_⟩
  · rintro ⟨w,z⟩ e
    have k := (left_iff (x := D.cut w) (y := E.cut z) i).mp e
    exact Prod.ext (r.2 _ k.1) (t.keep.2 _ k.2)
  intro P h p
  have keep : ∀ w, P (w,u) := by
    apply l.spans (h.left u)
    constructor
    · intro j
      obtain ⟨⟨w,z⟩,g,e⟩ := p.live (.inl j)
      have k := (left_iff (x := D.cut w) (y := E.cut z) j).mp e
      obtain rfl := t.keep.2 z k.2
      exact ⟨w,g,k.1⟩
    rintro _ ⟨b',rfl⟩
    obtain ⟨⟨w,z⟩,g,e⟩ := p.forced _ b'
    have k := (neutral_iff (x := D.cut w) (y := E.cut z)).mp e
    obtain rfl := t.keep.2 z k.2
    exact ⟨w,g,k.1⟩
  obtain ⟨⟨w,z⟩,g,e⟩ := p.forced _ b
  have k := (absorb_iff (x := D.cut w) (y := E.cut z)).mp e
  obtain rfl := t.kill.2 z (k.resolve_left (fun j => m ⟨w,j⟩))
  apply h.all (x := w) d keep
  intro y
  rcases t.only y with rfl|rfl
  · exact keep _
  exact g

theorem Rigid.guard_left (r : Rigid E (dropAt q a)) (d : Formula D)
    {u v : D.Out} (t : Toggle D a u v) (b : q a) (m : ¬ E.Forced a) :
    Rigid (node a D E) q := by
  obtain ⟨y,j,l⟩ := r.anchor
  refine ⟨⟨(u,y),.inr (.inl j),(right_iff (x := D.cut u) (y := E.cut y) j).mpr
    ⟨t.keep.1,l.1⟩,?_⟩,?_⟩
  · rintro ⟨w,z⟩ e
    have k := (right_iff (x := D.cut w) (y := E.cut z) j).mp e
    exact Prod.ext (t.keep.2 _ k.1) (l.2 _ k.2)
  intro P h p
  have keep : ∀ z, P (u,z) := by
    apply r.spans (h.right u)
    constructor
    · intro i
      obtain ⟨⟨w,z⟩,g,e⟩ := p.live (.inr (.inl i))
      have k := (right_iff (x := D.cut w) (y := E.cut z) i).mp e
      obtain rfl := t.keep.2 w k.1
      exact ⟨z,g,k.2⟩
    rintro _ ⟨b',rfl⟩
    obtain ⟨⟨w,z⟩,g,e⟩ := p.forced _ b'
    have k := (neutral_iff (x := D.cut w) (y := E.cut z)).mp e
    obtain rfl := t.keep.2 w k.1
    exact ⟨z,g,k.2⟩
  obtain ⟨⟨w,z⟩,g,e⟩ := p.forced _ b
  have k := (absorb_iff (x := D.cut w) (y := E.cut z)).mp e
  obtain rfl := t.kill.2 w (k.resolve_right (fun i => m ⟨z,i⟩))
  apply h.all (y := z) d _ keep
  intro x
  rcases t.only x with rfl|rfl
  · exact keep _
  exact g

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
