import Mettapedia.Combinatorics.WitnessRigidity.BlockTree

/-!
# Lower bounds for every prescribed branching tree

When both children contain block leaves, every live outcome
forces each child to supply all live outcomes and the neutral
constant. A block-free sibling costs at least one leaf.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}

theorem Diagram.Side.join (l : D.Side a) (r : E.Side a) :
    (node a D E).Side a := by
  obtain ⟨x,nx⟩ := l.neutral
  obtain ⟨y,ny⟩ := r.neutral
  constructor
  · rintro (i|j|⟨i,j⟩)
    · obtain ⟨u,h⟩ := l.active i
      exact ⟨(u,y),(left_iff (x := D.cut u) (y := E.cut y) i).mpr ⟨h,ny⟩⟩
    · obtain ⟨v,h⟩ := r.active j
      exact ⟨(x,v),(right_iff (x := D.cut x) (y := E.cut v) j).mpr ⟨nx,h⟩⟩
    obtain ⟨u,h⟩ := l.active i
    obtain ⟨v,k⟩ := r.active j
    exact ⟨(u,v),(pair_iff (x := D.cut u) (y := E.cut v) i j).mpr ⟨h,k⟩⟩
  exact ⟨(x,y),(neutral_iff (x := D.cut x) (y := E.cut y)).mpr ⟨nx,ny⟩⟩

theorem Diagram.Full.side (h : D.Full) (a : Bool) : D.Side a :=
  ⟨h.active,h.forced _⟩

theorem Diagram.Side.switch (h : D.Side a) (k : D.Side b) (e : a ≠ b) : D.Full := by
  apply h.full
  rcases bool_split b a with rfl|rfl
  · contradiction
  exact k.neutral

theorem Diagram.Active.sides (h : (node a D E).Active)
    (d : Nonempty D.Live) (e : Nonempty E.Live) : D.Side a ∧ E.Side a :=
  ⟨⟨h.left,h.left_forced e⟩,⟨h.right,h.right_forced d⟩⟩

theorem Induces.prices (t : Induces D T) (h : D.Active) (b : Bool) :
    D.c + T.fee b ≤ D.n + 1 ∧ (D.Side b → D.c + T.fee b ≤ D.n) := by
  induction t generalizing b with
  | inner s =>
    refine ⟨by simp [DeMorgan.inner,BlockTree.fee],fun y => ?_⟩
    simpa [BlockTree.fee] using y.lower (.inner s)
  | @left a D E T t u zero ih =>
    have p := (ih h.left b).1
    have := u.nonempty
    simp only [node]
    omega
  | @right a D E T t zero u ih =>
    have p := (ih h.right b).1
    have := t.nonempty
    simp only [node]
    omega
  | @branch a D E T U t u ih ik =>
    obtain ⟨l,r⟩ := h.sides t.live u.live
    have le := (ih h.left a).2 l
    have re := (ik h.right a).2 r
    simp only [node,BlockTree.fee]
    split
    · omega
    next ne =>
      refine ⟨by omega,fun y => ?_⟩
      have q := ((l.join r).switch y ne).lower (.node a t.formula u.formula)
      simp only [node] at q
      omega

theorem Induces.lower (t : Induces D T) (h : D.Full) : T.size + T.extra ≤ D.n := by
  rw [← t.size,T.extra_eq false]
  have := h.lower t.formula
  have := (t.prices h.active false).2 (h.side false)
  omega

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
