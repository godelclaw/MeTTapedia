import Mettapedia.Combinatorics.WitnessRigidity.BlockControls

/-!
# Additive costs on a fiber of a sibling

Test one child on all rows, then test the other using just
rows that give the first child's distinguished live outcome.
A required absorber lets its supplier go first.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}

def pairedOut (a : Bool) (p : X → D.Out) (q : X → E.Out) :
    X → (node a D E).Out := fun x => (p x,q x)

theorem RealizesLive.left (h : RealizesLive (node a D E) (pairedOut a p q) W)
    (j : E.Live) : RealizesLive D p (Fiber E q W j) ∧ Supplies D p (Fiber E q W j) (!a) := by
  constructor
  · intro i
    obtain ⟨x,hx,e⟩ := h (.inr (.inr (i,j)))
    have eq := (pair_iff (x := D.cut (p x)) (y := E.cut (q x)) i j).mp e
    exact ⟨x,⟨hx,eq.2⟩,eq.1⟩
  obtain ⟨x,hx,e⟩ := h (.inr (.inl j))
  have eq := (right_iff (x := D.cut (p x)) (y := E.cut (q x)) j).mp e
  exact ⟨x,⟨hx,eq.2⟩,eq.1⟩

theorem RealizesLive.right (h : RealizesLive (node a D E) (pairedOut a p q) W)
    (i : D.Live) : RealizesLive E q (Fiber D p W i) ∧ Supplies E q (Fiber D p W i) (!a) := by
  constructor
  · intro j
    obtain ⟨x,hx,e⟩ := h (.inr (.inr (i,j)))
    have eq := (pair_iff (x := D.cut (p x)) (y := E.cut (q x)) i j).mp e
    exact ⟨x,⟨hx,eq.1⟩,eq.2⟩
  obtain ⟨x,hx,e⟩ := h (.inl i)
  have eq := (left_iff (x := D.cut (p x)) (y := E.cut (q x)) i).mp e
  exact ⟨x,⟨hx,eq.1⟩,eq.2⟩

theorem RealizesLive.widen (h : RealizesLive D p (Fiber E q W j))
    (s : Supplies D p (Fiber E q W j) b) :
    RealizesLive D p W ∧ Supplies D p W b := by
  obtain ⟨x,hx,e⟩ := s
  refine ⟨fun i => ?_,x,hx.1,e⟩
  obtain ⟨y,hy,g⟩ := h i
  exact ⟨y,hy.1,g⟩

theorem Controls.join_probes (l : Controls D T p A) (r : Controls E U q B)
    (h : RealizesLive D p W) (s : Supplies D p W (!a))
    (g : ∀ i, RealizesLive E q (Fiber D p W i) ∧ Supplies E q (Fiber D p W i) (!a))
    (sub : A ⊆ C) (sub' : B ⊆ C) :
    Probes C W (T.size + T.fee a + (U.size + U.fee a)) ∧
    (Supplies D p W a → Probes C W (T.size + U.size + 1)) := by
  obtain ⟨i,fixed⟩ := l.anchor
  have x := (l.prices h).2 a s
  have y := (r.prices (g i).1).2 a (g i).2
  have inc : Fiber D p W i ⊆ W := fun _ hx => hx.1
  have agree : ∀ x ∈ Fiber D p W i, ∀ y ∈ Fiber D p W i, Agree A x y :=
    fun x hx y hy => fixed x y hx.2 hy.2
  refine ⟨x.append y inc agree sub sub',fun b => ?_⟩
  exact ((l.information h b s).append y inc agree sub sub').limit (by omega)

theorem Controls.branch (l : Controls D T p A) (r : Controls E U q B) (a : Bool) :
    Controls (node a D E) (.fork a T U) (pairedOut a p q) (A ∪ B) := by
  obtain ⟨i,u⟩ := l.anchor
  obtain ⟨j,v⟩ := r.anchor
  refine ⟨.branch a l.tree r.tree,?_,⟨.inr (.inr (i,j)),?_⟩,?_⟩
  · intro x y g
    exact congrArg₂ (step a) (l.read x y (fun f m => g f (.inl m)))
      (r.read x y (fun f m => g f (.inr m)))
  · intro x y hx hy
    have e := (pair_iff (x := D.cut (p x)) (y := E.cut (q x)) i j).mp hx
    have k := (pair_iff (x := D.cut (p y)) (y := E.cut (q y)) i j).mp hy
    rintro f (m|m)
    · exact u x y e.1 k.1 f m
    exact v x y e.2 k.2 f m
  intro W h
  obtain ⟨lh,ls⟩ := (h.left j).1.widen (h.left j).2
  have z := l.join_probes r lh ls h.right (Set.subset_union_left (t := B))
    Set.subset_union_right
  refine ⟨z.1,fun b k => ?_⟩
  simp only [BlockTree.size,BlockTree.fee]
  split
  · exact z.1.limit (by omega)
  next ne =>
    have e : (!b) = a := by cases b <;> cases a <;> simp_all
    rw [e] at k
    have aux : Probes (A ∪ B) W (T.size + U.size + 1) := by
      obtain ⟨x,m,f⟩ := k
      rcases (absorb_iff (x := D.cut (p x)) (y := E.cut (q x))).mp f with x'|x'
      · exact z.2 ⟨x,m,x'⟩
      obtain ⟨rh,rs⟩ := (h.right i).1.widen (h.right i).2
      have z' := r.join_probes l rh rs h.left
        (Set.subset_union_right (s := A)) Set.subset_union_left
      rw [add_comm T.size U.size]
      exact z'.2 ⟨x,m,x'⟩
    by_cases zero : T.fee a + U.fee a = 0
    · exact aux.limit (by omega)
    exact z.1.limit (by omega)

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
