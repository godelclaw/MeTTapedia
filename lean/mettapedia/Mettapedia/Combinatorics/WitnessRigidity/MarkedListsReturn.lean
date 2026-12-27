import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsPins

/-!
# A marked vertex cannot reach a cycle in a universally extendible graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

open CycleLists ListObstruction ListBranch
variable {p q r : List V}

theorem Extend.bridge (h : Extend E A) (mu : u ∈ A)
    (path : Seg E u p v) (loop : Seg E v q v) (long : 2 ≤ q.length)
    (clean : (u::v::(p++q)).Nodup) : False := by
  obtain ⟨hu,vs⟩ := List.nodup_cons.mp clean
  obtain ⟨hv,good⟩ := List.nodup_cons.mp vs
  obtain ⟨np,nq,pq⟩ := nodup_join.mp good
  obtain ⟨b,banned⟩ := path.some np 0
  obtain ⟨c,bc,_⟩ := third b b
  obtain ⟨d,cd,bd⟩ := third c b
  have all := (banned.rule.join (loop.any nq long c c).forbid pq).exclude hv d
  apply h.blocked mu hu (a := 0)
  apply all.implies
  rintro y ⟨⟨deny,hc⟩,hd⟩ e
  exact deny e (remaining bc.symm bd hc.symm hd.symm cd.symm)

theorem Extend.fresh (h : Extend E A) (mu : u ∈ A) (irr : ∀ i, ¬E i i)
    (path : Seg E u p v) (nd : (u::p).Nodup) (line : Straight (u::p) v) :
    v ∉ u::p := by
  intro old
  rcases List.mem_cons.mp old with rfl | inside
  · have len := ListBranch.length (l := []) irr path line
    obtain ⟨hu,np⟩ := List.nodup_cons.mp nd
    exact h.blocked mu hu (path.any np len 0 0).forbid
  obtain ⟨i,j,rfl⟩ := List.append_of_mem inside
  obtain ⟨left,right⟩ := cut path
  have straight : Straight ((u::i)++v::j) v := line
  exact h.bridge mu left right (ListBranch.length irr right straight)
    ((List.perm_middle.cons u).nodup nd)

theorem next (core : ∀ i ∈ s, ¬Step E A s i) (hv : v ∈ s) (out : v ∉ A)
    (l : List V) : ∃ w ∈ s, E v w ∧ Straight (l++[v]) w := by
  have branch : ∀ b, ∃ w ∈ s, E v w ∧ w ≠ b := by
    intro b
    by_contra! no
    apply core v hv
    refine ⟨?_,fun m => (out m).elim⟩
    exact fun i hi e j hj f => (no i hi e).trans (no j hj f).symm
  obtain ⟨w,hw,edge,ne⟩ := branch (l.reverse.headD v)
  refine ⟨w,hw,edge,fun i p eq => ne ?_⟩
  have flip := congrArg List.reverse eq
  simp at flip
  simp [flip.2]

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
