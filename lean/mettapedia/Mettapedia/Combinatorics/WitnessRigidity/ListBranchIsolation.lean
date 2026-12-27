import Mettapedia.Combinatorics.WitnessRigidity.ListBranchExtension

/-!
# No third neighbour at any site of a cycle inside a core
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

variable [Fintype V] (full : Exact E univ) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)

include full sym irr

theorem ends (core : Core E s) (nd : (u::v::(p++[w])).Nodup)
    (cycle : Closed E (u::v::(p++[w]))) (b) (hb : b ∈ s) (edge : E u b) :
    b = v ∨ b = w := by
  by_contra no
  have walk : Walk E s u (v::(p++[w])) [] b := by
    refine ⟨hb,by simp,by simpa using nd,?_,?_,?_⟩
    · simpa [Seg] using edge
    · intro i l eq
      have := congrArg List.length eq
      simp at this
    intro _ i j eq
    constructor
    · rintro rfl
      exact no (Or.inl (List.cons.inj eq).1.symm)
    rintro rfl
    have e : (v::p)++[w] = i++[b] := eq
    have last := List.append_inj_right' e (by simp)
    exact no (Or.inr (List.singleton_inj.mp last.symm))
  exact walk.impossible full sym irr core cycle (by simp)

theorem isolated (core : Core E s) (nd : l.Nodup) (long : 3 ≤ l.length)
    (cycle : Closed E l) (v) (hv : v ∈ l.toFinset) :
    ∃ i ∈ l.toFinset, ∃ j ∈ l.toFinset, ∀ k ∈ s, E v k → k = i ∨ k = j := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hv)
  have he : Closed E (v::(q++p)) := cycle.rotate
  have fresh : (v::(q++p)).Nodup := List.nodup_append_comm.mp nd
  obtain ⟨i,t,j,eq⟩ := two_ends (l := q++p) (by
    simp only [List.length_append,List.length_cons] at long ⊢
    omega)
  rw [eq] at he fresh
  have sub (a) (ha : a ∈ i::(t++[j])) : a ∈ (p++v::q).toFinset := by
    rw [← eq] at ha
    simp at ha ⊢
    tauto
  exact ⟨i,sub i (by simp),j,sub j (by simp),ends full sym irr core fresh he⟩

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
