import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsPaths

/-!
# A mark belongs to a tree component containing no other mark
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

open CycleLists ListObstruction ListBranch
variable {p q r : List V}
open Relation

theorem core_no_leaf (c : Core E t) (hv : v ∈ t) (sub : t ⊆ s) : ¬Leaf E s v := by
  obtain ⟨i,hi,ei,_⟩ := c v hv v
  obtain ⟨j,hj,ej,ne⟩ := c v hv i
  exact fun leaf => ne (leaf j (sub hj) ej i (sub hi) ei)

variable (sym : Std.Symm E)
include sym

theorem Safe.no_path (h : Safe E A) (mu : u ∈ A)
    (path : Seg E u p v) (nd : ((u::p)++[v]).Nodup)
    (c : Core E t) (bad : v ∈ A ∨ v ∈ t) : False := by
  let s := ((u::p)++[v]).toFinset ∪ t
  have sub : ∀ i ∈ (u::p)++[v], i ∈ s := fun i m => mem_union_left _ (List.mem_toFinset.mpr m)
  have st : t ⊆ s := subset_union_right
  obtain ⟨⟨a,ha,ea⟩,b,hb,eb⟩ := endpoints sym path sub
  refine h s ?_ u (sub _ List.mem_cons_self) mu
  intro i hi step
  rcases mem_union.mp hi with m | m
  · rcases List.mem_append.mp (List.mem_toFinset.mp m) with l | r
    · rcases List.mem_cons.mp l with rfl | l
      · exact step.2 mu a ha ea
      exact inside sym path nd sub l step.1
    rw [List.mem_singleton.mp r] at step
    rcases bad with mark | mem
    · exact step.2 mark b hb eb
    exact core_no_leaf c mem st step.1
  exact core_no_leaf c m st step.1

theorem Safe.separated (h : Safe E A) : Separated E A := by
  intro u mu v walk
  rcases simple walk with rfl | ⟨p,hp,np⟩
  · refine ⟨fun _ => rfl,fun t c mem => ?_⟩
    exact h t (fun _ m step => core_no_leaf c m Subset.rfl step.1) u mem mu
  exact ⟨fun mv => (h.no_path sym mu hp np (t := ∅) (by simp [Core]) (.inl mv)).elim,
    fun _ c mem => h.no_path sym mu hp np c (.inr mem)⟩

theorem loop_core (path : Seg E v p v) (nd : (v::p).Nodup) (len : 2 ≤ p.length) :
    Core E (v::p).toFinset := by
  intro u hu b
  obtain ⟨i,hi,j,hj,diff,first,last,_⟩ :=
    neighbours nd (by rw [List.length_cons]; omega) path path u (List.mem_toFinset.mp hu)
  by_cases e : i = b
  · exact ⟨j,List.mem_toFinset.mpr hj,sym.symm _ _ last,e ▸ diff.symm⟩
  exact ⟨i,List.mem_toFinset.mpr hi,first,e⟩

theorem Separated.clear (h : Separated E A) (irr : ∀ i, ¬E i i) : Clear E A := by
  intro u mu p v path nd line
  obtain ⟨single,away⟩ := h u mu v (reach path)
  have fresh : v ∉ u::p := by
    intro old
    rcases List.mem_cons.mp old with rfl | inside
    · exact away _ (loop_core sym path nd (ListBranch.length (l := []) irr path line)) (by simp)
    obtain ⟨i,j,rfl⟩ := List.append_of_mem inside
    have back := (cut path).2
    have straight : Straight ((u::i)++v::j) v := line
    have clean := (nodup_join.mp (show ((u::i)++v::j).Nodup from nd)).2.1
    exact away _ (loop_core sym back clean (ListBranch.length irr back straight)) (by simp)
  exact ⟨fresh,fun mv => fresh (List.mem_cons.mpr (.inl (single mv)))⟩

theorem safe_iff (irr : ∀ i, ¬E i i) : Safe E A ↔ Separated E A :=
  ⟨fun h => h.separated sym,fun h => (h.clear sym irr).safe⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
