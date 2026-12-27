import Mettapedia.Combinatorics.WitnessRigidity.ForestCutLeaf

/-!
# A subgraph with minimum degree two gives a simple closed walk
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {s : Finset V}

def Circuit (E : V → V → Prop) :=
  ∃ (a b : V) (t : List V), t ≠ [] ∧ (a::b::t).Nodup ∧
    ((a::b::t)++[a]).IsChain E

def Core (E : V → V → Prop) (s : Finset V) :=
  ∀ v ∈ s, ∀ b, ∃ u ∈ s, E v u ∧ u ≠ b

theorem core (bad : ¬Forest E) : ∃ s : Finset V, s.Nonempty ∧ Core E s := by
  unfold Forest Leaf at bad
  push Not at bad
  obtain ⟨s,ne,fail⟩ := bad
  refine ⟨s,ne,?_⟩
  intro v hv b
  obtain ⟨u,hu,eu,w,hw,ew,diff⟩ := fail v hv
  by_cases e : u = b
  · exact ⟨w,hw,ew,e ▸ diff.symm⟩
  exact ⟨u,hu,eu,e⟩

theorem Core.close (h : Core E s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (v : V) (l : List V) (mem : ∀ i ∈ v::l, i ∈ s)
    (fresh : (v::l).Nodup) (chain : (v::l).IsChain E) : Circuit E := by
  obtain ⟨u,hu,e,ne⟩ := h v (mem v List.mem_cons_self) (l.headD v)
  by_cases old : u ∈ l
  · cases l with
    | nil => simp at old
    | cons b l =>
      obtain ⟨p,q,eq⟩ := List.append_of_mem ((List.mem_cons.mp old).resolve_left ne)
      let t := p ++ [u]
      have r : v::b::l = (v::b::t)++q := by simp [t,eq]
      rw [r] at fresh chain
      refine ⟨v,b,t,by simp [t],(List.nodup_append.mp fresh).1,?_⟩
      change (((v::b::p)++[u])++[v]).IsChain E
      rw [List.append_assoc,List.singleton_append]
      exact List.isChain_append_cons_cons.mpr ⟨chain.left_of_append,sym.symm _ _ e,by simp⟩
  have diff : u ≠ v := fun eq => irr _ (eq ▸ e)
  have add : ∀ i ∈ u::v::l, i ∈ s := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact hu
    exact mem i m
  exact h.close sym irr u (v::l) add (List.nodup_cons.mpr
    ⟨by simp [diff,old],fresh⟩) (List.isChain_cons_cons.mpr ⟨sym.symm _ _ e,chain⟩)
termination_by s.card - (v::l).length
decreasing_by
  have nd : (u::v::l).Nodup := List.nodup_cons.mpr ⟨by simp [diff,old],fresh⟩
  have le : (u::v::l).toFinset.card ≤ s.card := card_le_card fun i hi => add i
    (List.mem_toFinset.mp hi)
  rw [List.toFinset_card_of_nodup nd,List.length_cons] at le
  rw [List.length_cons]
  omega

theorem circuit (bad : ¬Forest E) (sym : Std.Symm E) (irr : ∀ i, ¬E i i) :
    Circuit E := by
  obtain ⟨s,⟨v,hv⟩,h⟩ := core bad
  exact h.close sym irr v [] (by simpa) (by simp) (by simp)

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
