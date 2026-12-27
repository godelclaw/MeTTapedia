import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphClosed

/-!
# A simple circuit in a graph of maximum degree two is an isolated component
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}
variable {l p q : List V}

def Thin (E : V → V → Prop) (s : Finset V) :=
  ∀ v ∈ s, ∀ i ∈ s, E v i → ∀ j ∈ s, E v j → i ≠ j →
    ∀ k ∈ s, E v k → k = i ∨ k = j

theorem two_ends (len : 2 ≤ l.length) : ∃ a t b, l = a::(t++[b]) := by
  cases l with
  | nil => simp at len
  | cons a t =>
    have ne : t.reverse ≠ [] := by
      intro e
      simp only [List.reverse_eq_nil_iff] at e
      simp [e] at len
    obtain ⟨b,p,e⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨a,p.reverse,b,by rw [← List.reverse_cons,← e,List.reverse_reverse]⟩

theorem Closed.around (h : Closed E (v::(u::(p++[w])))) : E v u ∧ E w v := by
  rw [Closed] at h
  have first := (List.isChain_cons_cons.mp (show (v::u::((p++[w])++[v])).IsChain E from h)).1
  change (((v::u::p)++[w])++[v]).IsChain E at h
  rw [List.append_assoc,List.singleton_append,List.isChain_append_cons_cons] at h
  exact ⟨first,h.2.1⟩

theorem neighbours (nd : l.Nodup) (long : 3 ≤ l.length)
    (h : Closed E l) (d : Closed F l) (v) (mem : v ∈ l) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ E v i ∧ E j v ∧ F v i ∧ F j v := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
  have he : Closed E (v::(q++p)) := h.rotate
  have hf : Closed F (v::(q++p)) := d.rotate
  have fresh : (v::(q++p)).Nodup := List.nodup_append_comm.mp nd
  obtain ⟨i,t,j,eq⟩ := two_ends (l := q++p) (by
    simp only [List.length_append,List.length_cons] at long ⊢
    omega)
  rw [eq] at he hf fresh
  have sub (a) (ha : a ∈ i::(t++[j])) : a ∈ p++v::q := by
    rw [← eq] at ha
    simp at ha ⊢
    tauto
  have ne : i ≠ j := by
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_cons.mp fresh).2).1 (by simp)
  exact ⟨i,sub _ (by simp),j,sub _ (by simp),ne,he.around.1,he.around.2,
    hf.around.1,hf.around.2⟩

theorem Thin.control (thin : Thin E s) (sym : Std.Symm E) (nd : l.Nodup)
    (long : 3 ≤ l.length) (h : Closed E l) (d : Closed F l) (sub : l.toFinset ⊆ s)
    (v) (hv : v ∈ l.toFinset) (k) (hk : k ∈ s) (e : E v k) :
    k ∈ l.toFinset ∧ (F v k ∨ F k v) := by
  obtain ⟨i,hi,j,hj,diff,first,last,left,right⟩ :=
    neighbours nd long h d v (List.mem_toFinset.mp hv)
  have a := List.mem_toFinset.mpr hi
  have b := List.mem_toFinset.mpr hj
  rcases thin v (sub hv) i (sub a) first j (sub b) (sym.symm _ _ last) diff k hk e with eq | eq
  · subst k
    exact ⟨a,Or.inl left⟩
  subst k
  exact ⟨b,Or.inr right⟩

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
