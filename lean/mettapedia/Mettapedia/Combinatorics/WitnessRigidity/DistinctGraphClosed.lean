import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphExact

/-!
# Translating cycles between vertex lists and graph relations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}
variable {l p q : List V}

def Closed (E : V → V → Prop) : List V → Prop
  | [] => True
  | v::l => ((v::l)++[v]).IsChain E

def Diff (y : V → Colour) (i j : V) := y i ≠ y j

theorem chain_map (h : l.IsChain E)
    (sub : ∀ i ∈ l, ∀ j ∈ l, E i j → F i j) : l.IsChain F := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases l with
    | nil => simp
    | cons j l =>
      obtain ⟨e,hl⟩ := List.isChain_cons_cons.mp h
      exact .cons_cons (sub i (by simp) j (by simp) e)
        (ih hl (fun u hu v hv => sub u (by simp [hu]) v (by simp [hv])))

theorem Closed.map (h : Closed E l)
    (sub : ∀ i ∈ l, ∀ j ∈ l, E i j → F i j) : Closed F l := by
  cases l with
  | nil => trivial
  | cons v l =>
    rw [Closed] at h ⊢
    have mem (i) (hi : i ∈ (v::l)++[v]) : i ∈ v::l := by simp at hi ⊢; tauto
    exact chain_map h fun i hi j hj => sub i (mem i hi) j (mem j hj)

theorem turn_closed (E : V → V → Prop) (v : V) (l : List V) :
    Closed E (v::l) ↔ Closed E (l++[v]) := by
  cases l with
  | nil => rfl
  | cons w t =>
    change (v::w::(t++[v])).IsChain E ↔ (((w::t)++[v])++[w]).IsChain E
    rw [List.isChain_cons_cons,List.append_assoc,List.singleton_append,
      List.isChain_append_cons_cons]
    simp [and_comm]

theorem Closed.rotate (h : Closed E (p++q)) : Closed E (q++p) := by
  induction p generalizing q with
  | nil => simpa
  | cons v p ih =>
    rw [List.cons_append,turn_closed,List.append_assoc] at h
    simpa [List.append_assoc] using ih h

theorem arc_chain (x y : V → Colour) (u v : V) (l : List V) :
    Arc x y (y u) l (y v) ↔
      Avoid y x l.toFinset ∧ ((u::l)++[v]).IsChain (Diff y) := by
  induction l generalizing u with
  | nil => simp [Arc,Avoid,Diff]
  | cons w l ih =>
    rw [Arc,ih]
    simp only [List.cons_append,List.isChain_cons_cons]
    simp only [Avoid,List.toFinset_cons,forall_mem_insert,Diff]
    tauto

theorem row (x y : V → Colour) (l : List V) :
    RingRow x y l ↔ Avoid y x l.toFinset ∧ Closed (Diff y) l := by
  cases l with
  | nil => simp [RingRow,Avoid,Closed]
  | cons v t =>
    rw [RingRow,arc_chain,Closed]
    simp [Avoid,and_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
