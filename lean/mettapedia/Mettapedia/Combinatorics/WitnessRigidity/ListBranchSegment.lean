import Mettapedia.Combinatorics.WitnessRigidity.ListObstructionTheta

/-!
# A nonbacktracking walk out of a simple cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

theorem cut (path : Seg E u (p++w::q) v) : Seg E u p w ∧ Seg E w q v := by
  simp only [Seg,List.cons_append,List.append_assoc] at path
  change ((u::p)++w::(q++[v])).IsChain E at path
  refine ⟨?_,path.right_of_append⟩
  have left : (((u::p)++[w])++(q++[v])).IsChain E := by
    simpa only [List.append_assoc,List.singleton_append] using path
  exact left.left_of_append

theorem grow (h : Seg E u p w) (edge : E w v) : Seg E u (p++[w]) v := by
  change (((u::p)++[w])++[v]).IsChain E
  rw [List.append_assoc,List.singleton_append]
  exact List.isChain_append_cons_cons.mpr ⟨h,edge,by simp⟩

def Straight (l : List V) (w : V) := ∀ i p, l ≠ p++[w,i]

theorem length (irr : ∀ i, ¬E i i) (path : Seg E w p w)
    (straight : Straight (l++w::p) w) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd (List.isChain_cons_cons.mp path).1 (irr w)
  | cons i p =>
    cases p with
    | nil => exact absurd rfl (straight i l)
    | cons j q => simp

theorem step (h : Core E s) (hw : w ∈ s) (l : List V) :
    ∃ v ∈ s, E w v ∧ Straight (l++[w]) v := by
  obtain ⟨v,hv,edge,ne⟩ := h w hw (l.reverse.headD w)
  refine ⟨v,hv,edge,fun i p eq => ne ?_⟩
  have flip := congrArg List.reverse eq
  simp at flip
  simp [flip.2]

structure Walk (E : V → V → Prop) (s : Finset V) (u : V) (t p : List V) (w : V) : Prop where
  mem : w ∈ s
  prev : ∀ i ∈ p, i ∈ s
  clean : (u::(t++p)).Nodup
  path : Seg E u p w
  straight : Straight (u::p) w
  chord : p = [] → ∀ i j, t = i++w::j → i ≠ [] ∧ j ≠ []

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
