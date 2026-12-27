import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableLeaves

/-!
# Realizing each allowed list and identifying the table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
variable {X : Type*} {π : X → V} {v : V} {x : X → Colour}

theorem shades (a b : Colour) : b ≠ shade a false ∧ b ≠ shade a true ↔ b = a := by
  decide +revert

theorem Marking.realize (h : Marking π A) (v : V) (q : Colour × Bool)
    (ok : q.2 = true → v ∈ A) :
    ∃ x, ∀ c, allow π x v c ↔ admits q c := by
  obtain ⟨a,b⟩ := q
  cases b with
  | false =>
    obtain ⟨i,hi⟩ := h.onto v
    exact ⟨fun _ => a,fun _ => ⟨fun p => p i hi,fun p _ _ => p⟩⟩
  | true =>
    obtain ⟨i,j,hi,hj,ne⟩ := (h.marks v).mp (ok rfl)
    let w := fun u => if u = i then shade a false else shade a true
    refine ⟨w,fun c => ?_⟩
    change allow π w v c ↔ c = a
    rw [← shades]
    constructor
    · intro p
      exact ⟨by simpa [w] using p _ hi,by simpa [w,ne.symm] using p _ hj⟩
    rintro ⟨l,r⟩ u _
    by_cases e : u = i
    · simpa [w,e] using l
    simpa [w,e] using r

theorem Marking.word (h : Marking π A) (w : Menu A) :
    ∃ x, ∀ y, test A P w y ↔ leaves π P x y := by
  choose f hf using fun v => h.realize v (entry w v) (legal w v)
  let x := fun i => f (π i) i
  refine ⟨x,?_⟩
  intro y
  rw [leaves_iff,test]
  refine and_congr_right (fun _ => forall_congr' fun v => ?_)
  rw [← hf]
  unfold allow
  exact forall_congr' fun i => forall_congr' fun e => by simp [x,e]

theorem Marking.same (h : Marking π A) (P : (V → Colour) → Prop) :
    Same (leaves π P) (test A P) := by
  choose f hf using fun w => h.word (P := P) w
  exact ⟨h.below _,plain f id hf⟩

theorem Marking.volume [Fintype V] [Fintype X] (h : Marking π A) :
    distinct (leaves π (Proper E)) ≤ 3^Fintype.card V * 2^A.card :=
  (h.same _).count.trans_le (count_max _ _)

theorem Marking.maximum [Fintype V] [Fintype X] (h : Marking π A)
    (sym : Std.Symm E) (irr : ∀ i, ¬E i i) :
    distinct (leaves π (Proper E)) = 3^Fintype.card V * 2^A.card ↔
      Safe E A ∧ DistinctGraph.Sparse E ∧ DistinctGraph.Bipartite E := by
  rw [(h.same _).count,full_iff,recover_iff irr sym]

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
