import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableMenu

/-!
# Arbitrary positive leaf multiplicities give the same six local choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
variable {X : Type*} {π : X → V} {v : V} {x : X → Colour}

def leaves (π : X → V) (P : (V → Colour) → Prop) (x : X → Colour) (y : V → Colour) :=
  P y ∧ ∀ i, y (π i) ≠ x i

structure Marking (π : X → V) (A : Finset V) : Prop where
  onto : Function.Surjective π
  marks : ∀ v, v ∈ A ↔ ∃ i j, π i = v ∧ π j = v ∧ i ≠ j

def allow (π : X → V) (x : X → Colour) (v : V) (c : Colour) :=
  ∀ i, π i = v → c ≠ x i

theorem leaves_iff : leaves π P x y ↔ P y ∧ ∀ v, allow π x v (y v) := by
  refine ⟨fun h => ⟨h.1,fun v i e => ?_⟩,fun h => ⟨h.1,fun i => h.2 _ i rfl⟩⟩
  rw [← e]
  exact h.2 i

theorem Marking.encode (h : Marking π A) (v : V) {c : Colour} (ok : allow π x v c) :
    ∃ q : Colour × Bool, (q.2 = true → v ∈ A) ∧ ∀ d, allow π x v d ↔ admits q d := by
  obtain ⟨i,hi⟩ := h.onto v
  by_cases extra : ∃ j, π j = v ∧ x i ≠ x j
  · obtain ⟨j,hj,ne⟩ := extra
    have mark := (h.marks v).mpr ⟨i,j,hi,hj,fun e => ne (congrArg x e)⟩
    refine ⟨(c,true),fun _ => mark,?_⟩
    intro d
    simp only [admits,ite_true]
    exact ⟨fun a => CycleLists.remaining (ok _ hi) (ok _ hj) (a _ hi).symm (a _ hj).symm ne,
      fun e => e.symm ▸ ok⟩
  push Not at extra
  refine ⟨(x i,false),by simp,?_⟩
  intro d
  simp only [admits,Bool.false_eq_true,ite_false]
  exact ⟨fun a => a _ hi,fun ne j hj => by rw [← extra j hj]; exact ne⟩

theorem Marking.below (h : Marking π A) (P : (V → Colour) → Prop) :
    Below (leaves π P) (test A P) := by
  let active := fun x => ∃ y, leaves π P x y
  have rep (x) : ∃ w : Menu A, ∀ y, leaves π P x y ↔ active x ∧ test A P w y := by
    by_cases ok : active x
    · obtain ⟨z,hz⟩ := ok
      choose f hf law using fun v => h.encode v ((leaves_iff.mp hz).2 v)
      have good : Valid A f := hf
      refine ⟨read A f,fun y => ?_⟩
      rw [leaves_iff,test,entry_read good,and_iff_right (show active x from ⟨z,hz⟩)]
      exact and_congr_right (fun _ => forall_congr' (fun v => law v (y v)))
    exact ⟨(fun _ => 0,fun _ => false),fun y =>
      ⟨fun hit => ⟨⟨y,hit⟩,(ok ⟨y,hit⟩).elim⟩,fun a => (ok a.1).elim⟩⟩
  choose f hf using rep
  exact ⟨f,id,active,fun _ => True,by simpa using hf⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
