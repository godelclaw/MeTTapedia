import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsCore
import Mettapedia.Combinatorics.WitnessRigidity.TableRestrictionOrdered

/-!
# Rows that specify one of three pairs or three extra singletons
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}

abbrev Menu (A : Finset V) := (V → Colour) × (↥A → Bool)

noncomputable def entry (w : Menu A) (v : V) :=
  (w.1 v,if h : v ∈ A then w.2 ⟨v,h⟩ else false)

def read (A : Finset V) (f : V → Colour × Bool) : Menu A :=
  (fun i => (f i).1,fun i => (f i).2)

def test (A : Finset V) (P : (V → Colour) → Prop) (w : Menu A) (y : V → Colour) :=
  P y ∧ ∀ v, admits (entry w v) (y v)

theorem legal (w : Menu A) : Valid A (entry w) := by
  intro i e
  by_contra no
  simp [entry,no] at e

theorem entry_read {f : V → Colour × Bool} (h : Valid A f) :
    entry (read A f) = f := by
  funext i
  by_cases mark : i ∈ A
  · simp [read,entry,mark]
  exact Prod.ext rfl (by simp [read,entry,mark,h.pair mark])

theorem read_entry (w : Menu A) : read A (entry w) = w := by
  apply Prod.ext
  · rfl
  funext i
  simp [read,entry]

theorem count_le {W X : Type*} [Fintype W] (R : W → X → Prop) :
    distinct R ≤ Fintype.card W :=
  card_image_le.trans (card_le_univ _)

variable [Fintype V]

theorem menu_size (A : Finset V) :
    Fintype.card (Menu A) = 3^Fintype.card V * 2^A.card := by
  simp [Menu,Colour]

theorem test_iff (w : Menu A) : test A (Proper E) w y ↔ Accept E univ (entry w) y := by
  simp [test,Proper,Accept,ForestCut.Legal]

theorem count_max (A : Finset V) (P : (V → Colour) → Prop) :
    distinct (test A P) ≤ 3^Fintype.card V * 2^A.card := by
  rw [← menu_size]
  exact count_le _

theorem full_iff :
    distinct (test A (Proper E)) = 3^Fintype.card V * 2^A.card ↔ Recover E A univ := by
  rw [← menu_size,DistinctGraph.complete_iff]
  constructor
  · rintro ⟨live,inj⟩
    constructor
    · intro f hf
      obtain ⟨y,hy⟩ := live (read A f)
      rw [test_iff,entry_read hf] at hy
      exact ⟨y,hy⟩
    intro f hf g hg same v _
    have eq : read A f = read A g := inj (funext fun y => propext (by
      rw [test_iff,test_iff,entry_read hf,entry_read hg,same]))
    rw [← entry_read hf,← entry_read hg,eq]
  intro full
  constructor
  · intro w
    obtain ⟨y,hy⟩ := full.live _ (legal w)
    exact ⟨y,(test_iff w).mpr hy⟩
  intro w v eq
  have same := full.distinguish _ (legal w) _ (legal v) fun y => by
    rw [← test_iff,← test_iff,eq]
  have line := funext (fun i => same i (mem_univ i))
  rw [← read_entry w,← read_entry v,line]

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
