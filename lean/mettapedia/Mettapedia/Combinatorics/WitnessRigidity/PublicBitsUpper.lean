import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsLower

/-!
# A protocol that asks for a singleton only at the first nonfull input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [DecidableEq I]

def ask (i : I) (f : Letter Bool → Bool) (a b : Tree I Bool) : Tree I Bool :=
  .ask i f (fun v => if v then a else b)

omit [DecidableEq I] in
theorem cost (i : I) (f : Letter Bool → Bool) (a b : Tree I Bool) :
    (ask i f a b).depth = max b.depth a.depth + 1 := by simp [ask,Tree.depth]

omit [DecidableEq I] in
theorem read (i : I) (f : Letter Bool → Bool) (a b : Tree I Bool) (x : Input I Bool) :
    (ask i f a b).value x ↔ if f (x i) then a.value x else b.value x := by
  cases h : f (x i) <;> simp [ask,Tree.value,h]

def Every (s : Finset I) (b : Bool) (x : Input I Bool) := ∀ i ∈ s, x i b = true

theorem single_item (s : Finset I) (b : Bool) :
    ∃ a : Tree I Bool, a.depth ≤ s.card ∧ ∀ x, a.value x ↔ Every s b x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.leaf True,le_rfl,fun x => by simp [Tree.value,Every]⟩
  | @insert i s hi ih =>
    obtain ⟨a,d,e⟩ := ih
    refine ⟨ask i (fun v => v b) a (.leaf False),?_,?_⟩
    · rw [cost,card_insert_of_notMem hi,Tree.depth]
      omega
    intro x
    rw [read,e]
    cases h : x i b <;> simp [h,Every,Tree.value]

theorem protocol (s : Finset I) :
    ∃ a : Tree I Bool, a.depth ≤ s.card + 2 ∧ ∀ x, a.value x ↔ ∃ b, Every s b x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.leaf True,by simp [Tree.depth],fun x => by simp [Every,Tree.value]⟩
  | @insert i s hi ih =>
    obtain ⟨a,d,e⟩ := ih
    obtain ⟨l,dl,el⟩ := single_item s false
    obtain ⟨r,dr,er⟩ := single_item s true
    let report := ask i (fun v => v false) l (ask i (fun v => v true) r (.leaf False))
    refine ⟨ask i (fun v => v false && v true) a report,?_,?_⟩
    · simp only [report,cost,card_insert_of_notMem hi,Tree.depth]
      omega
    intro x
    cases u : x i false <;> cases v : x i true <;>
      simp [read,report,e,el,er,Tree.value,Every,Bool.exists_bool,u,v]

theorem exact_depth [Fintype I] (size : 3 ≤ Fintype.card I) :
    IsLeast {d | ∃ t : Tree I Bool, t.depth ≤ d ∧ ∀ x, t.value x ↔ hit x}
      (Fintype.card I + 2) := by
  constructor
  · obtain ⟨t,d,e⟩ := protocol (univ : Finset I)
    exact ⟨t,by simpa using d,fun x => by simpa [Every,hit] using e x⟩
  rintro d ⟨t,h,e⟩
  exact (lower (t := t) size (fun x _ => e x)).trans h

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
