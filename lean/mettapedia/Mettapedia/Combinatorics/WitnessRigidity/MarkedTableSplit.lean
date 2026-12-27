import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableRealize

/-!
# Split columns by their marked letters for an arbitrary continuation predicate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
open TaggedWitness Priced


abbrev Tag (A : Finset V) := ↥A → Colour
abbrev Rest (A : Finset V) := {v : V // v ∉ A}
abbrev Tail (A : Finset V) := Rest A → Colour

def tag (A : Finset V) (y : V → Colour) (i : ↥A) := y i
def tail (A : Finset V) (y : V → Colour) (i : Rest A) := y i

noncomputable def put (c : Tag A) (z : Tail A) (i : V) :=
  if h : i ∈ A then c ⟨i,h⟩ else z ⟨i,h⟩

theorem tag_put (c : Tag A) (z : Tail A) : tag A (put c z) = c := by
  funext i
  simp [tag,put]

theorem tail_put (c : Tag A) (z : Tail A) : tail A (put c z) = z := by
  funext i
  simp [tail,put,i.property]

theorem put_back (A : Finset V) (y : V → Colour) : put (tag A y) (tail A y) = y := by
  funext i
  by_cases e : i ∈ A <;> simp [e,put,tag,tail]

noncomputable def pin (c : Tag A) (w : Menu A) : Menu A :=
  (put c (tail A w.1),fun _ => true)

def allows (w : Menu A) (c : Tag A) :=
  ∀ i : ↥A, admits (entry w i) (c i)

theorem test_split (w : Menu A) :
    test A P w y ↔ P y ∧ allows w (tag A y) ∧ ∀ i : Rest A, tail A y i ≠ tail A w.1 i := by
  constructor
  · intro h
    refine ⟨h.1,fun i => h.2 _,fun i => ?_⟩
    simpa [admits,entry,i.property,tail] using h.2 i
  rintro ⟨p,h,g⟩
  refine ⟨p,fun i => ?_⟩
  by_cases hi : i ∈ A
  · exact h ⟨i,hi⟩
  simpa [tail,admits,entry,hi] using g ⟨i,hi⟩

theorem admits_pin (c d : Tag A) (w : Menu A) : allows (pin c w) d ↔ d = c := by
  simp [allows,admits,pin,entry,put,funext_iff]

variable [Fintype V]

theorem pins (A : Finset V) (P : (V → Colour) → Prop) :
    Pins (test A P) univ (tag A) pin := by
  refine ⟨fun _ _ _ => mem_univ _,?_⟩
  rintro c w _ ⟨z,hz,ok⟩ y
  have act := (test_split w).mp ok |>.2.1
  rw [hz] at act
  rw [TaggedWitness.slice,test_split,test_split,admits_pin]
  change (_ ∧ _ ∧ ∀ i, _ ≠ tail A (put c (tail A w.1)) i) ↔ _
  rw [tail_put]
  by_cases eq : tag A y = c <;> simp [eq,act]

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
