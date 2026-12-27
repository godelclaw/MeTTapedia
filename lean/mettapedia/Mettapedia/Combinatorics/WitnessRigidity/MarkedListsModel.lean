import Mettapedia.Combinatorics.WitnessRigidity.ListBranchClassification

/-!
# Pairs at every vertex, with singletons also available at marked vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

def admits (q : Colour × Bool) (c : Colour) := if q.2 then c = q.1 else c ≠ q.1

def Valid (A : Finset V) (f : V → Colour × Bool) := ∀ i, (f i).2 = true → i ∈ A

def Accept (E : V → V → Prop) (s : Finset V) (f : V → Colour × Bool) (y : V → Colour) :=
  Legal E s y ∧ ∀ i ∈ s, admits (f i) (y i)

def Positive (E : V → V → Prop) (A s : Finset V) :=
  ∀ f, Valid A f → ∃ y, Accept E s f y

structure Recover (E : V → V → Prop) (A s : Finset V) : Prop where
  live : Positive E A s
  distinguish : ∀ f, Valid A f → ∀ g, Valid A g →
    (∀ y, Accept E s f y ↔ Accept E s g y) → ∀ i ∈ s, f i = g i

def pairs (x : V → Colour) (i : V) := (x i,false)

theorem pairs_valid (A : Finset V) (x : V → Colour) : Valid A (pairs x) := by
  simp [Valid,pairs]

theorem pairs_iff : Accept E s (pairs x) y ↔ Test E s x y := by
  simp [Accept,Test,admits,pairs,Avoid]

theorem Recover.exact (h : Recover E A s) : Exact E s := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := h.live _ (pairs_valid A x)
    exact ⟨y,pairs_iff.mp hy⟩
  intro x z same i hi
  exact congrArg Prod.fst (h.distinguish _ (pairs_valid A x) _ (pairs_valid A z)
    (fun y => by rw [pairs_iff,pairs_iff,same]) i hi)

theorem Accept.change (h : Accept E s f y) (eq : ∀ i ∈ s, z i = y i) : Accept E s f z := by
  constructor
  · intro i hi j hj e
    rw [eq i hi,eq j hj]
    exact h.1 i hi j hj e
  intro i hi
  rw [eq i hi]
  exact h.2 _ hi

theorem Accept.mono (h : Accept E s f y) (st : t ⊆ s) : Accept E t f y :=
  ⟨fun _ hi _ hj => h.1 _ (st hi) _ (st hj),fun _ hi => h.2 _ (st hi)⟩

theorem Valid.pair (h : Valid A f) (no : v ∉ A) : (f v).2 = false := by
  cases e : (f v).2
  · rfl
  exact (no (h v e)).elim

theorem no_marks (avoid : ∀ i ∈ s, i ∉ A) (hf : Valid A f) :
    Accept E s f y ↔ Test E s (fun i => (f i).1) y := by
  unfold Accept Test Avoid
  refine and_congr_right (fun _ => forall_congr' fun i => forall_congr' fun hi => ?_)
  simp [admits,hf.pair (avoid i hi)]

theorem recover_plain (h : Exact E s) (avoid : ∀ i ∈ s, i ∉ A) : Recover E A s := by
  constructor
  · intro f hf
    obtain ⟨y,hy⟩ := h.live fun i => (f i).1
    exact ⟨y,(no_marks avoid hf).mpr hy⟩
  intro f hf g hg same i hi
  have eq := h.separate (fun j => (f j).1) (fun j => (g j).1) fun y => by
    rw [← no_marks avoid hf,← no_marks avoid hg,same]
  exact Prod.ext (eq i hi) ((hf.pair (avoid i hi)).trans (hg.pair (avoid i hi)).symm)

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
