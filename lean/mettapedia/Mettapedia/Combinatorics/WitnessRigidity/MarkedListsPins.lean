import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsInduction

/-!
# Precolouring the marks and forcing a contradiction along a path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

open CycleLists ListObstruction ListBranch
variable {p q r : List V} [Fintype V]

def Extend (E : V → V → Prop) (A : Finset V) :=
  ∀ x : V → Colour, ∃ y, Proper E y ∧
    (∀ i ∈ A, y i = x i) ∧ ∀ i ∉ A, y i ≠ x i

theorem positive_iff : Positive E A univ ↔ Extend E A := by
  constructor
  · intro h x
    let f := fun i => (x i,decide (i ∈ A))
    obtain ⟨y,hy⟩ := h f (by simp [Valid,f])
    refine ⟨y,fun i j => hy.1 i (mem_univ _) j (mem_univ _),?_,?_⟩
    · intro i hi
      simpa [admits,f,hi] using hy.2 i (mem_univ _)
    intro i hi
    simpa [admits,f,hi] using hy.2 i (mem_univ _)
  intro h f hf
  let x := fun i => if i ∈ A ∧ (f i).2 = false then shade (f i).1 true else (f i).1
  obtain ⟨y,ok,eq,diff⟩ := h x
  refine ⟨y,fun i _ j _ => ok i j,?_⟩
  intro i _
  by_cases mark : i ∈ A
  · rw [eq i mark]
    cases flag : (f i).2
    · simpa [admits,x,mark,flag] using (shade_range (f i).1 _).mpr ⟨true,rfl⟩
    simp [admits,x,mark,flag]
  simpa [admits,hf.pair mark,x,mark] using diff i mark

omit [Fintype V] in
theorem Extend.force (h : Extend E A) (mu : u ∈ A) (mv : v ∈ A)
    (hu : u ∉ p) (hv : v ∉ p) {P : (V → Colour) → Prop} (rule : Ensure E p P)
    (a b : Colour) (eq : u = v → a = b) : ∃ y, P y ∧ y u = a ∧ y v = b := by
  obtain ⟨x,law⟩ := rule
  let z := fun i => if i = u then a else if i = v then b else
    if i ∈ A then shade (x i) true else x i
  obtain ⟨y,good,pin,out⟩ := h z
  refine ⟨y,law y good ?_,by simp [pin u mu,z],?_⟩
  · intro i hi
    have l : i ≠ u := fun e => hu (e ▸ hi)
    have r : i ≠ v := fun e => hv (e ▸ hi)
    by_cases mark : i ∈ A
    · simpa [pin i mark,z,l,r,mark] using (shade_range (x i) _).mpr ⟨true,rfl⟩
    simpa [z,l,r,mark] using out i mark
  by_cases e : v = u
  · exact (e ▸ (by simp [pin u mu,z,eq e.symm] : y u = b))
  simp [pin v mv,z,e]

omit [Fintype V] in
theorem Extend.blocked (h : Extend E A) (mu : u ∈ A)
    (hu : u ∉ p) {a : Colour} (rule : Ensure E p (fun y => y u ≠ a)) : False := by
  obtain ⟨_,bad,e,_⟩ := h.force mu mu hu hu rule a a (fun _ => rfl)
  exact bad e

omit [Fintype V] in
theorem Extend.apart (h : Extend E A) (mu : u ∈ A) (mv : v ∈ A)
    (path : Seg E u p v) (nd : (u::p).Nodup) (fresh : v ∉ u::p) : False := by
  obtain ⟨hu,np⟩ := List.nodup_cons.mp nd
  obtain ⟨b,deny⟩ := path.some np 0
  have hv : v ∉ p := fun e => fresh (List.mem_cons_of_mem _ e)
  obtain ⟨y,bad,eu,ev⟩ := h.force mu mv hu hv deny.rule 0 b
    (fun e => (fresh (List.mem_cons.mpr (Or.inl e.symm))).elim)
  exact bad eu ev

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
