import Mettapedia.Combinatorics.WitnessRigidity.PrioritySteps

/-!
# Two sum predicates

The first test uses addition modulo two. The second uses
ordinary addition of bits, forbidding overflow. Each needs
just one signed substitution into the underlying predicate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {ι J H : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] {P : Finset ι → Prop}
  {D E G : Set (Finset J)} {D' E' : Set (Finset H)} {m n k : ℕ}

open Corner
variable {p r : ℕ}

def SumGate (strict u v z : Bool) :=
  z = xor u v ∧ (strict = true → (u && v) = false)

def sumRelation (strict : Bool) (x : Finset (Fin 3)) :=
  SumGate strict (decide (0 ∈ x)) (decide (1 ∈ x)) (decide (2 ∈ x))

instance (strict : Bool) (x : Finset (Fin 3)) : Decidable (sumRelation strict x) := by
  unfold sumRelation SumGate
  infer_instance

def BothSums (P : Finset ι → Prop) := ∀ strict, Minor P (sumRelation strict)

omit [Fintype ι] [Fintype J] in
theorem BothSums.at_bits (h : BothSums P) (strict : Bool) (i j k : J) :
    Minor P (fun x : Finset J =>
      SumGate strict (decide (i ∈ x)) (decide (j ∈ x)) (decide (k ∈ x))) := by
  let w (a : Fin 3) := if a = 0 then i else if a = 1 then j else k
  let g (x : Finset J) := univ.filter (fun a => w a ∈ x)
  have read : AffineBits F g := by
    intro a
    have e (x) : bit F a (g x) = bit F (w a) x := by simp [g,bit]
    simp_rw [e]
    exact LinearForm.bit _ _
  obtain ⟨u,hu,e⟩ := h strict
  refine ⟨fun x => u (g x),fun a => (hu a).comp read,fun x => ?_⟩
  rw [e]
  simp [sumRelation,g,w]

omit [Fintype ι] in
theorem BothSums.nonconstant (h : BothSums P) : Nonconstant P := by
  obtain ⟨u,_,e⟩ := h false
  exact ⟨⟨u ∅,(e _).mpr (by decide)⟩,⟨u {0},fun z => (by decide : ¬ sumRelation false {0})
    ((e _).mp z)⟩⟩

abbrev Bundle (p r : ℕ) := Option (Fin p ⊕ Fin r)

def old (i : Fin p) : Bundle p r := some (.inl i)
def link (j : Fin r) : Bundle p r := some (.inr j)

def oldPart (x : Finset (Bundle p r)) := univ.filter (fun i => old i ∈ x)

def test (le : r ≤ p) (strict : Bool) (j : Fin r) (x : Finset (Bundle p r)) :=
  SumGate strict (decide (old (j.castLE le) ∈ x)) (decide (none ∈ x)) (decide (link j ∈ x))

def pass (le : r ≤ p) (strict : Bool) : Set (Finset (Bundle p r)) :=
  {x | ∀ j, test le strict j x}

def ready (le : r ≤ p) : Set (Finset (Bundle p r)) :=
  {x | x ∈ pass le true ∧ none ∉ x}

theorem pass_subset (le : r ≤ p) : pass le true ⊆ pass le false :=
  fun _ hx j => ⟨(hx j).1,by simp⟩

theorem ready_zero (le : r ≤ p) : ∅ ∈ ready le := by
  simp [ready,pass,test,SumGate]

omit [Fintype ι] in
theorem BothSums.parities (h : BothSums P) (le : r ≤ p) :
    Steps P Set.univ (pass le false) r := by
  refine ⟨Set.subset_univ _,Fin r,inferInstance,inferInstance,Fintype.card_fin _,
    test le false,fun _ => h.at_bits _ _ _ _,fun i x hx => hx i,fun i => ?_⟩
  refine ⟨{link i},Set.mem_univ _,?_,?_⟩
  · simp [test,SumGate,old,link]
  intro j l
  simp [test,SumGate,old,link,l.ne]

def pairWord (le : r ≤ p) (i : Fin r) : Finset (Bundle p r) :=
  insert none (insert (old (i.castLE le)) ((univ.erase i).image link))

theorem pair_test (le : r ≤ p) (i j : Fin r) (s : Bool) :
    test le s j (pairWord le i) ↔ (s = true → j ≠ i) := by
  have eq : j.castLE le = i.castLE le ↔ j = i := by simp
  by_cases a : j = i <;> simp [test,SumGate,pairWord,link,old,eq,a]

omit [Fintype ι] in
theorem BothSums.sums (h : BothSums P) (le : r ≤ p) :
    Steps P (pass le false) (pass le true) r := by
  refine ⟨pass_subset le,Fin r,inferInstance,inferInstance,Fintype.card_fin _,
    test le true,fun _ => h.at_bits _ _ _ _,fun i x hx => hx i,fun i => ?_⟩
  exact ⟨pairWord le i,fun j => (pair_test le i j _).mpr (by simp),
    by simp [pair_test],fun j l => (pair_test le i j _).mpr (fun _ => l.ne)⟩

omit [Fintype ι] in
theorem BothSums.fix_bit (h : BothSums P) (le : r ≤ p) :
    Steps P (pass le true) (ready le) 1 := by
  obtain ⟨⟨a,ok⟩,⟨x,b⟩⟩ := h.nonconstant
  refine Steps.single (fun _ hx => hx.1) (pin ok b none) (fun _ hx => hx.2) ?_
  exact ⟨insert none (univ.image link),fun j => by simp [test,SumGate,old,link],by simp⟩

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
