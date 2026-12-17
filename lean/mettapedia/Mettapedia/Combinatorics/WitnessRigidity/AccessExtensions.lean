import Mettapedia.Algebra.QuantaleWeakness
import Mettapedia.Combinatorics.WitnessRigidity.AccessLocal

/-!
# Transport of compatible extensions

A decoder sees a transcript c and an additional label h shared by all
queries. Both may be precomputed. On a promise, require some labels
to answer all queries correctly. Beyond the promise, small families
of queries can still be answered with a common label. The relevant
observation is the response as a function of the additional label.
-/

open Finset Mettapedia.Algebra.QuantaleWeakness
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

variable {X I C H Y K : Type*} [Field K] {V : Set (X → K)}
  {target : I → X → Y} {c : X → C} {read : I → C → H → Y}
  {S : Set X} {n a b : ℕ}

def Answered (target : I → X → Y) (c : X → C) (read : I → C → H → Y) (S : Set X) :=
  ∀ x ∈ S, ∃ h, ∀ i, read i (c x) h = target i x

structure Costs (V : Set (X → K)) (target : I → X → Y) (c : X → C)
    (read : I → C → H → Y) (a b : ℕ) : Prop where
  query : ∀ i, Local V a (target i)
  response : ∀ i, Local V b (fun x => read i (c x))

theorem Costs.realize (p : Costs V target c read a b) (full : Complete V n S)
    (T : Finset I) (price : #T * (a+b) ≤ n) (x : X) :
    ∃ y ∈ S, ∀ i ∈ T, (target i y,read i (c y)) = (target i x,read i (c x)) := by
  let value (i) (z) := (target i z,read i (c z))
  let chart (z) (i : T) := value i.val z
  have bounded : Local V (∑ _i ∈ T, (a+b)) chart := by
    refine Local.family T value (fun _ => a+b)
      (fun i _ => (p.query i).joint (p.response i)) ?_
    exact fun _ _ h => funext fun i => h i.val i.property
  obtain ⟨y,hy,e⟩ := full.realize bounded (by simpa using price) x
  exact ⟨y,hy,fun i hi => congrFun e ⟨i,hi⟩⟩

theorem Costs.extend (p : Costs V target c read a b) (full : Complete V n S)
    (ok : Answered target c read S) (T : Finset I) (price : #T * (a+b) ≤ n) (x : X) :
    ∃ h, ∀ i ∈ T, read i (c x) h = target i x := by
  obtain ⟨y,hy,e⟩ := p.realize full T price x
  obtain ⟨h,hh⟩ := ok y hy
  refine ⟨h,fun i hi => ?_⟩
  obtain ⟨t,r⟩ := Prod.mk.inj (e i hi)
  rw [← t,← r,hh]

variable [Fintype H] [DecidableEq Y]

def choices (target : I → X → Y) (c : X → C) (read : I → C → H → Y)
    (T : Finset I) (x : X) :=
  univ.filter fun h => ∀ i ∈ T, read i (c x) h = target i x

theorem Costs.copy (p : Costs V target c read a b) (full : Complete V n S)
    (T : Finset I) (price : #T * (a+b) ≤ n) (x : X) :
    ∃ y ∈ S, choices target c read T x = choices target c read T y := by
  obtain ⟨y,hy,e⟩ := p.realize full T price x
  refine ⟨y,hy,?_⟩
  ext h
  simp only [choices,mem_filter,mem_univ,true_and]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨t,r⟩ := Prod.mk.inj (e i hi)
  rw [t,r]

variable [Fintype I]

def Abundant (target : I → X → Y) (c : X → C) (read : I → C → H → Y)
    (S : Set X) (w : ℕ) : Prop :=
  ∀ x ∈ S, w ≤ bennettWeakness (choices target c read univ x)

theorem Answered.abundant (p : Answered target c read S) : Abundant target c read S 1 := by
  intro x hx
  obtain ⟨h,hh⟩ := p x hx
  exact card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,fun i _ => hh i⟩⟩

theorem Costs.weakness {w : ℕ} (p : Costs V target c read a b) (full : Complete V n S)
    (ok : Abundant target c read S w) (T : Finset I) (price : #T * (a+b) ≤ n) (x : X) :
    w ≤ bennettWeakness (choices target c read T x) := by
  obtain ⟨y,hy,e⟩ := p.copy full T price x
  rw [e]
  apply (ok y hy).trans
  refine card_le_card (fun h hh => mem_filter.mpr ⟨mem_univ _,fun i _ => ?_⟩)
  exact (mem_filter.mp hh).2 i (mem_univ _)

end Mettapedia.Combinatorics.WitnessRigidity.Access
