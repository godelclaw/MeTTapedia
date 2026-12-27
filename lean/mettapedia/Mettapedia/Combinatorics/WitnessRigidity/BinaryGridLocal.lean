import Mettapedia.Combinatorics.WitnessRigidity.MenuForceRank

/-!
# Functions determined by two values on each coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
open Finset DynamicCover Profile Priced SpokeFit MenuForce Matrix
open scoped Classical

variable {V K : Type*} [Field K]

def At (f : (V → Colour) → K) (i : V) :=
  ∀ y, f (Function.update y i 2) = f (Function.update y i 0) + f (Function.update y i 1)

def Holds (f : (V → Colour) → K) (i : V) :=
  ∀ y c, f (Function.update y i c) = f y

def On (s : Finset V) (f : (V → Colour) → K) :=
  (∀ i ∈ s, At f i) ∧ ∀ i ∉ s, Holds f i

variable {s t : Finset V} {f g : (V → Colour) → K} {i : V}

theorem At.mul (hf : At f i) (hg : Holds g i) : At (fun y => f y * g y) i := by
  intro y
  simp only [hf y,hg y,add_mul]

theorem Holds.mul (hf : Holds f i) (hg : Holds g i) : Holds (fun y => f y * g y) i :=
  fun y c => congrArg₂ (· * ·) (hf y c) (hg y c)

theorem On.mul (hf : On s f) (hg : On t g) (d : Disjoint s t) :
    On (s ∪ t) (fun y => f y * g y) := by
  constructor
  · intro j hj
    rcases mem_union.mp hj with h | h
    · exact (hf.1 _ h).mul (hg.2 _ (disjoint_left.mp d h))
    simp_rw [mul_comm (f _)]
    exact (hg.1 _ h).mul (hf.2 _ (disjoint_right.mp d h))
  intro j hj
  rw [mem_union,not_or] at hj
  exact (hf.2 _ hj.1).mul (hg.2 _ hj.2)

theorem On.sub (hf : On s f) (hg : On s g) : On s (fun y => f y - g y) := by
  constructor
  · intro j hj y
    simp only [hf.1 _ hj y,hg.1 _ hj y]
    ring
  exact fun j hj y c => congrArg₂ (· - ·) (hf.2 j hj y c) (hg.2 j hj y c)

theorem unit : On (V := V) ∅ (fun _ => (1:K)) :=
  ⟨by simp,fun _ _ _ _ => rfl⟩

theorem letter (zero : (2:K) = 0) (c : Colour) :
    neq K c 2 = neq K c 0 + neq K c 1 := by
  have add : (1:K)+1 = 0 := by simpa [one_add_one_eq_two]
  fin_cases c <;> simp [neq,add]

theorem site (zero : (2:K) = 0) (i : V) (c : Colour) :
    On {i} (fun y => neq K c (y i)) := by
  constructor
  · intro j hj y
    obtain rfl := mem_singleton.mp hj
    simp only [Function.update_self,letter zero c]
  intro j hj y u
  simp only [Function.update_of_ne (Ne.symm (mt mem_singleton.mpr hj))]

theorem pair (zero : (2:K) = 0) {i j : V} (h : i ≠ j) :
    On {i,j} (fun y => neq K (y i) (y j)) := by
  constructor
  · intro k hk y
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa only [Function.update_self,Function.update_of_ne h.symm,neq,ne_comm] using
        letter zero (y j)
    simp only [Function.update_self,Function.update_of_ne h,letter zero (y i)]
  intro k hk y c
  simp only [mem_insert,mem_singleton,not_or] at hk
  simp only [Function.update_of_ne (Ne.symm hk.1),Function.update_of_ne (Ne.symm hk.2)]

theorem mask (zero : (2:K) = 0) (x : V → Colour) (s : Finset V) :
    On s (fun y => ∏ i ∈ s, neq K (x i) (y i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (unit (V := V) (K := K))
  | @insert i t hi ih =>
    simpa [prod_insert hi] using (site zero i (x i)).mul ih (by simp [hi])

theorem extend [Fintype V] (zero : (2:K) = 0) (hf : On s f)
    (hy : f y ≠ 0) :
    ∃ g : (V → Colour) → K, On univ g ∧ g y ≠ 0 ∧ ∀ z, f z = 0 → g z = 0 := by
  let x := fun i => shade (y i) true
  let p := fun w : V → Colour => ∏ i ∈ (univ \ s), neq K (x i) (w i)
  have h : p y = 1 := prod_eq_one fun i _ => by
    have ne : shade (y i) true ≠ y i := (shade_range _ _).mpr ⟨_,rfl⟩
    simp [neq,x,ne.symm]
  refine ⟨fun z => f z * p z,?_,show f y * p y ≠ 0 by rw [h,mul_one]; exact hy,?_⟩
  · have a := hf.mul (mask zero x (univ \ s))
      (disjoint_left.mpr fun _ hi mem => (mem_sdiff.mp mem).2 hi)
    rw [union_sdiff_self_eq_union,Finset.union_eq_right.mpr (subset_univ _)] at a
    exact a
  exact fun z hz => by simp [hz]

end Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
