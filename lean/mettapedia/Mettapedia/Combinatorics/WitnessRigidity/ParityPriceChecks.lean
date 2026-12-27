import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceGroups

/-!
# Two finite statements suffice for the exact partition and protocol counts

Both statements are independent of any global rectangle partition.
The first concerns a single pair of partitions of sixteen words. The
second concerns three such pairs with mutually disjoint forced cells.
They are explicit hypotheses, with external integer checks.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

/-- Local colouring census, with the published costs doubled. -/
def OneTest : Prop :=
  ∀ i G, Partition i G →
    ((∀ b, (G b).card = 3) → 752 ≤ cost i G) ∧
    (∀ b, (G b).card = 3 → (G (!b)).card = 4 → 648 ≤ cost i G ∧ 720 ≤ high i G)

def usable (i : D) (G : Groups) := Partition i G ∧ ∀ b, (G b).card = 3

def clash (G : D → Groups) (S : Finset D) (r : D) (b : Bool) :=
  ∃ U : Finset Word, U.card = 4 ∧ (∀ x ∈ U, x ∈ words true ∧ x r = b) ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ d ∈ S,
      (x,change r y) ∈ forced d (G d) ∨ (y,change r x) ∈ forced d (G d)

/-- Only the three displayed entries of G are observed. -/
def ThreeTest : Prop :=
  ∀ (G : D → Groups) (i j k : D), i ≠ j → i ≠ k → j ≠ k →
    usable i (G i) → usable j (G j) → usable k (G k) →
    Disjoint (forced i (G i)) (forced j (G j)) →
    Disjoint (forced i (G i)) (forced k (G k)) →
    Disjoint (forced j (G j)) (forced k (G k)) →
    cost i (G i) ≤ cost j (G j) → cost j (G j) ≤ cost k (G k) →
    cost i (G i) + cost j (G j) + 2 * cost k (G k) ≤ 3056 →
    ∀ r ∉ ({i,j,k} : Finset D), ∀ b, clash G {i,j,k} r b

variable {K : Type*} [Fintype K] (P : Split six K)

theorem one_reduction (single : OneTest) : Local P := by
  constructor
  · intro i h
    have e := (single i _ (partitions P i)).1 (fun b => (number P i b).trans (h b))
    rwa [same_price] at e
  · intro i b h g
    have e := (single i _ (partitions P i)).2 b ((number P _ _).trans h) ((number P _ _).trans g)
    rwa [same_price,same_high] at e

theorem three_reduction (test : ThreeTest) : Triangles P := by
  have act (i : D) (a : regular P i) : usable i (project P i) :=
    ⟨partitions P i,fun b => (number P i b).trans (a b)⟩
  have sep (i j : D) (h : i ≠ j) :
      Disjoint (forced i (project P i)) (forced j (project P j)) := by
    rw [same_core,same_core]
    exact P.apart i j h
  intro i j k ij ik jk a b c u v w r hr t
  have h := test (project P) i j k ij ik jk (act i a) (act j b) (act k c)
    (sep i j ij) (sep i k ik) (sep j k jk)
  simp only [same_price] at h
  obtain ⟨U,n,l,q⟩ := h u v w r hr t
  refine ⟨U,n,l,?_⟩
  intro x hx y hy d
  obtain ⟨z,hz,g⟩ := q x hx y hy d
  rw [same_core] at g
  exact ⟨z,hz,g⟩

include P in
theorem reduction (single : OneTest) (test : ThreeTest) : 40 ≤ Fintype.card K :=
  lower P (one_reduction P single) (three_reduction P test)

theorem minimum (single : OneTest) (test : ThreeTest) :
    IsLeast {n | attainable n} 40 := by
  refine ⟨upper,?_⟩
  rintro n ⟨J,_,rfl,⟨Q⟩⟩
  exact reduction Q single test

theorem protocol_minimum (single : OneTest) (test : ThreeTest) :
    IsLeast {n | ∃ p : Search, solves parity p ∧ p.leaves = n} 40 := by
  refine ⟨⟨protocol,correct,leaves⟩,?_⟩
  rintro n ⟨p,h,rfl⟩
  exact (minimum single test).2 (realization p h)

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
