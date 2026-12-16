import Mettapedia.Combinatorics.WitnessRigidity.EndpointCubes
import Mettapedia.Combinatorics.WitnessRigidity.Partition

/-!
# One weighted sum for all parallel cubes

An output can read the branch or a free literal. Collect its entire
weight in the corresponding factor. There is one shared product over
free labels and one sum over the finite branch relation, even with
zero weights or evidence.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

variable {S : Finset ι} {C : Finset (Finset ι)} {q : Finset ι → Finset ι}
variable {R : Type*} [CommSemiring R]

/-- A missing label means that the output reads the branch. -/
structure BranchMap (ι : Type*) where
  label : ι → Option ι
  inverted : ι → Bool

namespace BranchMap

variable {B : BranchMap ι}

structure Reads (B : BranchMap ι) (C : Finset (Finset ι)) (S : Finset ι)
    (q : Finset ι → Finset ι) : Prop where
  valid : ∀ i j, B.label i = some j → j ∈ S
  branch : ∀ i, B.label i = none → ∀ t ∈ C, ∀ z ⊆ S, bit F i (q (t ∪ z)) = bit F i (q t)
  free : ∀ i j, B.label i = some j → ∀ t ∈ C, ∀ z ⊆ S,
    bit F i (q (t ∪ z)) = flip (B.inverted i) (bit F j z)

def fixed (B : BranchMap ι) (q : Finset ι → Finset ι) (w : ι → F → R) (t : Finset ι) :=
  ∏ i with B.label i = none, w i (bit F i (q t))

def freeWeight (B : BranchMap ι) (w : ι → F → R) (j : ι) (a : F) :=
  ∏ i with B.label i = some j, w i (flip (B.inverted i) a)

theorem Reads.mass_eq (b : B.Reads C S q) (w : ι → F → R) (ht : x ∈ C) (hz : z ⊆ S) :
    mass w (q (x ∪ z)) = B.fixed q w x * localMass S (B.freeWeight w) z := by
  rw [mass,← prod_fiberwise univ B.label (fun i => w i (bit F i (q (x ∪ z)))),
    Fintype.prod_option]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [b.branch i (mem_filter.mp hi).2 x ht z hz]
  rw [localMass]
  symm
  calc
    _ = ∏ j, B.freeWeight w j (bit F j z) := by
      apply prod_subset (subset_univ _)
      intro j _ hj
      exact prod_eq_one fun i hi => (hj (b.valid i j (mem_filter.mp hi).2)).elim
    _ = _ := by
      apply prod_congr rfl
      intro j _
      exact prod_congr rfl fun i hi => by rw [b.free i j (mem_filter.mp hi).2 x ht z hz]

end BranchMap

theorem ParallelCubes.map (h : ParallelCubes f C S q) : ∃ B : BranchMap ι, B.Reads C S q := by
  have choose (i) : ∃ (r : Option ι) (b : Bool),
      (∀ j, r = some j → j ∈ S) ∧
      (r = none → ∀ t ∈ C, ∀ z ⊆ S, bit F i (q (t ∪ z)) = bit F i (q t)) ∧
      ∀ j, r = some j → ∀ t ∈ C, ∀ z ⊆ S, bit F i (q (t ∪ z)) = flip b (bit F j z) := by
    rcases h.columns i with u|⟨j,hj,b,e⟩
    · exact ⟨none,false,by simpa using u⟩
    exact ⟨some j,b,by simpa [hj] using e⟩
  choose r b he using choose
  exact ⟨⟨r,b⟩,fun i => (he i).1,fun i => (he i).2.1,fun i => (he i).2.2⟩

theorem ParallelCubes.weighted (h : ParallelCubes f C S q) {B : BranchMap ι}
    (b : B.Reads C S q) (w : ι → F → R) :
    partition (models f) w =
      (∑ t ∈ C, B.fixed q w t) * ∏ j ∈ S, (B.freeWeight w j 1 + B.freeWeight w j 0) := by
  change partition (hits f) w = _
  rw [← h.exact,partition,sum_image h.unique,sum_product,sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [← localMass_total,mul_sum]
  exact sum_congr rfl fun z hz => b.mass_eq w ht (mem_powerset.mp hz)

end Mettapedia.Combinatorics.WitnessRigidity
