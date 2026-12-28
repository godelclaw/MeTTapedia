import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseLocal

/-!
# Choosing a single source per reached vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]

def first (G : I → I → Prop) (A : Finset I) (i : I) :=
  Classical.epsilon (fun j => j ∈ A ∧ G j i)

theorem first_edge (hi : i ∈ targets G A K) : first G A i ∈ A ∧ G (first G A i) i :=
  Classical.epsilon_spec (mem_targets.mp hi).2

def extra (G : I → I → Prop) (T W : Finset I) :=
  (between G T W).filter fun p => first G T p.2 ≠ p.1

theorem kept_count (G : I → I → Prop) (T W : Finset I) :
    ((between G T W).filter fun p => first G T p.2 = p.1).card =
      (targets G T W).card := by
  apply card_bij (fun p _ => p.2)
  · intro p hp
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩
  · intro p hp q hq he
    have hu := (mem_filter.mp hp).2
    have hv := (mem_filter.mp hq).2
    exact Prod.ext (hu.symm.trans ((congrArg (first G T) he).trans hv)) he
  · intro i hi
    have hh := first_edge hi
    refine ⟨(first G T i,i),mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    exact mem_between.mpr ⟨hh.2,hh.1,(mem_targets.mp hi).1⟩

theorem extra_count (G : I → I → Prop) (T W : Finset I) :
    (targets G T W).card + (extra G T W).card = countTo G T W := by
  rw [← kept_count]
  exact card_filter_add_card_filter_not _

def others (A T : Finset I) := univ \ (A ∪ T)

theorem Sparse.extra_le (hg : Sparse G k) (ha : A.card ≤ k) (hd : Disjoint A K) :
    (extra G (targets G A K) (others A (targets G A K))).card ≤ 2 * A.card := by
  let T := targets G A K
  have ht := (targets_le G A K).trans (cap hg.degree _ _)
  have he := targets_le G A K
  rw [← trim G A K] at he
  have hu : Disjoint A T := disjoint_of_subset_right targets_sub hd
  have hh : Disjoint (A ∪ T) (others A T) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hv := hg.next ha ht he hu hh
  rw [← extra_count] at hv
  exact Nat.le_of_add_le_add_left hv

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
