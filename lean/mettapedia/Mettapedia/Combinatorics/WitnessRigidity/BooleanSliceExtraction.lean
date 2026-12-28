import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceConvolution
import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceTape

/-!
# Extracting degrees without unfolding a shared circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

def fee (k : ℕ) := (k+1)*(2*(k+1)+1)

theorem Gate.parts_cost (h : Gate S f) (k : ℕ) :
    Make (parts k S) (parts k (insert f S)) (fee k) := by
  have hh := family_cost (S := parts k S) (range (k+1))
    (fun i => homogeneousComponent i f) (fun _ => 2*(k+1)+1)
    (fun i hi => h.part (by have := mem_range.mp hi; omega))
  rw [sum_const,smul_eq_mul,card_range] at hh
  apply (hh.lift (Set.Subset.refl _)).target
  rintro p ⟨g,hg,i,hi,rfl⟩
  rcases hg with rfl | hg
  · exact Or.inl ⟨i,mem_range.mpr (by omega),rfl⟩
  exact Or.inr (seen hg hi)

theorem Make.parts_cost (h : Make S T n) (k : ℕ) :
    Make (parts k S) (parts k T) (n * fee k) := by
  induction h with
  | sub h =>
    apply Make.sub
    rintro p ⟨f,hf,i,hi,rfl⟩
    exact seen (h hf) hi
  | next g _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (g.parts_cost k).comp ih

theorem Cost.extract (h : Cost f n) (k : ℕ) :
    Cost (homogeneousComponent k f) (n * fee k) := by
  have he : parts k (∅ : Set (MvPolynomial V R)) = ∅ := by ext; simp [parts]
  have hh := Make.parts_cost h k
  rw [he] at hh
  exact hh.target (Set.singleton_subset_iff.mpr (seen (Set.mem_singleton _) le_rfl))

theorem Make.assign (h : Make S T n) (u : V → MvPolynomial V R)
    (hu : ∀ i, Gate ∅ (u i)) : Make ((aeval u) '' S) ((aeval u) '' T) n := by
  induction h with
  | sub h => exact .sub (Set.image_mono h)
  | @next S T f n g _ ih =>
    rw [Set.image_insert_eq] at ih
    refine Make.next ?_ ih
    cases g with
    | var i =>
      rw [aeval_X]
      exact (hu i).mono (Set.empty_subset _)
    | const r =>
      rw [aeval_C]
      exact .const r
    | add hf hg =>
      rw [map_add]
      exact .add (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
    | mul hf hg =>
      rw [map_mul]
      exact .mul (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)

theorem Cost.assign (h : Cost f n) (u : V → MvPolynomial V R)
    (hu : ∀ i, Gate ∅ (u i)) : Cost (aeval u f) n := by
  have hh := Make.assign h u hu
  rw [Set.image_empty,Set.image_singleton] at hh
  exact hh

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
