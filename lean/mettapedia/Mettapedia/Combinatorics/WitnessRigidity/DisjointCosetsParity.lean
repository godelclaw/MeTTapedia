import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsSlices

/-!
# A parity obstruction at the two-slice bound

All pairwise distances at equality must be half the length. Three
binary rows have even total pairwise distance.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

variable [Field K] {a : ℕ}

theorem even_distance {f g : Fin r → K} (hf : binary f) (hg : binary g) :
    let A := univ.filter (fun l => f l = 0)
    let B := univ.filter (fun l => g l = 0)
    let E := univ.filter (fun l => f l = g l)
    A.card + B.card = Eᶜ.card + 2 * (A ∩ B).card := by
  intro A B E
  have eq : Eᶜ = (A \ B) ∪ (B \ A) := by
    ext i
    rcases hf i with x | x <;> rcases hg i with y | y <;> simp [A,B,E,x,y]
  have dis : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  rw [eq,card_union_of_disjoint dis]
  omega

theorem Cube.parity (cube : Cube K a r) (ha : 3 ≤ a) (edge : r = 2*(a-1)) :
    Even (a-1) := by
  obtain ⟨B,⟨h,one⟩,bits,full⟩ := cube
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨i,ih⟩ := exists_ne h
  have less : ({h,i} : Finset (Fin a)).card < (univ : Finset (Fin a)).card := by
    simp [ih.symm]; omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card less
  simp at hj
  obtain ⟨jh,ji⟩ := hj
  obtain ⟨u,v⟩ := slice full one ih (bits i)
  obtain ⟨w,z⟩ := slice full one jh (bits j)
  obtain ⟨p,q⟩ := pair_slice full one ih jh (Ne.symm ji) bits
  have d := even_distance (bits i) (bits j)
  simp only [card_compl,Fintype.card_fin] at v z q d
  rw [Nat.even_iff]
  omega

theorem Cube.strict (cube : Cube K a r) (ha : 3 ≤ a) (even : Even a) :
    r < 2*(a-1) := by
  refine lt_of_le_of_ne (cube.bound (by omega)) (fun e => ?_)
  have h := cube.parity ha e
  rw [Nat.even_iff] at h even
  omega

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
