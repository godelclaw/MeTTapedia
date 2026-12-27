import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsCoordinates
import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsNesting

/-!
# A rank-one direction for each rectangle

An entry records the variables whose supports contain its cell. In
increment coordinates deleting a variable subtracts the same polynomial
at every cell of a single rectangle.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K R I J : Type*}

abbrev Cell (r : ℕ) := Fin r × Fin (r+1)

def Rectangles (U : σ → Set (Fin r × J)) :=
  ∀ e, ∃ (s : Set (Fin r)) (t : Set J), U e = s ×ˢ t

variable [Field K] [Fintype σ] {U : σ → Set (Fin r × J)}

noncomputable def board (K : Type*) [Field K] (U : σ → Set (Fin r × J)) :
    Matrix (Fin r) J (Poly σ K) :=
  Matrix.of fun i j => ∏ e ∈ through U (i,j), X e

noncomputable def linear (K : Type*) [Field K] (U : σ → Set (Fin r × J)) :
    Matrix (Fin r) J (Poly σ K) :=
  Matrix.of fun i j => pathSum K (through U (i,j))

theorem board_terms (K : Type*) [Field K] (U : σ → Set (Fin r × J)) :
    Monomials (board K U) := by
  intro i j
  have term : Single (board K U i j) :=
    Single.prod (s := through U (i,j)) (f := X) (fun _ _ => .var _)
  obtain ⟨m,c,_,eq⟩ := term
  exact ⟨m,c,eq⟩

theorem Laminar.transfer (h : Laminar U) (K : Type*) [Field K] :
    (linear K U).map (change K (ancestors U)) = board K U := by
  apply Matrix.ext
  intro i j
  exact (h.path (i,j)).image K

omit [Fintype σ] in
theorem erase_at (K : Type*) [Field K] (e : σ) (s : Finset σ) :
    suppress e (pathSum K s) = pathSum K s + if e ∈ s then -X e else 0 := by
  unfold pathSum
  rw [map_add,map_one,map_sum]
  have er : ∀ i ∈ s.erase e, suppress e (X i : Poly σ K) = X i :=
    fun i hi => by rw [suppress_X, ite_eq_right (mem_erase.mp hi).1]
  split
  · rename_i mem
    rw [← add_sum_erase _ _ mem, ← add_sum_erase _ X mem, suppress_X, ite_eq_left rfl,
      sum_congr rfl er,zero_add]
    abel
  · rename_i out
    rw [erase_eq_of_notMem out] at er
    rw [sum_congr rfl er,add_zero]

theorem Rectangles.directions (h : Rectangles U) (K : Type*) [Field K] :
    Directions (linear K U) := by
  intro e
  obtain ⟨s,t,rect⟩ := h e
  let v : J → K := fun j => if j ∈ t then 1 else 0
  refine ⟨C ∘ v, ⟨v,rfl⟩,fun i => ⟨if i ∈ s then -X e else 0,?_⟩⟩
  funext j
  simp only [Matrix.map_apply,linear,of_apply,erase_at,through_iff,rect,Set.mem_prod,
    Pi.add_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,v]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [hi,hj]

end Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
