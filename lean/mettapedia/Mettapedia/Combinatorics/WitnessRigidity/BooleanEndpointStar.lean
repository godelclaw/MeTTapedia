import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointKernel

/-!
# A family of binary arrays from a tree with two central vertices

A singleton column is incident only to the all-ones row. The others
have a row for each edge of a tree. The side of a leaf is selectable.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

abbrev Vertex (m : ℕ) := Fin (m+3)

def left (m : ℕ) : Vertex m := (0 : Fin (m+2)).succ
def right (m : ℕ) : Vertex m := (0 : Fin (m+1)).succ.succ
def leaf (i : Fin m) : Vertex m := i.succ.succ.succ
def side (b : Bool) (m : ℕ) := if b then right m else left m
def sign (K : Type*) [Field K] (b : Bool) : K := if b then 1 else -1

def edge (K : Type*) [Field K] (x y : Vertex m) (z : Vertex m) : K :=
  (if z = x then 1 else 0) + (if z = y then 1 else 0)

def star (K : Type*) [Field K] (t : Fin m → Bool) : ArrayM (m+2) K :=
  Matrix.of (Fin.cons 1 (Fin.cons (edge K (left m) (right m))
    fun i => edge K (leaf i) (side (t i) m)))

theorem edge_binary (K : Type*) [Field K] {x y : Vertex m} (ne : x ≠ y) :
    ReachableRows.binary (edge K x y) := by
  intro z
  by_cases eq : z = x
  · simp [eq,edge,ne]
  simp [eq,edge]
  exact or_iff_not_imp_left.mpr not_not.mp

theorem star_binary (K : Type*) [Field K] (t : Fin m → Bool) :
    ∀ i, ReachableRows.binary (star K t i) := by
  intro i
  cases i using Fin.cases with
  | zero => intro j; exact .inr rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => exact edge_binary K (x := left m) (y := right m) (fun e =>
      Fin.succ_ne_zero _ (Fin.succ_injective _ e.symm))
    | succ i =>
      change ReachableRows.binary (edge K (leaf i) (side (t i) m))
      apply edge_binary
      unfold side leaf left right
      split
      · exact fun e => Fin.succ_ne_zero _
          (Fin.succ_injective _ (Fin.succ_injective _ e))
      · exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)

theorem dot_edge (x y : Vertex m) (v : Vertex m → K) :
    edge K x y ⬝ᵥ v = v x + v y := by
  simp [dotProduct,edge,add_mul,ite_mul,sum_add_distrib]

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
