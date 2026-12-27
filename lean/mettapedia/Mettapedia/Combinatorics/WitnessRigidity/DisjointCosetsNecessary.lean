import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsBasis

/-!
# A Boolean general-position obstruction for every extremal minor

After adjoining an all-ones row, every set of as many columns as
rows must be linearly independent. This is affine general position
in a Boolean cube of dimension one less.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

open LaminarMinors MonomialChart

variable [Fintype σ] [Fintype J] [Field K] [CharZero K]
  {U : σ → Set (Fin r × J)} {j : Fin r → J}
  {a : ℕ}

def Cube (K : Type*) [Field K] (a r : ℕ) :=
  ∃ D : Table a (Fin r) K, (∃ i, D i = 1) ∧ (∀ i, binary (D i)) ∧
    ∀ c : Fin a → Fin r, Function.Injective c → minors D c ≠ 0

omit [CharZero K] in
theorem sees (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (dim : WideMinors.count (board K U) = a) (hit : Attains (board K U) j)
    (c : Fin a → Fin r) (inj : Function.Injective c)
    (v : J → K) (mem : v ∈ constants (board K U))
    (zero : ∀ l, v (j (c l)) = 0) : v = 0 := by
  rw [← lam.transfer K] at big dim hit mem
  have h := lam.forest.chart K
  rw [chart_constants h] at mem
  rw [WideMinors.count,chart_constants h] at dim
  refine hit.detects h ((chart_large h).mp big) (by rw [lam.transfer]; exact board_terms K U)
    (rect.directions K) mem (t := univ.image c) ?_ ?_
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    exact dim.le
  · intro l hl
    obtain ⟨k,_,rfl⟩ := mem_image.mp hl
    exact zero k

theorem basis (lam : Laminar U) (rect : Rectangles U)
    (big : Large (board K U)) (pos : 0 < a) (dim : WideMinors.count (board K U) = a)
    (hit : Attains (board K U) j) :
    ∃ B : Table a J K, LinearIndependent K (fun i => B i) ∧ (∃ i, B i = 1) ∧
      (∀ i, binary (B i)) ∧ Submodule.span K (Set.range (fun i => B i)) = constants (board K U) := by
  have gen : constants (board K U) = Submodule.span K
      {v | v ∈ constants (board K U) ∧ binary v} := by
    rw [← lam.transfer K] at big ⊢
    rw [chart_constants (lam.forest.chart K)]
    exact binary_span rect ((chart_large (lam.forest.chart K)).mp big)
  have room : a ≤ r := by
    obtain ⟨s,T,f,sat⟩ := big.close
    rw [← dim,sat.count big f]
    simpa using card_le_univ s
  have : Nonempty J := ⟨j ⟨0,pos.trans_le room⟩⟩
  exact choose_basis _ dim (ones lam rect big (dim.symm ▸ pos) hit) gen

theorem necessary (lam : Laminar U) (rect : Rectangles U)
    (big : Large (board K U)) (pos : 0 < a) (dim : WideMinors.count (board K U) = a)
    (hit : Attains (board K U) j) : Cube K a r := by
  obtain ⟨B,li,⟨i,hi⟩,bits,span⟩ := basis lam rect big pos dim hit
  refine ⟨B.submatrix id j,⟨i,?_⟩,fun k l => bits k (j l),fun c inj => ?_⟩
  · funext l; simp [hi]
  exact basis_restrict li span (j ∘ c) (sees lam rect big dim hit c inj)

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
