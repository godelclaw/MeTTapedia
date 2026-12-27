import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsPaths
import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsProjection

/-!
# Equality forces the all-ones vector into the constant row space

The argument uses a single extremal minor and full row rank. It
permits arbitrary codimension and other minors may vanish.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

open LaminarMinors MonomialChart

variable [Fintype σ] [Fintype J] [Field K] [CharZero K]
  {U : σ → Set (Fin r × J)} {j : Fin r → J}

omit [CharZero K] [Fintype J] in
theorem board_ne (K : Type*) [Field K] (i : Fin r) (l : J) : board K U i l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun k _ => X_ne_zero k)

omit [CharZero K] in
theorem path_injective (lam : Laminar U) (rect : Rectangles U)
    (big : Large (linear K U)) (pos : 0 < WideMinors.count (linear K U))
    (hit : Attains ((linear K U).map (change K (ancestors U))) j)
    (root : 1 ∈ outputs (linear K U)) (i : Fin r) :
    Function.Injective (fun l => through U (i,j l)) := by
  obtain ⟨d,y,hd,blind,eq⟩ := root
  have live : linear K U i ⬝ᵥ y ≠ 0 := by rw [eq,Pi.one_apply,map_one,mul_one]; exact hd
  have seen := hit.injective (lam.forest.chart K) big
    (by rw [lam.transfer]; exact board_terms K U) (rect.directions K) pos blind live
    (by rw [lam.transfer]; exact fun l => board_ne K _ _)
  rw [lam.transfer] at seen
  intro a b same
  apply seen
  change through U (i,j a) = through U (i,j b) at same
  simp only [Function.comp_apply,board,of_apply,same]

theorem ones_linear (lam : Laminar U) (rect : Rectangles U)
    (big : Large (linear K U)) (pos : 0 < WideMinors.count (linear K U))
    (hit : Attains ((linear K U).map (change K (ancestors U))) j) :
    1 ∈ constants (linear K U) := by
  by_contra no
  have root := root_alternative.resolve_right no
  have dist := path_injective lam rect big pos hit root
  have dir := rect.directions K
  choose L R eq using rect
  have bad := missing eq big pos root
  obtain ⟨s,T,f,sat⟩ := big.close
  let pr := fun a : ↥(sᶜ : Finset (Fin r)) => a.val
  have sees (v) (mem : v ∈ outputs (linear K U)) (zero : ∀ i, v (pr i) = 0) : v = 0 :=
    detect big f mem (fun i out => zero ⟨i,mem_compl.mpr out⟩)
  obtain ⟨k,out,nz,le⟩ := sparse eq lam root bad pr sees j dist
  have relation := (alternative (eq k)).resolve_left out
  have lt := hit.visible (lam.forest.chart K) big
    (by rw [lam.transfer]; exact board_terms K U) dir relation nz
    (t := univ.filter (fun l => j l ∈ R k)) (fun l h => by
      have n : j l ∉ R k := by simpa using h
      simp [flag,n])
  rw [sat.count big f] at lt
  rw [Fintype.card_coe,card_compl,Fintype.card_fin] at le
  exact le.not_gt lt

theorem ones (lam : Laminar U) (rect : Rectangles U)
    (big : Large (board K U)) (pos : 0 < WideMinors.count (board K U))
    (hit : Attains (board K U) j) : 1 ∈ constants (board K U) := by
  rw [← lam.transfer K] at big pos hit ⊢
  have h := lam.forest.chart K
  rw [chart_constants h]
  rw [WideMinors.count,chart_constants h] at pos
  exact ones_linear lam rect ((chart_large h).mp big) pos hit

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
