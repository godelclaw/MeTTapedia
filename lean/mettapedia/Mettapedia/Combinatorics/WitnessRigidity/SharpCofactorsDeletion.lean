import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointPairs
import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsFactorial

/-!
# A deletion tests all orderings of the same columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
open Finset Matrix MvPolynomial PrimitiveRows WideMinors MonomialChart LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {A : ArrayM r (Poly σ K)} {i : Fin (r+1)}

theorem cover : Covers (fun j : Fin (r+1) => j.succAbove) := by
  intro c _
  obtain ⟨j,hj⟩ : ∃ j, j ∉ Set.range c := by
    by_contra! h
    have le := Fintype.card_le_of_surjective c h
    simp at le
  refine ⟨j,?_⟩
  rw [Fin.range_succAbove]
  exact fun _ hx e => hj ((Set.mem_singleton_iff.mp e) ▸ hx)

theorem spark_iff : Spark A ↔ ∀ k, minor A k ≠ 0 := by
  refine ⟨fun h k => h k.succAbove Fin.succAbove_right_injective,fun h c inj => ?_⟩
  obtain ⟨k,sub⟩ := cover c inj
  obtain ⟨p,rfl⟩ := factor_list inj sub
  change ((A.submatrix id k.succAbove).submatrix id p).det ≠ 0
  rw [det_permute']
  exact mul_ne_zero (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom (Poly σ K))).ne_zero) (h k)

theorem relation : constants A = relations A := by
  ext v
  constructor
  · intro h
    exact h id
  intro h c
  rw [← evaluate]
  have sub : border (A.submatrix id c) ((C ∘ v) ∘ c) =
      (border A (C ∘ v)).submatrix id c := by
    ext x y
    cases x using Fin.cases <;> simp
  rw [sub]
  by_cases inj : Function.Injective c
  · let e := Equiv.ofBijective c (Finite.injective_iff_bijective.mp inj)
    change ((border A (C ∘ v)).submatrix id e).det = 0
    rw [det_permute',evaluate,show (C ∘ v) ⬝ᵥ cof A = 0 from h,mul_zero]
  obtain ⟨x,y,e,ne⟩ := Function.not_injective_iff.mp inj
  exact det_zero_of_column_eq ne (fun _ => by simp [e])

theorem count_eq : WideMinors.count A = dimension A := by
  rw [WideMinors.count,relation]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
