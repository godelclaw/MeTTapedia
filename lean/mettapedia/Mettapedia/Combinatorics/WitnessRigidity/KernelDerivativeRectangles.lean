import Mettapedia.Combinatorics.WitnessRigidity.KernelDerivativeDirection

/-!
# Partial derivatives and the negative Euler derivation

The negative Euler derivation isolates the all-ones term after
adding back the matrix. No integer needs to be inverted.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelDerivative
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K]

theorem partial_path (s : Finset σ) (e : σ) :
    pderiv e (pathSum K s) = if e ∈ s then 1 else 0 := by
  simp [pathSum,map_sum,pderiv_X,Pi.single_apply]

noncomputable def negativeEuler (σ K : Type*) [Field K] : Diff σ K :=
  mkDerivation K (fun i => -(X i : Poly σ K))

theorem euler_path (s : Finset σ) :
    negativeEuler σ K (pathSum K s) = -pathSum K s + 1 := by
  have one : negativeEuler σ K 1 = 0 := by simp
  rw [pathSum,map_add,map_sum,one]
  simp only [negativeEuler,mkDerivation_X,sum_neg_distrib]
  abel

variable [Fintype σ] [Fintype J] {U : σ → Set (Fin r × J)}

theorem rectangle {e : σ} {s : Set (Fin r)} {t : Set J} (rect : U e = s ×ˢ t) :
    flag K s ∈ outputs (linear K U) ∨ flag K t ∈ constants (linear K U) := by
  apply KernelDerivative.alternative (pderiv e) 0
  intro i
  funext k
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ t <;>
    simp [linear,partial_path,through_iff,rect,flag,hi,hk]

theorem root :
    (1 : Fin r → K) ∈ outputs (linear K U) ∨ (1 : J → K) ∈ constants (linear K U) := by
  apply KernelDerivative.alternative (negativeEuler σ K) (fun _ => -1)
  intro i
  funext k
  simp [linear,euler_path]

theorem alternatives {L : σ → Set (Fin r)} {R : σ → Set J}
    (rect : ∀ e, U e = L e ×ˢ R e) (t : Option σ) :
    axis K L t ∈ outputs (linear K U) ∨ axis K R t ∈ constants (linear K U) := by
  cases t with
  | none => exact root
  | some e => exact rectangle (rect e)

theorem generators (rect : Rectangles U) (big : Large (linear K U)) :
    constants (linear K U) = Submodule.span K
      {v | v ∈ constants (linear K U) ∧ binary v} := by
  choose L R eq using rect
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · apply (rectangles_sum K eq).generators big (alternatives eq)
    exact fun t _ _ hit => ⟨hit,binary_axis _ _⟩
  · intro v hv
    exact hv.1

end Mettapedia.Combinatorics.WitnessRigidity.KernelDerivative
