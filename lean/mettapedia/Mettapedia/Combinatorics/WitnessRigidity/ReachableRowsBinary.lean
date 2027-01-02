import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsGenerators
import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsReflection

/-!
# Binary generators for the constant part of a rectangle matrix

The root and the column indicators generate all constant relations.
Only the indicators which themselves are relations are retained. The
rectangle family need not be laminar in increment coordinates.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

open LaminarMinors

variable [Field K] [Fintype σ] {U : σ → Set (Fin r × J)}
  {L : σ → Set (Fin r)} {R : σ → Set J}

noncomputable def axis (K : Type*) [Field K] (S : σ → Set I) : Option σ → I → K
  | none => 1
  | some e => flag K (S e)

noncomputable def scale (K : Type*) [Field K] : Option σ → Poly σ K
  | none => 1
  | some e => X e

theorem rectangles_sum (K : Type*) [Field K] (rect : ∀ e, U e = L e ×ˢ R e) :
    Expansion (linear K U) (axis K L) (axis K R) (scale K) := by
  intro i
  funext j
  simp only [linear,of_apply,pathSum,through,sum_filter,Fintype.sum_option,
    Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,axis,scale,Pi.one_apply,
    map_one,mul_one,add_right_inj]
  apply sum_congr rfl
  intro e _
  by_cases hi : i ∈ L e <;> by_cases hj : j ∈ R e <;> simp [rect,flag,hi,hj]

variable [Fintype J] [NeZero (2 : K)]

theorem rectangles_alt (rect : ∀ e, U e = L e ×ˢ R e) (t : Option σ) :
    axis K L t ∈ outputs (linear K U) ∨ axis K R t ∈ constants (linear K U) := by
  cases t with
  | none => exact root_alternative
  | some e => exact alternative (rect e)

def binary (v : J → K) := ∀ j, v j = 0 ∨ v j = 1

omit [Fintype σ] [Fintype J] [NeZero (2 : K)] in
theorem binary_axis (R : σ → Set J) (t : Option σ) : binary (axis K R t) := by
  intro j
  cases t with
  | none => exact .inr rfl
  | some e => by_cases h : j ∈ R e <;> simp [axis,flag,h]

theorem binary_span (rect : Rectangles U) (big : Large (linear K U)) :
    constants (linear K U) = Submodule.span K
      {v | v ∈ constants (linear K U) ∧ binary v} := by
  choose L R eq using rect
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · apply (rectangles_sum K eq).generators big (rectangles_alt eq)
    exact fun t _ _ hit => ⟨hit,binary_axis _ _⟩
  · intro v hv
    exact hv.1

theorem missing (rect : ∀ e, U e = L e ×ˢ R e) (big : Large (linear K U))
    (pos : 0 < WideMinors.count (linear K U)) (root : 1 ∈ outputs (linear K U)) :
    ∃ e, U e ≠ ∅ ∧ flag K (L e) ∉ outputs (linear K U) := by
  by_contra! no
  have le : constants (linear K U) ≤ Submodule.span K (∅ : Set (J → K)) := by
    apply (rectangles_sum K rect).generators big (rectangles_alt rect)
    intro t out nz _
    cases t with
    | none => exact (out root).elim
    | some e =>
      have nonempty : U e ≠ ∅ := by
        intro empty
        have hR : (R e).Nonempty := by
          by_contra h
          apply nz
          funext j
          simp [axis,flag,Set.not_nonempty_iff_eq_empty.mp h]
        obtain ⟨j,hj⟩ := hR
        apply out
        have zero : axis K L (some e) = 0 := by
          funext i
          have hi : i ∉ L e := fun hi =>
            (show (i,j) ∈ (∅ : Set (Fin r × J)) from
              empty ▸ (rect e).symm ▸ (show (i,j) ∈ L e ×ˢ R e from ⟨hi,hj⟩)).elim
          simp [axis,flag,hi]
        rw [zero]; exact Submodule.zero_mem _
      exact (out (no e (Set.nonempty_iff_ne_empty.mpr nonempty))).elim
  rw [Submodule.span_empty,le_bot_iff] at le
  rw [WideMinors.count,le] at pos
  simp at pos

end Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
