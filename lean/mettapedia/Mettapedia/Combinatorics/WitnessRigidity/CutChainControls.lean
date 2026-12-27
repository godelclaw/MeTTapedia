import Mettapedia.Combinatorics.WitnessRigidity.CutChainPairs
import Mathlib.FieldTheory.Finite.Basic

/-!
# Two controls for local transfer and rank addition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

abbrev F₂ := ZMod 2

def even : Space F₂ (Fin 3) :=
  LinearMap.ker ((LinearMap.proj (0 : Fin 3) : (Fin 3 → F₂) →ₗ[F₂] F₂) + (LinearMap.proj (1 : Fin 3) : (Fin 3 → F₂) →ₗ[F₂] F₂) + (LinearMap.proj (2 : Fin 3) : (Fin 3 → F₂) →ₗ[F₂] F₂) :
    (Fin 3 → F₂) →ₗ[F₂] F₂)

def line : Space F₂ (Fin 3) := span F₂ {(1 : Fin 3 → F₂)}

theorem local_masks : Local line even := by
  intro t _
  have g : ∀ i : Fin 3, ∃ d : Fin 3 → F₂, d i ≠ 0 ∧ d 0 + d 1 + d 2 = 0 := by
    decide +kernel
  obtain ⟨d,a,b⟩ := g t
  refine ⟨d,a,?_⟩
  intro x hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  rw [mul_smul_comm,mul_one]
  exact even.smul_mem r (show d ∈ even from b)

theorem no_global_mask :
    ¬ ∃ d : Fin 3 → F₂, (∀ t, d t ≠ 0) ∧ ∀ x ∈ line, d * x ∈ even := by
  rintro ⟨d,a,b⟩
  have g := b 1 (subset_span (Set.mem_singleton _))
  rw [mul_one] at g
  exact (show ∀ u : Fin 3 → F₂, (∀ t, u t ≠ 0) → u 0 + u 1 + u 2 ≠ 0 by decide +kernel)
    d a g

theorem constant_product (I J K : Type*) [Fintype I] [Field K] :
    Represents (fun _ : I → J => (1:K)) (fun _ : Unit => 1)
      (fun _ _ _ => 1) := by
  intro x
  simp [productOn]

theorem constant_fails (I J K : Type*) [DecidableEq I] [Nonempty J] [Field K] (s : Finset I) :
    ¬ Excludes (fun _ : I → J => (1:K)) s := by
  intro h
  let y : I → J := fun _ => Classical.arbitrary J
  have e : productOn s (fun _ _ => (1:K) : I → J → K) = (fun _ => 1) := by
    funext x
    simp [productOn]
  apply h (fun _ _ => 1) (fun u => one_ne_zero (show (1:K) = 0 from
    congrFun (e.symm.trans u) y))
  rw [e]
  exact subset_span (Set.mem_range.mpr ⟨y,rfl⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
