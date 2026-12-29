import Mettapedia.Combinatorics.WitnessRigidity.ReadProductPairs
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScale

/-!
# Gluing independent local permutations on disjoint coordinate sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} {U : J → Finset I} {S T : Finset I} {i : I} {j : J}

def project (S : Finset I) (x : I → X) : ↥S → X := fun i => x i.val

def Apart (U : J → Finset I) := ∀ j k i, i ∈ U j → i ∈ U k → j = k

structure Acts (U : J → Finset I) (shift : ∀ j, Equiv.Perm (↥(U j) → X))
    (σ : Equiv.Perm (I → X)) : Prop where
  onPart : ∀ j x, project (U j) (σ x) = shift j (project (U j) x)
  outside : ∀ i, (∀ j, i ∉ U j) → ∀ x, σ x i = x i

theorem glue [Fintype I] [Fintype X] (hu : Apart U)
    (shift : ∀ j, Equiv.Perm (↥(U j) → X)) :
    ∃ σ, Acts U shift σ := by
  let f (x : I → X) (i : I) := if h : ∃ j, i ∈ U j then
    shift h.choose (project _ x) ⟨i,h.choose_spec⟩ else x i
  have he (j) (x) : project (U j) (f x) = shift j (project (U j) x) := by
    funext i
    have hh : ∃ j, i.val ∈ U j := ⟨j,i.property⟩
    change f x i.val = _
    rw [show f x i.val = shift hh.choose (project _ x) ⟨i.val,hh.choose_spec⟩ from
      dite_eq_left hh]
    have aux (k : J) (hk : i.val ∈ U k) :
        shift k (project _ x) ⟨i.val,hk⟩ = shift j (project (U j) x) i := by
      have eq := hu k j i.val hk i.property
      subst k
      rfl
    exact aux _ _
  have ho (i) (hi : ∀ j, i ∉ U j) (x) : f x i = x i :=
    dite_eq_right (not_exists.mpr hi)
  have hf : Function.Injective f := by
    intro x z hh
    funext i
    by_cases h : ∃ j, i ∈ U j
    · obtain ⟨j,hj⟩ := h
      have hv : project (U j) x = project (U j) z :=
        (shift j).injective (by rw [← he,← he,hh])
      exact congrFun hv ⟨i,hj⟩
    rw [← ho i (not_exists.mp h) x,← ho i (not_exists.mp h) z,hh]
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,he,ho⟩

theorem project_expect [Fintype I] [Fintype X] [Nonempty X] (S : Finset I)
    (f : (↥S → X) → ℝ) : (𝔼 x : I → X, f (project S x)) = 𝔼 u, f u := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => X)
  rw [Fintype.expect_equiv e (fun x => f (project S x)) (fun y => f y.1) (fun _ => rfl)]
  simp [pair_expect]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
