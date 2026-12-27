import Mettapedia.Combinatorics.WitnessRigidity.CutChainSwitch

/-!
# Exchange with a forbidden diagonal suffices on any two sites inside the new block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

omit [Fintype I] [Fintype J] in
theorem exchange {i j : I} (a : i ∈ s) (b : j ∈ s) (x y : I → J) :
    joinAt s (x ∘ Equiv.swap i j) y = joinAt s x y ∘ Equiv.swap i j := by
  funext k
  by_cases e : k = i
  · simp [e,joinAt,a,b]
  by_cases d : k = j
  · simp [d,joinAt,a,b]
  simp [joinAt,Equiv.swap_apply_of_ne_of_ne e d]

omit [Fintype I] [Fintype J] in
theorem pair {i j : I} (a : i ∈ s) (b : j ∈ s) (d : i ≠ j)
    (diag : ∀ x, x i = x j → F x = 0)
    {r : K} (swap : ∀ x, F x = r * F (x ∘ Equiv.swap i j)) : Switches F s := by
  intro x
  refine ⟨x ∘ Equiv.swap i j,{i},r,fun y => ⟨?_,?_⟩⟩
  · simp only [sectionOf,exchange a b]
    exact swap _
  apply diag
  simp [joinAt,a,b,d.symm]

theorem pair_excludes (room : 2 ≤ s.card)
    (diag : ∀ x, ¬ Function.Injective x → F x = 0)
    (swap : ∀ i j, i ≠ j → ∃ r : K, ∀ x, F x = r * F (x ∘ Equiv.swap i j)) :
    Excludes F s := by
  obtain ⟨i,a,j,b,d⟩ := Finset.one_lt_card.mp room
  obtain ⟨r,h⟩ := swap i j d
  exact (pair a b d (fun x e => diag x (fun f => d (f e))) h).excludes

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
