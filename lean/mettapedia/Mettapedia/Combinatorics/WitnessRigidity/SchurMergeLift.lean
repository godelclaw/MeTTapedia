import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeKernel

/-!
# A multiplier on merged positions lifts through a contained kernel
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem collapse_same (m : x ∈ shrink w s A) (hi : i ∈ s) (hj : j ∈ s) : x i = x j := by
  obtain ⟨y,_,rfl⟩ := m
  rw [collapse_in w y hi,collapse_in w y hj]

omit [Fintype I] in
theorem collapse_constant (a : Full (shrink w s A)) (h : Stable (shrink w s A) f)
    (hi : i ∈ s) (hj : j ∈ s) : f i = f j := by
  obtain ⟨x,hx,ne⟩ := a j
  have eq := collapse_same (h x hx) hi hj
  rw [Pi.mul_apply,Pi.mul_apply,collapse_same hx hi hj] at eq
  exact mul_right_cancel₀ ne eq

omit [Fintype I] in
theorem collapse_mul (eq : ∀ i ∈ s, ∀ j ∈ s, f i = f j) (w x : I → ℚ) :
    collapse w s (f*x) = f * collapse w s x := by
  funext i
  rw [Pi.mul_apply]
  by_cases m : i ∈ s
  · rw [collapse_in _ _ m,collapse_in _ _ m,tally_sum,tally_sum,mul_sum]
    exact sum_congr rfl fun j hj => by rw [Pi.mul_apply,eq j hj i m,mul_left_comm]
  rw [collapse_out _ _ m,collapse_out _ _ m,Pi.mul_apply]

omit [Fintype I] in
theorem Connected.shrink (h : Connected A) (a : Full (SchurCode.shrink w s A))
    (sub : (collapse w s).ker ≤ A) : Connected (SchurCode.shrink w s A) := by
  intro f st
  refine h f fun x hx => ?_
  have eq : collapse w s (f*x) = f*collapse w s x :=
    collapse_mul (fun _ hi _ hj => collapse_constant a st hi hj) _ _
  obtain ⟨y,hy,k⟩ := st _ ⟨x,hx,rfl⟩
  have d : f*x - y ∈ (collapse w s).ker := by
    rw [LinearMap.mem_ker,map_sub,k,eq,sub_self]
  simpa only [sub_add_cancel] using add_mem (sub d) hy

theorem shrink_rank (yes : s.Nonempty) (ne : ∀ i ∈ s, w i ≠ 0)
    (sub : (collapse w s).ker ≤ A) :
    Rank (shrink w s A) + s.card = Rank A + 1 := by
  have eq := image_rank (collapse w s) A
  rw [inf_eq_right.mpr sub] at eq
  rw [← collapse_kernel_rank yes ne,← add_assoc,← eq]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
