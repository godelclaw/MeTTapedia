import Mettapedia.Combinatorics.WitnessRigidity.SchurPairKernel

/-!
# Replacing a group of columns by a single weighted observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def collapse (w : I → ℚ) (s : Finset I) : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := if i ∈ s then tally w s x else x i
  map_add' x y := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i ∈ s <;> simp [h]

abbrev shrink (w : I → ℚ) (s : Finset I) (A : Code I) := A.map (collapse w s)

omit [Fintype I] in
theorem collapse_in (w x : I → ℚ) (h : i ∈ s) : collapse w s x i = tally w s x :=
  by simp [collapse,h]

omit [Fintype I] in
theorem collapse_out (w x : I → ℚ) (h : i ∉ s) : collapse w s x i = x i :=
  by simp [collapse,h]

omit [Fintype I] in
theorem collapse_other (w x : I → ℚ) (d : Disjoint s t) :
    restrict t (collapse w s x) = restrict t x :=
  funext fun i => collapse_out _ _ (fun h => disjoint_left.mp d h i.property)

omit [Fintype I] in
theorem part_other (w : I → ℚ) (A : Code I) (d : Disjoint s t) :
    part (shrink w s A) t = part A t := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(collapse_other w x d).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,collapse_other w x d⟩

omit [Fintype I] in
theorem collapse_nonzero (a : Full A) (hx : x ∈ A) (ne : tally w s x ≠ 0) :
    Full (shrink w s A) := by
  intro i
  by_cases m : i ∈ s
  · exact ⟨_,⟨x,hx,rfl⟩,by rwa [collapse_in _ _ m]⟩
  obtain ⟨y,hy,n⟩ := a i
  exact ⟨_,⟨y,hy,rfl⟩,by rwa [collapse_out _ _ m]⟩

omit [Fintype I] in
theorem mem_collapse_ker (nonempty : s.Nonempty) :
    x ∈ (collapse w s).ker ↔ (∀ i ∉ s, x i = 0) ∧ tally w s x = 0 := by
  obtain ⟨i,m⟩ := nonempty
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h
    exact ⟨fun j n => (collapse_out w x n).symm.trans (h j),
      (collapse_in w x m).symm.trans (h i)⟩
  rintro ⟨z,k⟩ j
  by_cases n : j ∈ s
  · exact (collapse_in w x n).trans k
  exact (collapse_out w x n).trans (z j n)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
