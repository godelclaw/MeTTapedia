import Mettapedia.Combinatorics.WitnessRigidity.SchurCutGeneral

/-!
# Changing the scale at each position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def scaled (A : Code I) (x : I → ℚ) : Code I := A.map (diag x)

omit [Fintype I] in
theorem mem_scaled : f ∈ scaled A x ↔ ∃ y ∈ A, x*y = f := Iff.rfl

omit [Fintype I] in
theorem scaled_le (h : x ∈ A) (B : Code I) : scaled B x ≤ A*B := by
  rintro _ ⟨y,hy,rfl⟩
  exact mul_mem_mul h hy

omit [Fintype I] in
theorem scaled_mul (x : I → ℚ) (A B : Code I) : scaled (A*B) x = scaled A x * B := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [diag_apply]
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact mul_mem_mul (mem_scaled.mpr ⟨a,ha,rfl⟩) hb
    intro a b ha hb
    rw [mul_add]
    exact add_mem ha hb
  apply Submodule.mul_le.mpr
  rintro _ ⟨a,ha,rfl⟩ b hb
  exact mem_scaled.mpr ⟨_,mul_mem_mul ha hb,(mul_assoc _ _ _).symm⟩

omit [Fintype I] in
theorem part_mul (A B : Code I) (s : Finset I) : part (A*B) s = part A s * part B s := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      exact mul_mem_mul (show restrict s a ∈ part A s from ⟨a,ha,rfl⟩)
        (show restrict s b ∈ part B s from ⟨b,hb,rfl⟩)
    intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
  apply Submodule.mul_le.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact ⟨_,mul_mem_mul ha hb,rfl⟩

theorem dim_scaled (A : Code I) (x : I → ℚ) (t : Finset I) :
    dim (scaled A x) t = dim A (t.filter fun i => x i ≠ 0) := by
  let L := (restrict t).comp (diag x)
  have eq : A ⊓ L.ker = cut A (t.filter fun i => x i ≠ 0) := by
    ext y
    rw [mem_cut,Submodule.mem_inf,LinearMap.mem_ker,funext_iff]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h i m
      obtain ⟨it,hi⟩ := mem_filter.mp m
      exact (mul_eq_zero.mp (show x i * y i = 0 from h ⟨i,it⟩)).resolve_left hi
    intro h i
    change x i * y i = 0
    by_cases ne : x i = 0
    · rw [ne,zero_mul]
    rw [h _ (mem_filter.mpr ⟨i.property,ne⟩),mul_zero]
  have k := image_rank L A
  rw [eq] at k
  unfold dim part scaled
  rw [← Submodule.map_comp]
  exact Nat.add_right_cancel (k.trans (short A _).symm)

theorem dim_scaled_on (A : Code I) (h : ∀ i ∈ t, x i ≠ 0) :
    dim (scaled A x) t = dim A t := by
  rw [dim_scaled,filter_true_of_mem h]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
