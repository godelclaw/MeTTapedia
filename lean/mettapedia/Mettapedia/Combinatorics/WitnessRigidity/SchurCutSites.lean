import Mettapedia.Combinatorics.WitnessRigidity.SchurCutScale

/-!
# Local elementary facts about columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem full_detect (h : Full A) (i : I) : Detect A ∅ i := by
  obtain ⟨x,hx,ne⟩ := h i
  exact ⟨x,mem_cut.mpr ⟨hx,by simp⟩,ne⟩

theorem single (h : Full A) (i : I) : Free A {i} :=
  (free_empty A).insert (full_detect h i)

theorem one_dim (h : Full A) (ne : s.Nonempty) : 1 ≤ dim A s := by
  obtain ⟨i,hi⟩ := ne
  have cmp := dim_mono A (singleton_subset_iff.mpr hi)
  rwa [single h,card_singleton] at cmp

theorem full_of_general {n : ℕ} (a : General A univ n) : Full A := by
  intro i
  obtain ⟨x,hx,ne⟩ := a.pick (empty_subset _) (by simp) (mem_univ i) (by simp)
  exact ⟨x,cut_le _ _ hx,ne⟩

omit [Fintype I] in
theorem part_scaled (A : Code I) (x : I → ℚ) (s : Finset I) :
    part (scaled A x) s = scaled (part A s) (restrict s x) := by
  unfold part scaled
  rw [← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem dim_product (a : Full A) (B : Code I) (s : Finset I) : dim B s ≤ dim (A*B) s := by
  obtain ⟨x,hx,nz,_⟩ := generic a B
  have cmp := dim_bound (scaled_le hx B) s
  rwa [dim_scaled_on B (fun i _ => nz i)] at cmp

omit [Fintype I] in
theorem cut_product (x₀ : ∀ i ∈ s, x i = 0) (hx : x ∈ A) :
    scaled B x ≤ cut (A*B) s := by
  rintro _ ⟨y,hy,rfl⟩
  refine mem_cut.mpr ⟨mul_mem_mul hx hy,fun i hi => ?_⟩
  rw [diag_apply,Pi.mul_apply,x₀ i hi,zero_mul]

theorem outside (hx : x ∈ cut A s) (B : Code I) (t : Finset I) :
    dim (A*B) s + dim B (t.filter fun i => x i ≠ 0) ≤ dim (A*B) (s ∪ t) := by
  obtain ⟨ha,z⟩ := mem_cut.mp hx
  rw [dim_union,← dim_scaled]
  exact Nat.add_le_add_left (dim_bound (cut_product z ha) t) _

omit [Fintype I] in
theorem cut_mul (A B : Code I) (s : Finset I) : cut A s * B ≤ cut (A*B) s := by
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  exact cut_product (mem_cut.mp hx).2 (cut_le A s hx) (B := B) (mem_scaled.mpr ⟨_,hy,rfl⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
