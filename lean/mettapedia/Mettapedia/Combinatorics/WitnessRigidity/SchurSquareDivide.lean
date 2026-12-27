import Mettapedia.Combinatorics.WitnessRigidity.SchurSquareRank

/-!
# Dividing a quadratic that vanishes on a pair by its line equation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Detect.unit (d : Detect A s i) : ∃ x ∈ cut A s, x i = 1 := by
  obtain ⟨x,hx,ne⟩ := d
  exact ⟨_,(cut A s).smul_mem (x i)⁻¹ hx,by rw [Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ ne]⟩

theorem Plane.units (a : Plane A t) (hi : i ∈ t) (hj : j ∈ t) (ne : i ≠ j) :
    ∃ x ∈ A, x i = 1 ∧ x j = 0 := by
  obtain ⟨x,hx,e⟩ := (a.general.pick (singleton_subset_iff.mpr hj) (by simp) hi
    (by simpa using ne)).unit
  exact ⟨x,cut_le _ _ hx,e,(mem_cut.mp hx).2 j (mem_singleton_self _)⟩

/-- On t every such quadratic agrees with a product involving f. -/
def Divides (A : Code I) (t : Finset I) (i j : I) (f : I → ℚ) : Prop :=
  ∀ x ∈ A*A, x i = 0 → x j = 0 → ∃ y ∈ A, ∀ k ∈ t, x k = f k * y k

theorem Plane.divide (a : Plane A t) (many : 5 ≤ t.card) (small : dim (A*A) t ≤ 5)
    (hi : i ∈ t) (hj : j ∈ t) (ne : i ≠ j) :
    ∃ f, Divides A t i j f ∧ ∀ k ∈ t \ {i,j}, f k ≠ 0 := by
  have sub : ({i,j} : Finset I) ⊆ t := insert_subset hi (singleton_subset_iff.mpr hj)
  have size : ({i,j} : Finset I).card = 2 := by simp [ne]
  obtain ⟨f,hf,nz⟩ := a.form sub size
  refine ⟨f,?_,nz⟩
  intro x hx l r
  have inc : restrict t x ∈ part (cut (A*A) {i,j}) t :=
    ⟨x,mem_cut.mpr ⟨hx,by simp [l,r]⟩,rfl⟩
  rw [← a.fill a sub size many small hf nz] at inc
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := mem_part.mp inc
  exact ⟨y,hy,fun k hk => (h ⟨k,hk⟩).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
