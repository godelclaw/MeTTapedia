import Mettapedia.Combinatorics.WitnessRigidity.SchurFiveLower

/-!
# Normalizing projective columns preserves cubic detection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

abbrev Spike (A : Code I) (o : I) := Detect (A*A*A) (Ordinary o) o

omit [Fintype I] in
theorem scaled_scaled (A : Code I) (x y : I → ℚ) :
    scaled (scaled A y) x = scaled A (x*y) := by
  unfold scaled
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro z
  exact (mul_assoc x y z).symm

omit [Fintype I] in
theorem scaled_both (A B : Code I) (x y : I → ℚ) :
    scaled A x * scaled B y = scaled (A*B) (x*y) := by
  rw [← scaled_mul,mul_comm A,← scaled_mul,scaled_scaled,mul_comm B A]

theorem Spike.scale (a : Spike A o) (ne : x o ≠ 0) : Spike (scaled A x) o := by
  obtain ⟨z,hz,nz⟩ := a
  obtain ⟨m,t⟩ := mem_cut.mp hz
  unfold Spike
  rw [scaled_both,scaled_both]
  refine ⟨(x*x*x)*z,mem_cut.mpr ⟨mem_scaled.mpr ⟨z,m,rfl⟩,?_⟩,?_⟩
  · intro j hj
    rw [Pi.mul_apply,t j hj,mul_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne ne) ne) nz

theorem Spike.normalize (a : Spike A o) (full : Full A) :
    ∃ x, (∀ i, x i ≠ 0) ∧ Letter (scaled A x) o := by
  obtain ⟨v,hv,nz,_⟩ := generic full A
  have n (i : I) : (1 / v : I → ℚ) i ≠ 0 := div_ne_zero one_ne_zero (nz i)
  exact ⟨1/v,n,mem_scaled.mpr ⟨v,hv,cancel nz _⟩,a.scale (n o)⟩

theorem Relation.scale (h : Relation w A) (nz : ∀ i, x i ≠ 0) :
    Relation (w/x) (scaled A x) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [diag_apply,tally_mul,cancel nz]
  exact h z hz

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
