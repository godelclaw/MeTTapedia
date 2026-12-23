import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceUnbounded

/-!
# The smallest observable projection of an eigenfunction of the cube
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}

def Eigen (l : ℤ) (v : (I → Bool) → ℤ) :=
  ∀ x, ∑ i, v (flip i x) = l * v x

def cylinder (s : Finset I) (x : I → Bool) :=
  univ.filter (fun y : I → Bool => ∀ i ∈ s, x i = y i)

def mass (v : (I → Bool) → ℤ) (s : Finset I) (x : I → Bool) :=
  ∑ y ∈ cylinder s x, v y

theorem mem (y : I → Bool) : y ∈ cylinder s x ↔ ∀ i ∈ s, x i = y i := by
  simp [cylinder]

theorem singleton (x : I → Bool) : mass v univ x = v x := by
  have he : cylinder univ x = {x} := by
    ext y
    rw [mem,mem_singleton]
    exact ⟨fun h => funext (fun i => (h i (mem_univ i)).symm),by rintro rfl; simp⟩
  rw [mass,he,sum_singleton]

theorem same_cylinder {i : I} (hi : i ∉ s) (x : I → Bool) :
    ∑ y ∈ cylinder s x, v (flip i y) = mass v s x := by
  refine sum_bij' (fun y _ => flip i y) (fun y _ => flip i y) ?_ ?_
    (fun y _ => twice i y) (fun y _ => twice i y) (fun _ _ => rfl)
  all_goals
    intro y hy
    exact (mem _).mpr (fun j hj => ((mem _).mp hy j hj).trans
      (flip_away (show j ≠ i from fun h => hi (h ▸ hj)) y).symm)

theorem cross {i : I} (hi : i ∈ s) (x : I → Bool) :
    (∑ y ∈ cylinder s x, v (flip i y)) + mass v s x = mass v (s.erase i) x := by
  let S := cylinder (s.erase i) x
  have he : S.filter (fun y => x i = y i) = cylinder s x := by
    ext y
    simp only [S,mem_filter,mem]
    constructor
    · rintro ⟨h,h'⟩ j hj
      by_cases he : j = i
      · rwa [he]
      exact h j (mem_erase.mpr ⟨he,hj⟩)
    exact fun h => ⟨fun j hj => h j (mem_erase.mp hj).2,h i hi⟩
  have hh : ∑ y ∈ cylinder s x, v (flip i y) = ∑ y ∈ S with x i ≠ y i, v y := by
    rw [← he]
    refine sum_bij' (fun y _ => flip i y) (fun y _ => flip i y) ?_ ?_
      (fun y _ => twice i y) (fun y _ => twice i y) (fun _ _ => rfl)
    all_goals
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨(mem _).mpr (fun j hj => ((mem _).mp hy j hj).trans
        (flip_away (mem_erase.mp hj).1 y).symm),?_⟩
      rw [flip_at]
      revert hxy
      cases x i <;> cases y i <;> decide
  rw [hh,add_comm,mass,← he]
  exact sum_filter_add_sum_filter_not S (fun y => x i = y i) _

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
