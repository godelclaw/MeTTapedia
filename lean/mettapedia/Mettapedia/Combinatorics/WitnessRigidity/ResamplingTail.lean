import Mettapedia.Combinatorics.WitnessRigidity.ResamplingBounds

/-!
# How much probability can a list of differences carry?

For fixed y a list of q differences permits at most q alternatives.
Summing over a class cancels its population. The packing bound then
counts classes across contexts.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def hit (B : Finset X) (p : X × X) : ℝ := if shift p ∈ B then 1 else 0

omit [DecidableEq Y] [AddCommGroup Y] in
theorem hit_count (B R : Finset X) (x : X) :
    ∑ y ∈ R, hit B (x,y) ≤ (#B : ℝ) := by
  have t : #(R.filter fun y => shift (x,y) ∈ B) ≤ #B :=
    card_le_card_of_injOn (fun y => shift (x,y))
      (fun _ i => (mem_filter.mp i).2) (fun _ _ _ _ e => sub_right_inj.mp e)
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast t

omit [AddCommGroup Y] in
theorem class_count (S B : Finset X) (f : X → Y) :
    (∑ y ∈ S, ∑ z ∈ cell S f (f y), (#(cell S f (f y)) : ℝ)⁻¹ * hit B (y,z))
      ≤ (#(S.image f) : ℝ) * #B := by
  rw [← sum_fiberwise_of_maps_to (fun y hy => mem_image_of_mem f hy),
    ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨x,i,rfl⟩ := mem_image.mp hb
  have a := cell_pos i f
  calc
    _ ≤ ∑ _ ∈ cell S f (f x), (#(cell S f (f x)) : ℝ)⁻¹ * #B := by
      apply sum_le_sum
      intro y hy
      rw [(mem_filter.mp hy).2,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hit_count _ _ _) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

def freq (h : Regular f H) (s : GroupSet S) (B : Finset X) :=
  (sample h s).mean (fun t => hit B t.2)

theorem spread (h : Regular f H) (s : GroupSet S) (B : Finset X) :
    (mass H S : ℝ) * freq h s B ≤ (#(S.image f) : ℝ)^2 * #B := by
  have p := h.mass_pos s
  unfold freq Law.mean sample
  simp only [LinearMap.coe_mk,AddHom.coe_mk,trial_sum,resample]
  have k := h.pack s
  calc
    _ = ∑ x ∈ S, ∑ y ∈ ker H S x, ∑ z ∈ cell (ker H S x) f (f y),
        (#(cell (ker H S x) f (f y)) : ℝ)⁻¹ * hit B (y,z) := by
      simp only [show instances S (ker H S) = mass H S from rfl,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      rw [mul_inv, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
    _ ≤ ∑ x ∈ S, (#((ker H S x).image f) : ℝ) * #B :=
      sum_le_sum fun _ _ => class_count _ _ _
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by positivity)

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
