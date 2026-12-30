import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignMoment

/-!
# Condition on a family of dilations preserving the same difference class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


structure Regular (d : ℕ) (C : Finset F) : Prop where
  large : 2 * Fintype.card F ≤ d*C.card
  excludes : 0 ∉ C
  stable : ∃ T : Finset F, T.card = C.card ∧
    ∀ a ∈ T, (C.image (a * ·)) = C ∧ a ≠ 0

def neighbors (C A : Finset F) (x : F) := A.filter fun y => y-x ∈ C

omit [Fintype F] in
theorem neighbors_eq (C A : Finset F) (x : F) :
    neighbors C A x = (C.filter fun z => z+x ∈ A).image (· + x) := by
  ext y
  simp only [neighbors,mem_filter,mem_image]
  constructor
  · intro h
    exact ⟨y-x,⟨h.2,by simpa using h.1⟩,by simp⟩
  · rintro ⟨z,⟨hz,h⟩,rfl⟩
    exact ⟨h,by simpa⟩

theorem error_eq (C A : Finset F) (x : F) (ha : a ≠ 0)
    (he : C.image (a * ·) = C) :
    error C A (a,x) =
      (Fintype.card F:ℝ)*(neighbors C A x).card - C.card * (A.card:ℝ) := by
  have h : error C A (a,x) = ∑ z ∈ C, bias A (z+x) := by
    conv => rhs; rw [← he]
    rw [sum_image (mul_right_injective₀ ha).injOn]
    rfl
  have hh : ∑ z ∈ C, Concentration.hit (z+x ∈ A) =
      ((neighbors C A x).card:ℝ) := by
    rw [neighbors_eq,card_image_of_injective _ (add_left_injective x)]
    rw [← sum_subset (filter_subset (fun z => z+x ∈ A) C)
      (f := fun z => Concentration.hit (z+x ∈ A)) (by
        intro z hz hn
        exact Concentration.hit_false fun h' => hn (mem_filter.mpr ⟨hz,h'⟩))]
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by
      intro z hz
      exact Concentration.hit_true (mem_filter.mp hz).2)]
    simp
  rw [h]
  simp only [bias,sum_sub_distrib,← mul_sum,hh,sum_const,nsmul_eq_mul]

theorem Regular.variance (hr : Regular d C) (A : Finset F) :
    ∑ x, ((Fintype.card F:ℝ)*(neighbors C A x).card - C.card * (A.card:ℝ))^2
      ≤ (Fintype.card F:ℝ)^3 * A.card := by
  have hc : 0 < C.card := Nat.pos_of_ne_zero fun h => by
    have := hr.large
    rw [h,mul_zero] at this
    have := Fintype.card_pos (α := F)
    omega
  obtain ⟨T,ht,hs⟩ := hr.stable
  have h := moment C A
  rw [Fintype.sum_prod_type, mul_assoc] at h
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast ht.symm ▸ hc
  apply le_of_mul_le_mul_left _ ht'
  conv => rhs; rw [ht]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (f := fun a => ∑ x, (error C A (a,x))^2) (by intros; exact sum_nonneg fun _ _ => sq_nonneg _)).trans h)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha => by simp only [error_eq C A _ (hs a ha).2 (hs a ha).1,le_refl]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
