import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignRotation

/-!
# Each nonzero difference runs through its entire coset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {g w z : F}


theorem Wheel.avoid (h : Wheel e l g) (hw : w ≠ 0) : 0 ∉ orbit l (g^e) w := by
  intro hz
  obtain ⟨i,_,he⟩ := mem_image.mp hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h.ne)) hw he

theorem Wheel.invariant (h : Wheel e l g) (w : F) (i : ℕ) :
    (orbit l (g^e) w).image ((g^e)^i * ·) = orbit l (g^e) w := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hz => h.orbit_closed i hz) ?_
  rw [card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero i (pow_ne_zero e h.ne)))]

theorem Wheel.regular (h : Wheel e l g) (hw : w ≠ 0) :
    Regular (4*e) (orbit l (g^e) w) := by
  refine ⟨?_,h.avoid hw,orbit l (g^e) 1,?_,?_⟩
  · rw [h.orbit_card hw,h.size]
    have := Nat.mul_pos h.index h.half
    nlinarith
  · rw [h.orbit_card hw,h.orbit_card one_ne_zero]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [mul_one]
    exact ⟨h.invariant w i,pow_ne_zero _ (pow_ne_zero _ h.ne)⟩

theorem Wheel.neg (h : Wheel e l g) (hz : z ∈ orbit l (g^e) w) :
    -z ∈ orbit l (g^e) w := by
  simpa only [h.opposite,neg_one_mul] using h.orbit_closed l hz

theorem Wheel.sweep (h : Wheel e l g) (hw : w ≠ 0) (hz : z ∈ orbit l (g^e) w) :
    orbit l (g^e) z = orbit l (g^e) w := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => h.orbit_closed i hz) ?_
  have hn : z ≠ 0 := by rintro rfl; exact h.avoid hw hz
  rw [h.orbit_card hw,h.orbit_card hn]

theorem Wheel.signed (h : Wheel e l g) (hw : w ≠ 0)
    (hx : x ∈ orbit l (g^e) w) (hy : y ∈ orbit l (g^e) w) :
    ∃ j : Fin l, x = (g^e)^j.val*y ∨ -x = (g^e)^j.val*y := by
  rw [← h.sweep hw hy] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_range] at hi
  by_cases hh : i < l
  · exact ⟨⟨i,hh⟩,Or.inl rfl⟩
  refine ⟨⟨i-l,by omega⟩,Or.inr ?_⟩
  change -((g^e)^i*y) = (g^e)^(i-l)*y
  have he : (g^e)^i = -(g^e)^(i-l) := by
    conv => lhs; rw [show i = l+(i-l) by omega,pow_add,h.opposite,neg_one_mul]
  rw [he,neg_mul,neg_neg]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
