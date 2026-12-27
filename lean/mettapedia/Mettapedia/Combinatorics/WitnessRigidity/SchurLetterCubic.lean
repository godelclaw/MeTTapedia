import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterLines
import Mettapedia.Combinatorics.WitnessRigidity.CubicConeCubic

/-!
# Cubic detection bounds the number of directions on a target line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
/-- The leading coefficient of the numerator is evaluation at the target. -/
theorem quadratic (o : I) (v : I → ℚ) (hz : z ∈ A*A) (i : I) :
    ∃ b c : ℚ, ∀ j, j ≠ o → tag A o v i = tag A o v j →
      z j / v j ^ 2 = b + (v j)⁻¹ * (c + (v j)⁻¹ * z o) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    let l := tag A o v i ⟨x,hx⟩
    let r := tag A o v i ⟨y,hy⟩
    refine ⟨l*r,l*y o + x o*r,?_⟩
    intro j _ eq
    rw [Pi.mul_apply,Pi.mul_apply,sq,← div_mul_div_comm,tag_value v o j hx,tag_value v o j hy,
      ← eq]
    unfold l r
    ring
  rintro x y ⟨b,c,h⟩ ⟨d,e,k⟩
  refine ⟨b+d,c+e,?_⟩
  intro j hj eq
  rw [Pi.add_apply,Pi.add_apply,add_div,h j hj eq,k j hj eq]
  ring

omit [Fintype I] in
theorem cubic (o : I) (v : I → ℚ) (hz : z ∈ A*A*A) (i : I) :
    ∃ b c d : ℚ, ∀ j, j ≠ o → tag A o v i = tag A o v j →
      z j / v j ^ 3 = b + (v j)⁻¹ * (c + (v j)⁻¹ * (d + (v j)⁻¹ * z o)) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    obtain ⟨b,c,h⟩ := quadratic o v hx i
    let r := tag A o v i ⟨y,hy⟩
    refine ⟨b*r,b*y o + c*r,c*y o + x o*r,?_⟩
    intro j hj eq
    rw [Pi.mul_apply,Pi.mul_apply,pow_succ,← div_mul_div_comm,h j hj eq,tag_value v o j hy,← eq]
    unfold r
    ring
  rintro x y ⟨b,c,d,h⟩ ⟨e,g,k,l⟩
  refine ⟨b+e,c+g,d+k,?_⟩
  intro j hj eq
  rw [Pi.add_apply,Pi.add_apply,add_div,h j hj eq,l j hj eq]
  ring

theorem Chart.cap (a : Chart A o v) (st : s ⊆ Ordinary o)
    (flat : ∀ i ∈ s, ∀ j ∈ s, tag A o v i = tag A o v j) :
    (s.image fun i => (v i)⁻¹).card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  obtain ⟨z,hz,nz⟩ := a.spike
  obtain ⟨m,r⟩ := mem_cut.mp hz
  obtain ⟨b,c,d,h⟩ := cubic o v m i
  apply CubicCone.cubic_roots b c d _ nz
  intro e he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  rw [← h j (ordinary_iff.mp (st hj)) (flat i hi j hj),r _ (st hj),zero_div]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
