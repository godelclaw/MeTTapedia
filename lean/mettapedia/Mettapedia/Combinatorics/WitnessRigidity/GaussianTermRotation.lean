import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermShape

/-!
# Multiplication by nonzero scalars and rotation of an initial ray
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

variable {p q : P} {d e : ℤ} {s t : Term}

noncomputable def scale (z : ℂ) : P := single 0 z

theorem scale_ne {z : ℂ} (h : z ≠ 0) : scale z ≠ 0 := single_ne_zero.mpr h

theorem scale_coeff (p : P) (z : ℂ) (i : ℤ) :
    (p*scale z).coeff i = p.coeff i * z := by
  simp [scale,coeff_mul_single_apply]

theorem Shape.rotate (a : Shape p d) {z : ℂ} (n : z ≠ 0)
    (e : s.deg = 0) (r : First (p.coeff 0 * s.phase * z)) :
    Shape (p*s.pol*scale z) d := by
  constructor
  · simpa only [scale_coeff,Term.translate,e,sub_zero] using r
  · intro i l
    rw [scale_coeff,a.below (by omega : i < s.deg),zero_mul]
  · rw [scale_coeff,Term.translate,e,sub_zero]
    exact mul_ne_zero (mul_ne_zero a.top s.nz) n
  intro i l
  rw [scale_coeff,a.above (by omega : d+s.deg < i),zero_mul]

theorem orient_after {z w : ℂ} (a : First z) (n : w ≠ 0) :
    ∃ b : Term, b.deg = 0 ∧ First (z*b.phase*w) := by
  obtain ⟨b,h,e⟩ := orient (mul_ne_zero (First.ne a) n)
  exact ⟨⟨0,b,h⟩,rfl,by rw [mul_right_comm]; exact e⟩

theorem turn {x y : ℂ} (a : First x) (b : First y)
    (n : (y/x).im ≠ 0) : ∃ w : ℂ, w ≠ 0 ∧ First (x*w) ∧ ¬ First (y*w) := by
  rcases n.lt_or_gt with l | l
  · refine ⟨x⁻¹,inv_ne_zero (First.ne a),by simp [mul_inv_cancel₀ (First.ne a),First],?_⟩
    exact fun h => l.not_ge (by simpa [div_eq_mul_inv] using h.2)
  have f : (x/y).im < 0 := by
    rw [← inv_div,inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr l)
      (Complex.normSq_pos.mpr (div_ne_zero (First.ne b) (First.ne a)))
  refine ⟨y⁻¹*I,mul_ne_zero (inv_ne_zero (First.ne b)) I_ne_zero,?_,?_⟩
  · rw [← mul_assoc,← div_eq_mul_inv]
    exact ⟨by simpa using f,by simpa using (First.div_pos a b).le⟩
  rw [← mul_assoc,mul_inv_cancel₀ (First.ne b),one_mul]
  simp [First]

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
