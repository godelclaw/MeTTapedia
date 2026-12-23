import Mettapedia.Combinatorics.WitnessRigidity.ChordConditional

/-!
# Local tensors of the seven-letter ternary measure
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace


def localForm (a b c d e f : F) (p : Letter) :=
  (a+p.1*b+p.1^2*d) + p.2*(c+p.1*e) + p.2^2*f

theorem sum_y (a b c : F) :
    ∑ y : F, y * (a + y*b + y^2*c) = -b := by revert a b c; decide

theorem sum_y_sq (a b c : F) :
    ∑ y : F, (a + y*b + y^2*c)^2 = -(b^2+2*a*c+c^2) := by revert a b c; decide

theorem sum_t (a b c : F) :
    ∑ t : F, t * (-(a + t*b + t^2*c)) = b := by revert a b c; decide

theorem sum_t_sq (a : F) : ∑ t : F, t^2 * (-a) = a := by revert a; decide

theorem sum_t_zero (a : F) : ∑ t : F, t * (-a) = 0 := by revert a; decide

theorem ignore_y (p : Letter) : mark p * p.2 = p.1^2 * p.2 := by revert p; decide

theorem t_only (a b c d e f : F) :
    ∑ p, mark p * (p.1 * localForm a b c d e f p) = 0 := by
  simp_rw [← mul_assoc,ignore]
  rw [Fintype.sum_prod_type]
  simp only [localForm,← mul_sum,sum_quadratic]
  exact sum_t_zero _

theorem tt (a b c d e f : F) :
    ∑ p, mark p * (p.1 * p.1 * localForm a b c d e f p) = f := by
  simp_rw [← mul_assoc,ignore]
  rw [Fintype.sum_prod_type]
  simp only [localForm,← mul_sum,sum_quadratic,← sq]
  exact sum_t_sq _

theorem ty (a b c d e f : F) :
    ∑ p, mark p * (p.1 * p.2 * localForm a b c d e f p) = e := by
  have t (p : Letter) : mark p * (p.1 * p.2 * localForm a b c d e f p) =
      p.1 * (p.2 * localForm a b c d e f p) := by rw [← mul_assoc,← mul_assoc,ignore,mul_assoc]
  simp_rw [t]
  rw [Fintype.sum_prod_type]
  simp only [localForm,← mul_sum,sum_y]
  exact (by decide : ∀ c e : F, ∑ t : F, t * (-(c+t*e)) = e) c e

theorem y_only (a b c d e f : F) :
    ∑ p, mark p * (p.2 * localForm a b c d e f p) = c := by
  simp_rw [← mul_assoc,ignore_y,mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [localForm,← mul_sum,sum_y]
  exact (by decide : ∀ c e : F, ∑ t : F, t^2 * (-(c+t*e)) = c) c e

theorem t_square (a b c d e f : F) :
    ∑ p, mark p * (p.1 * (localForm a b c d e f p)^2) = 2*(c*e + b*f) := by
  simp_rw [← mul_assoc,ignore]
  rw [Fintype.sum_prod_type]
  simp only [localForm,← mul_sum,sum_y_sq]
  rw [← sum_t (c^2+2*a*f+f^2) (2*(c*e + b*f)) (e^2+2*d*f)]
  exact sum_congr rfl fun t _ => by ring

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
