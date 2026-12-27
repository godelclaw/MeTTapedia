import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayShift

/-!
# Three acute rays cannot realize all three increasing steps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

def Step (c x y z : ℂ) := y - x = c*I ∨ y - x = (c+z)*I

variable {c x y z : ℂ}

theorem Step.increasing (h : Step c x y z) (hc : First c) (hz : First z) :
    x.im < y.im := by
  rcases h with t | t
  · have u := congrArg Complex.im t
    simp only [sub_im,mul_I_im] at u
    linarith [hc.1]
  have u := congrArg Complex.im t
  simp only [sub_im,mul_I_im,add_re] at u
  linarith [hc.1,hz.1]

theorem Step.long (a : Step c x y z) (b : Step c y z x) (t : Step c x z y)
    (hc : First c) (hx : First x) (hz : First z) : z-x = (c+y)*I := by
  apply t.resolve_left
  intro small
  have v := congrArg Complex.im small
  simp only [sub_im,mul_I_im] at v
  rcases a with a | a <;> rcases b with b | b <;>
    have s := congrArg Complex.im a <;> have r := congrArg Complex.im b <;>
    simp only [sub_im,mul_I_im,add_re] at s r <;> linarith [hc.1,hx.1,hz.1]

theorem Step.impossible (a : Step c x y z) (b : Step c y z x) (t : Step c x z y)
    (hc : First c) (hx : First x) (hy : First y) (hz : First z) : False := by
  have l := a.long b t hc hx hz
  have uniq {u : ℂ} (e : y*I = u*I) : y = u := mul_right_cancel₀ I_ne_zero e
  rcases a with a | a <;> rcases b with b | b
  · have p : y = c := uniq (by linear_combination a + b - l)
    have r : z = x*I := by
      linear_combination I*a + b + (1-I)*p + c*I_sq
    have d := hx.2
    rw [r] at hz
    have j := hz.1
    rw [mul_I_re] at j
    linarith
  · have p : y = c+x := uniq (by linear_combination a + b - l)
    have e : c = c*I := by linear_combination a - p
    have r := congrArg Complex.re e
    rw [mul_I_re] at r
    linarith [hc.1,hc.2]
  · have p : y = c+z := uniq (by linear_combination a + b - l)
    have e : -c = c*I := by linear_combination b + p
    have r := congrArg Complex.im e
    rw [neg_im,mul_I_im] at r
    linarith [hc.1,hc.2]
  have p : y = c+x+z := uniq (by linear_combination a + b - l)
  have e : c+y = 0 := by
    linear_combination (a - b + I*l - p + (c+y)*I_sq) / 2
  have r := congrArg Complex.re e
  rw [add_re,zero_re] at r
  linarith [hc.1,hy.1]

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
