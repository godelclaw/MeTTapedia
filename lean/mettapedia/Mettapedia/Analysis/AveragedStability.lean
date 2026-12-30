import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability from a local average and a contracting error

The first component follows a weighted mean, up to feedback of
order s² from local oscillation and the second component. The
second component contracts but can be forced by the full local
oscillation. Weighting its square by s leaves a summable loss of
order s³ and a positive fraction of the variance.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Analysis.AveragedStability

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem variance (I : Finset ι) (p : ι → ℝ) (X : ι → E)
    (hp : ∑ i ∈ I, p i = 1) {m : E} (hm : ∑ i ∈ I, p i • X i = m) :
    ‖m‖^2 + ∑ i ∈ I, p i * ‖X i - m‖^2 = ∑ i ∈ I, p i * ‖X i‖^2 := by
  have he : ∑ i ∈ I, p i * ⟪X i, m⟫ = ‖m‖^2 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, hm, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, mul_left_comm (p _) 2, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [hp,he]
  ring

variable {K s t h v w u z x y : ℝ}

private theorem first (hs : 0 ≤ s) (hl : s ≤ 1) (hk : K^2*s ≤ 1/64)
    (hx : 0 ≤ x) (hx' : x ≤ h + K*s^2*(v+w) + u) :
    x^2 ≤ h^2 + s/4*(v^2+w^2) + 16*K^2*s^3*h^2 + 2*h*u + 2*u^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hk (sq_nonneg s)
  have h₂ : K^2 * s^3 ≤ 1/64 := by
    nlinarith only [h₁, pow_le_one₀ hs hl (n := 2)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hs (sq_nonneg (v+w)))
  apply (pow_le_pow_left₀ hx hx' 2).trans
  linarith only [mul_nonneg hs (sq_nonneg (4*K*s*h-(v+w)/4)),
    sq_nonneg (K*s^2*(v+w)-u), h₃,
    mul_nonneg hs (sq_nonneg (v-w)),mul_nonneg hs (sq_nonneg (v+w))]

private theorem second (hs : 0 ≤ s) (hk : K^2*s ≤ 1/64)
    (ht : t ≤ 2*s) (hy : 0 ≤ y) (hy' : y ≤ w/4 + K*v + z) :
    t*y^2 ≤ 3/8*s*w^2 + 3/32*v^2 + 6*s*z^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hk (sq_nonneg v)
  have h₂ : (w/4+K*v+z)^2 ≤ 3*((w/4)^2+(K*v)^2+z^2) := by
    linarith only [sq_nonneg (w/4-K*v),sq_nonneg (w/4-z),sq_nonneg (K*v-z)]
  apply (mul_le_mul_of_nonneg_right ht (sq_nonneg y)).trans
  linarith only [h₁,mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hy hy' 2).trans h₂) hs]

/-- The neutral component x may be the norm of the transformed
average. The error y need only contract with respect to the incoming
root mean square w. The factor t on the new error may increase. -/
theorem step (I : Finset ι) (p : ι → ℝ) (X : ι → E) (Y : ι → ℝ)
    (hp : ∑ i ∈ I, p i = 1) {m : E} (hm : ∑ i ∈ I, p i • X i = m)
    (hv : v^2 = ∑ i ∈ I, p i * ‖X i - m‖^2)
    (hw : w^2 = ∑ i ∈ I, p i * Y i^2)
    (hs : 0 ≤ s) (hl : s ≤ 1) (hk : K^2*s ≤ 1/64) (ht : t ≤ 2*s)
    (hx : 0 ≤ x) (hx' : x ≤ ‖m‖ + K*s^2*(v+w) + u)
    (hy : 0 ≤ y) (hy' : y ≤ w/4 + K*v + z) :
    x^2 + t*y^2 + v^2/2 + s*w^2/4 ≤
      (∑ i ∈ I, p i * (‖X i‖^2 + s*Y i^2)) +
        16*K^2*s^3*‖m‖^2 + 2*‖m‖*u + 2*u^2 + 6*s*z^2 := by
  have he := variance I p X hp hm
  rw [← hv] at he
  simp_rw [mul_add (p _) _ (s*_ ^ 2), mul_left_comm (p _) s, sum_add_distrib, ← mul_sum,
    ← hw, ← he]
  linarith only [first hs hl hk hx hx',second hs hk ht hy hy',
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg v), sq_nonneg v, mul_nonneg hs (sq_nonneg w)]

/-- Propagate sitewise bounds with a common loss independent of the
sizes of the averaging sets. -/
theorem bound (I : Finset ι) (p : ι → ℝ) (X : ι → E) (Y : ι → ℝ)
    (hp : ∑ i ∈ I, p i = 1) (hn : ∀ i ∈ I, 0 ≤ p i)
    {m : E} (hm : ∑ i ∈ I, p i • X i = m)
    (hv : v^2 = ∑ i ∈ I, p i * ‖X i - m‖^2)
    (hw : w^2 = ∑ i ∈ I, p i * Y i^2)
    (hs : 0 ≤ s) (hl : s ≤ 1) (hk : K^2*s ≤ 1/64) (ht : t ≤ 2*s)
    (hx : 0 ≤ x) (hx' : x ≤ ‖m‖ + K*s^2*(v+w) + u)
    (hy : 0 ≤ y) (hy' : y ≤ w/4 + K*v + z)
    {A M : ℝ} (ha : ∀ i ∈ I, ‖X i‖^2 + s*Y i^2 ≤ A)
    (hb : A ≤ M^2) (hm' : 0 ≤ M) (hu : 0 ≤ u) :
    x^2 + t*y^2 + v^2/2 + s*w^2/4 ≤
      A + 16*K^2*s^3*M^2 + 2*M*u + 2*u^2 + 6*s*z^2 := by
  have hav : ∑ i ∈ I, p i * (‖X i‖^2 + s*Y i^2) ≤ A := by
    refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hn i hi)) ?_
    rw [← sum_mul,hp,one_mul]
  have h₁ : ∑ i ∈ I, p i * ‖X i‖^2 ≤ A :=
    le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hs (sq_nonneg _))) (hn i hi)) hav
  have he := variance I p X hp hm
  rw [← hv] at he
  have h₂ : ‖m‖^2 ≤ M^2 := by linarith only [h₁,he,hb,sq_nonneg v]
  have h₃ := (sq_le_sq₀ (norm_nonneg m) hm').mp h₂
  apply (step I p X Y hp hm hv hw hs hl hk ht hx hx' hy hy').trans
  linarith only [hav, mul_le_mul_of_nonneg_right h₃ hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 16*K^2*s^3 by positivity)]

section History

variable {V : ℕ → Type*} [∀ i, Fintype (V i)]

/-- Variances and errors already incurred, averaged along the transitions
from a given output back to the initial sites. -/
def spent (p : ∀ i, V (i+1) → V i → ℝ) (s : ℕ → ℝ)
    (v w : ∀ i, V (i+1) → ℝ) : ∀ i, V i → ℝ
  | 0, _ => 0
  | i+1, j => (∑ l, p i j l * spent p s v w i l) + v i j ^ 2 / 2 + s i * w i j ^ 2 / 4

/-- Finite histories may have different site spaces at successive steps.
The estimates need hold only up to the two stated radii. The oscillation
coefficient J of the second component can be fixed before the larger
feedback constant K of the first component. -/
theorem history (p : ∀ i, V (i+1) → V i → ℝ)
    (X : ∀ i, V i → E) (Y : ∀ i, V i → ℝ)
    (m : ∀ i, V (i+1) → E) (v w : ∀ i, V (i+1) → ℝ)
    (s u z : ℕ → ℝ) {J M R A : ℝ} {N : ℕ}
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hj : 0 ≤ J) (hjk : J ≤ K)
    (hs : ∀ i ≤ N, 0 ≤ s i)
    (hsmall : ∀ i < N, s i ≤ 1 ∧ K^2*s i ≤ 1/64 ∧ s (i+1) ≤ 2*s i)
    (hu : ∀ i < N, 0 ≤ u i ∧ R/4 + J*M + z i ≤ R)
    (hn : ∀ i < N, ∀ j, (∑ l, p i j l) = 1 ∧ ∀ l, 0 ≤ p i j l)
    (hy : ∀ i ≤ N, ∀ j, 0 ≤ Y i j)
    (h0 : ∀ j, ‖X 0 j‖^2 + s 0 * Y 0 j^2 ≤ A ∧ Y 0 j ≤ R)
    (hb : ∀ n ≤ N, A + ∑ i ∈ range n, (16*K^2*s i^3*M^2 + 2*M*u i +
      2*u i^2 + 6*s i*z i^2) ≤ M^2)
    (advance : ∀ i < N, (∀ l, ‖X i l‖^2 + s i * Y i l^2 ≤ M^2 ∧ Y i l ≤ R) → ∀ j,
      (∑ l, p i j l • X i l) = m i j ∧
      (v i j)^2 = (∑ l, p i j l * ‖X i l - m i j‖^2) ∧
      (w i j)^2 = (∑ l, p i j l * Y i l^2) ∧
      0 ≤ v i j ∧
      ‖X (i+1) j‖ ≤ ‖m i j‖ + K*s i^2*(v i j+w i j) + u i ∧
      Y (i+1) j ≤ w i j/4 + J*v i j + z i) :
    ∀ n ≤ N, ∀ j, 0 ≤ spent p s v w n j ∧ Y n j ≤ R ∧
      ‖X n j‖^2 + s n * Y n j^2 + spent p s v w n j ≤
        A + ∑ i ∈ range n, (16*K^2*s i^3*M^2 + 2*M*u i + 2*u i^2 + 6*s i*z i^2) := by
  intro n
  induction n with
  | zero =>
    intro _ j
    simpa [spent] using And.intro (h0 j).2 (h0 j).1
  | succ i ih =>
    intro hi j
    have hi' : i < N := hi
    have hi₀ := hs i hi'.le
    specialize ih hi'.le
    have hbound (l : V i) : ‖X i l‖^2 + s i * Y i l^2 ≤ M^2 ∧ Y i l ≤ R := by
      exact ⟨(le_add_of_nonneg_right (ih l).1).trans ((ih l).2.2.trans (hb i hi'.le)),
        (ih l).2.1⟩
    obtain ⟨hp,hp'⟩ := hn i hi' j
    obtain ⟨he,hv,hw,hv',hx,hy'⟩ := advance i hi' hbound j
    obtain ⟨hl,hk,ht⟩ := hsmall i hi'
    have hmw : w i j ≤ R := by
      have hh : w i j ^ 2 ≤ R^2 := by
        rw [hw]
        refine le_trans (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hy i hi'.le l) (hbound l).2 2) (hp' l)) ?_
        rw [← sum_mul,hp,one_mul]
      nlinarith only [hh,hr]
    have hmav : ‖m i j‖^2 + v i j^2 ≤ M^2 := by
      rw [hv,variance univ _ _ hp he]
      refine le_trans (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right (mul_nonneg hi₀ (sq_nonneg _))) (hbound l).1)
        (hp' l)) ?_
      rw [← sum_mul,hp,one_mul]
    have hnon : 0 ≤ ∑ l, p i j l * spent p s v w i l :=
      sum_nonneg fun l _ => mul_nonneg (hp' l) (ih l).1
    rw [spent,sum_range_succ]
    refine ⟨by positivity,?_,?_⟩
    · have hvm : v i j ≤ M := by nlinarith only [hmav,hm,sq_nonneg ‖m i j‖]
      linarith only [hmw,hy',mul_le_mul_of_nonneg_left hvm hj,(hu i hi').2]
    have he' := step (z := z i) univ _ _ _ hp he hv hw hi₀ hl hk ht (norm_nonneg _) hx
      (hy (i+1) hi j) (hy'.trans (by linarith only [mul_le_mul_of_nonneg_right hjk hv']))
    have hav := sum_le_sum (s := univ) fun l _ =>
      mul_le_mul_of_nonneg_left (ih l).2.2 (hp' l)
    rw [← sum_mul,hp,one_mul] at hav
    simp_rw [mul_add (p i j _) (_ + _) (spent _ _ _ _ _ _)] at hav
    rw [sum_add_distrib] at hav
    have h₁ : ‖m i j‖^2 ≤ M^2 := (le_add_of_nonneg_right (sq_nonneg _)).trans hmav
    have h₂ := (sq_le_sq₀ (norm_nonneg _) hm).mp h₁
    linarith only [he',hav,mul_le_mul_of_nonneg_right h₂ (hu i hi').1,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 16*K^2*s i^3 by positivity)]

end History

end Mettapedia.Analysis.AveragedStability
