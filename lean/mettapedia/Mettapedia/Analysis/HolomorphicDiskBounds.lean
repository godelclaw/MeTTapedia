import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds on a holomorphic disc

A complex-valued function holomorphic on the disc of radius `R>0` and
bounded by `M` on its closed disc has derivative at most `4*M/R` on the
half-radius disc. Its variation from the center has the same Lipschitz
constant, and its order-k derivative at the center is at most
`k!*M/(R/2)^k`.

If its value at the center has norm at least `a>0`, the explicit radius
`min(R/2,a*R/(8*M))` preserves the lower bound `a/2`. The radius is chosen
before the function, so one bound applies to an entire family of functions.
-/

set_option autoImplicit false
noncomputable section
open Filter Metric
open scoped Topology ContDiff
namespace Mettapedia.Analysis.HolomorphicDiskBounds

private lemma near_half_ball {R : ℝ} (hR : 0<R) {x y : ℂ}
    (hx : ‖x‖≤R/2) (hy : ‖y-x‖≤R/4) : ‖y‖<R := by
  have h : ‖y‖≤‖y-x‖+‖x‖:=by simpa only [sub_add_cancel] using norm_add_le (y-x) x
  linarith

lemma deriv_bound (f : ℂ → ℂ) {R M : ℝ} (hR : 0<R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀z,‖z‖≤R → ‖f z‖≤M)
    {z : ℂ} (hz : ‖z‖≤R/2) : ‖deriv f z‖≤4*M/R := by
  have hs : closedBall z (R/4)⊆ball (0:ℂ) R := by
    intro w hw
    simp only [mem_ball,dist_zero_right]
    exact near_half_ball hR hz (by simpa only [mem_closedBall,dist_eq_norm] using hw)
  have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0<R/4)
    (hd.diffContOnCl_ball hs) (fun w hw=>hb w (le_of_lt (near_half_ball hR hz (by
      have h : ‖w-z‖=R/4:=by simpa only [mem_sphere,dist_eq_norm] using hw
      exact h.le))))
  convert hc using 1
  field_simp

lemma variation_bound (f : ℂ → ℂ) {R M : ℝ} (hR : 0<R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀z,‖z‖≤R → ‖f z‖≤M)
    {z : ℂ} (hz : ‖z‖≤R/2) : ‖f z-f 0‖≤(4*M/R)*‖z‖ := by
  have hs : closedBall (0:ℂ) (R/2)⊆ball 0 R := by
    intro w hw
    have hw' : ‖w‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using hw
    simp only [mem_ball,dist_zero_right]
    linarith
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>hd.differentiableAt (isOpen_ball.mem_nhds (hs hw)))
    (fun w hw=>deriv_bound f hR hd hb (by simpa only [mem_closedBall,dist_zero_right] using hw))
    (convex_closedBall (0:ℂ) (R/2))
    (show (0:ℂ)∈closedBall 0 (R/2) by simp;positivity)
    (show z∈closedBall 0 (R/2) by simpa only [mem_closedBall,dist_zero_right] using hz)
  simpa only [sub_zero] using h

lemma iteratedDeriv_bound (f : ℂ → ℂ) {R M : ℝ} (hR : 0<R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀z,‖z‖≤R → ‖f z‖≤M) (k : ℕ) :
    ‖iteratedDeriv k f 0‖≤(k.factorial:ℝ)*M/(R/2)^k := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity)
  · apply hd.diffContOnCl_ball
    intro z hz
    have hz' : ‖z‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using hz
    simp only [mem_ball,dist_zero_right]
    linarith
  · intro z hz
    apply hb
    have hz' : ‖z‖=R/2:=by simpa only [mem_sphere,dist_zero_right] using hz
    linarith

def nonzeroRadius (R M a : ℝ) : ℝ:=min (R/2) (a*R/(8*M))

lemma nonzeroRadius_pos {R M a : ℝ} (hR : 0<R) (hM : 0<M) (ha : 0<a) :
    0<nonzeroRadius R M a := by unfold nonzeroRadius;positivity

lemma nonzeroRadius_le_half (R M a : ℝ) : nonzeroRadius R M a≤R/2:=min_le_left _ _

lemma norm_ge_half (f : ℂ → ℂ) {R M a : ℝ} (hR : 0<R) (hM : 0<M) (ha : 0<a)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀z,‖z‖≤R → ‖f z‖≤M)
    (hzero : a≤‖f 0‖) {z : ℂ} (hz : ‖z‖≤nonzeroRadius R M a) : a/2≤‖f z‖ := by
  have hv:=variation_bound f hR hd hb (hz.trans (nonzeroRadius_le_half R M a))
  have hbound : ‖z‖≤a*R/(8*M):=hz.trans (min_le_right _ _)
  have he : (4*M/R)*(a*R/(8*M))=a/2 := by field_simp;ring
  have hc : 0≤4*M/R:=by positivity
  have hv' : ‖f z-f 0‖≤a/2 := hv.trans ((mul_le_mul_of_nonneg_left hbound hc).trans_eq he)
  have hn:=norm_sub_norm_le (f 0) (f z)
  rw [norm_sub_rev] at hn
  linarith

/-! ## Real derivative bounds from uniformly bounded local holomorphic germs -/

lemma differentiableOn_iteratedDeriv (F : ℂ → ℂ) {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k F) (ball 0 R) := by
  induction k with
  | zero=>simpa only [iteratedDeriv_zero] using hF
  | succ k ih=>rw [iteratedDeriv_succ];exact ih.deriv isOpen_ball

lemma iteratedDeriv_restrict (F : ℂ → ℂ) {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) (k : ℕ) {x : ℝ}
    (hx : (x:ℂ)∈ball 0 R) :
    iteratedDeriv k (fun y : ℝ=>F (y:ℂ)) x=iteratedDeriv k F (x:ℂ) := by
  induction k generalizing x with
  | zero=>rfl
  | succ k ih=>
    have heq : iteratedDeriv k (fun y : ℝ=>F (y:ℂ))=ᶠ[𝓝 x] (fun y : ℝ=>iteratedDeriv k F (y:ℂ)) := by
      have hs : {y : ℝ | (y:ℂ)∈ball 0 R}∈𝓝 x:=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)
      filter_upwards [hs] with y hy
      exact ih hy
    rw [iteratedDeriv_succ,heq.deriv_eq,iteratedDeriv_succ]
    exact (((differentiableOn_iteratedDeriv F hF k).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.comp_ofReal).deriv

lemma germ_eventuallyEq (f : ℝ → ℂ) (x : ℝ) (F : ℂ → ℂ) {R : ℝ} (hR : 0<R)
    (hmatch : ∀t : ℝ,|t|≤R → f (x+t)=F (t:ℂ)) :
    f=ᶠ[𝓝 x] (fun y : ℝ=>F ((y-x:ℝ):ℂ)) := by
  filter_upwards [Metric.ball_mem_nhds x hR] with y hy
  have hy' : |y-x|≤R:=le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm,Real.norm_eq_abs] using hy)
  have h:=hmatch (y-x) hy'
  rwa [show x+(y-x)=y by ring] at h

theorem contDiff_of_germs (f : ℝ → ℂ) {R : ℝ} (hR : 0<R)
    (hgerm : ∀x : ℝ,∃F : ℂ → ℂ,DifferentiableOn ℂ F (ball 0 R) ∧
      ∀t : ℝ,|t|≤R → f (x+t)=F (t:ℂ)) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨F,hF,hmatch⟩:=hgerm x
  have hx : (0:ℂ)∈ball 0 R:=by simpa using hR
  have hFC : ContDiffAt ℂ ∞ F 0:=(hF.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hx)
  have hFR : ContDiffAt ℝ ∞ F (((x-x:ℝ):ℂ)):=by simpa only [sub_self,Complex.ofReal_zero] using hFC.restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun y : ℝ=>((y-x:ℝ):ℂ)) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have heq:=germ_eventuallyEq f x F hR hmatch
  exact (hFR.comp x hi).congr_of_eventuallyEq heq

theorem real_iteratedDeriv_bound (f : ℝ → ℂ) {R M : ℝ} (hR : 0<R)
    (hgerm : ∀x : ℝ,∃F : ℂ → ℂ,DifferentiableOn ℂ F (ball 0 R) ∧
      (∀z : ℂ,‖z‖≤R → ‖F z‖≤M) ∧ (∀t : ℝ,|t|≤R → f (x+t)=F (t:ℂ)))
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k f x‖≤(k.factorial:ℝ)*M/(R/2)^k := by
  obtain ⟨F,hF,hB,hmatch⟩:=hgerm x
  have heq:=germ_eventuallyEq f x F hR hmatch
  have hshift : iteratedDeriv k (fun y : ℝ=>F ((y-x:ℝ):ℂ)) x=
      iteratedDeriv k (fun y : ℝ=>F (y:ℂ)) 0 := by
    have h:=congrFun (iteratedDeriv_comp_sub_const k (fun y : ℝ=>F (y:ℂ)) x) x
    simpa only [sub_self] using h
  rw [heq.iteratedDeriv_eq k,hshift]
  rw [iteratedDeriv_restrict F hF k (show (0:ℂ)∈ball 0 R by simpa using hR)]
  exact Mettapedia.Analysis.HolomorphicDiskBounds.iteratedDeriv_bound F hR hF hB k

#print axioms norm_ge_half
#print axioms contDiff_of_germs
#print axioms real_iteratedDeriv_bound

end Mettapedia.Analysis.HolomorphicDiskBounds
