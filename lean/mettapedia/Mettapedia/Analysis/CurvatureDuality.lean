import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dual estimates for curvature-dependent observables

A kinetic lower bound only on the image of a curvature map suffices for
its dual gradients. No lower bound in the ambient counting norm is used.
The solution vector can be supplied by an inverse on a gauge complement
or by a generalized inverse when its range condition has been proved.
-/

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

namespace Mettapedia.Analysis.CurvatureDuality
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A gap-free curvature-dual estimate. Existence of the indicated solution
is explicit; no inverse or coercivity on the kernel of `M` is assumed. -/
theorem dual_bound (M : E →L[ℝ] F) (H : E →L[ℝ] E) (g : F) (x : E)
    {a q : ℝ} (ha : 0<a) (hq : 0<q)
    (hkin : ∀ v : E,a*q*‖M v‖^2≤⟪H v,v⟫_ℝ)
    (hsolve : H x=M.adjoint g) :
    ⟪M.adjoint g,x⟫_ℝ≤‖g‖^2/(a*q) := by
  have haq : 0<a*q := mul_pos ha hq
  have hk := hkin x
  rw [hsolve,M.adjoint_inner_left] at hk
  rw [M.adjoint_inner_left]
  have hc := real_inner_le_norm g (M x)
  have hs := sq_nonneg (‖g‖-a*q*‖M x‖)
  have hks := mul_le_mul_of_nonneg_left hk (le_of_lt haq)
  have hcs := mul_le_mul_of_nonneg_left hc (by positivity : 0≤2*(a*q))
  apply (le_div_iff₀ haq).2
  nlinarith only [hs,hks,hcs]

/-- In finite dimension, self-adjoint kinetic convexity automatically
puts every curvature-dual gradient in the Hessian range. Gauge null modes
need no artificial mass and no inverse on the full space. -/
theorem exists_dual_solution [FiniteDimensional ℝ E]
    (M : E →L[ℝ] F) (H : E →L[ℝ] E) (g : F) {a q : ℝ}
    (ha : 0<a) (hq : 0<q) (hH : H.adjoint=H)
    (hkin : ∀ v : E,a*q*‖M v‖^2≤⟪H v,v⟫_ℝ) :
    ∃x : E,H x=M.adjoint g := by
  have hr : H.range=H.kerᗮ := by
    rw [←H.range.orthogonal_orthogonal,H.orthogonal_range,hH]
  have hm : M.adjoint g∈H.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv0 : H v=0 := hv
    have hh := hkin v
    rw [hv0,inner_zero_left] at hh
    have hnorm : ‖M v‖=0 := by
      by_contra hn
      have hp : 0<‖M v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have hc := mul_pos (mul_pos ha hq) (sq_pos_of_pos hp)
      linarith only [hh,hc]
    rw [M.adjoint_inner_right,norm_eq_zero.mp hnorm,inner_zero_left]
  rw [←hr] at hm
  exact hm

/-- The projection bound with its finite-dimensional range obligation
already discharged. The upper coefficient contains no ambient gap. -/
theorem exists_bounded_dual_solution [FiniteDimensional ℝ E]
    (M : E →L[ℝ] F) (H : E →L[ℝ] E) (g : F) {a q : ℝ}
    (ha : 0<a) (hq : 0<q) (hH : H.adjoint=H)
    (hkin : ∀ v : E,a*q*‖M v‖^2≤⟪H v,v⟫_ℝ) :
    ∃x : E,H x=M.adjoint g ∧ ⟪M.adjoint g,x⟫_ℝ≤‖g‖^2/(a*q) := by
  obtain ⟨x,hx⟩ := exists_dual_solution M H g ha hq hH hkin
  exact ⟨x,hx,dual_bound M H g x ha hq hkin hx⟩

/-- Separate the curvature-space comparison from kinetic convexity. -/
theorem dual_bound_of_curvature_form (M : E →L[ℝ] F) (H : E →L[ℝ] E)
    (Q : F →L[ℝ] F) (g : F) (x : E) {a q : ℝ} (ha : 0<a) (hq : 0<q)
    (hQ : ∀ w : F,q*‖w‖^2≤⟪Q w,w⟫_ℝ)
    (hkin : ∀ v : E,a*⟪Q (M v),M v⟫_ℝ≤⟪H v,v⟫_ℝ)
    (hsolve : H x=M.adjoint g) :
    ⟪M.adjoint g,x⟫_ℝ≤‖g‖^2/(a*q) := by
  apply dual_bound M H g x ha hq _ hsolve
  intro v
  calc
    a*q*‖M v‖^2=a*(q*‖M v‖^2) := by ring
    _≤a*⟪Q (M v),M v⟫_ℝ := mul_le_mul_of_nonneg_left (hQ _) ha.le
    _≤⟪H v,v⟫_ℝ := hkin v

/-- Exact contact accounting for a positive source tilt. The comparison is
one-sided; negative source curvature is harmless for this inequality. -/
theorem tilted_form_lower {β ε q C τ t energy potential source : ℝ}
    (hβ : 0≤β) (ht : 0≤t) (_hτ : 0≤τ) (hC : 0≤C) (he : 0≤energy)
    (htop : t≤τ*β) (hsmall : 2*τ*C≤(1-ε)*q)
    (hpotential : β*(1-ε)*q*energy≤potential)
    (hsource : source≤C*energy) :
    β*(1-ε)*q/2*energy≤potential-t*source := by
  have hs := mul_le_mul_of_nonneg_left hsource ht
  have htC := mul_le_mul_of_nonneg_right htop hC
  have hsmallβ := mul_le_mul_of_nonneg_left hsmall hβ
  have hrate : 2*(t*C)≤β*(1-ε)*q := by nlinarith only [htC,hsmallβ]
  have hrateE := mul_le_mul_of_nonneg_right hrate he
  nlinarith only [hpotential,hs,hrateE]

/-- Apply the dual estimate to an actual tilted Hessian, retaining the
factor `1 - ε` rather than an unspecified error term. -/
theorem tilted_dual_bound (M : E →L[ℝ] F) (H R : E →L[ℝ] E)
    (g : F) (x : E) {β ε q C τ t : ℝ}
    (hβ : 0<β) (hε : ε<1) (hq : 0<q) (hC : 0≤C)
    (hτ : 0≤τ) (ht : 0≤t) (htop : t≤τ*β)
    (hsmall : 2*τ*C≤(1-ε)*q)
    (hkin : ∀ v : E,β*(1-ε)*q*‖M v‖^2≤⟪H v,v⟫_ℝ)
    (hsource : ∀ v : E,⟪R v,v⟫_ℝ≤C*‖M v‖^2)
    (hsolve : (H-t • R) x=M.adjoint g) :
    ⟪M.adjoint g,x⟫_ℝ≤2*‖g‖^2/(β*(1-ε)*q) := by
  have h := dual_bound M (H-t • R) g x
    (show 0<β*(1-ε)/2 by positivity) hq (fun v=>?_) hsolve
  · convert h using 1 <;> field_simp
  · simp only [sub_apply,smul_apply,
      inner_sub_left,real_inner_smul_left]
    convert tilted_form_lower hβ.le ht hτ hC (sq_nonneg ‖M v‖) htop hsmall
      (hkin v) (hsource v) using 1 <;> ring

end Mettapedia.Analysis.CurvatureDuality
