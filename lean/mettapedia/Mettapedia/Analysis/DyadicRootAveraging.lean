import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform averages along principal dyadic roots

A compatible sequence of unit complex numbers, with nonnegative real part
at every selected square root, has a normalized averaging product whose
squared magnitude stays between one quarter and one at every finite depth.
The lower bound uses the relation between successive roots, rather than
multiplying independent lower bounds at each level.

The same product transports the fine gradient exactly to the coarse one,
including the factor `2^J`. These are finite algebraic and norm identities;
no branch continuity or complex analyticity is assumed or asserted.

For nonzero complex phases, pairing a filter with the reciprocal phase
gives exact binary norm identities. Compatible radial bounds telescope
through depth, rather than accumulating an independent loss at each step.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.Analysis.DyadicRootAveraging

/-- Product of the normalized two-point averages along a root chain. -/
def filter (z : ℕ → ℂ) (J : ℕ) : ℂ:=
  ∏k∈range J,(1+z (k+1))/2

lemma filter_zero (z : ℕ → ℂ) : filter z 0=1:=by simp [filter]

lemma filter_succ (z : ℕ → ℂ) (J : ℕ) :
    filter z (J+1)=filter z J*((1+z (J+1))/2) := by
  exact prod_range_succ _ _

lemma filter_succ_shift (z : ℕ → ℂ) (J : ℕ) :
    filter z (J+1)=((1+z 1)/2)*filter (fun k=>z (k+1)) J := by
  rw [filter,prod_range_succ']
  simp only [filter,Nat.zero_add,Nat.add_assoc]
  ring

def meanSquare (z : ℂ) : ℝ:=(1+z.re)/2

lemma norm_mean_sq {z : ℂ} (hz : ‖z‖=1) : ‖(1+z)/2‖^2=meanSquare z := by
  have h:=Complex.norm_sub_one_sq_eq_of_norm_eq_one (show ‖-z‖=1 by simpa using hz)
  have he : -z-1=-(1+z):=by ring
  rw [he,norm_neg,Complex.neg_re] at h
  rw [norm_div,div_pow]
  norm_num
  dsimp only [meanSquare]
  linarith

lemma meanSquare_bounds {z : ℂ} (hz : ‖z‖=1) : 0≤meanSquare z ∧ meanSquare z≤1 := by
  rw [←norm_mean_sq hz]
  refine ⟨sq_nonneg _,?_⟩
  have h: z.re≤1:=(Complex.re_le_norm z).trans_eq hz
  rw [norm_mean_sq hz]
  dsimp only [meanSquare]
  linarith

lemma meanSquare_ge_half {z : ℂ} (hz : 0≤z.re) : 1/2≤meanSquare z := by
  dsimp only [meanSquare]
  linarith

lemma meanSquare_square {z : ℂ} (hz : ‖z‖=1) : meanSquare (z^2)=z.re^2 := by
  have h : z.re^2+z.im^2=1 := by
    have hn : ‖z‖^2=1:=by rw [hz];norm_num
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    nlinarith
  dsimp only [meanSquare]
  simp only [pow_two,Complex.mul_re]
  nlinarith

theorem filter_sq_lower (J : ℕ) (z : ℕ → ℂ)
    (hunit : ∀k,‖z k‖=1) (hsquare : ∀k,z (k+1)^2=z k)
    (hprincipal : ∀k,0≤(z (k+1)).re) : meanSquare (z 0)≤‖filter z J‖^2 := by
  induction J generalizing z with
  | zero=>simpa only [filter_zero,norm_one,one_pow] using (meanSquare_bounds (hunit 0)).2
  | succ J ih=>
    have ht:=ih (fun k=>z (k+1)) (fun k=>hunit (k+1)) (fun k=>hsquare (k+1)) (fun k=>hprincipal (k+1))
    have hm:=meanSquare_bounds (hunit 1)
    have ha : (z 1).re≤meanSquare (z 1) := by
      have h: (z 1).re≤1:=(Complex.re_le_norm _).trans_eq (hunit 1)
      dsimp only [meanSquare]
      linarith
    have hx:=hprincipal 0
    have hs : meanSquare (z 0)=(z 1).re^2 := by rw [←hsquare 0,meanSquare_square (hunit 1)]
    rw [filter_succ_shift,norm_mul,mul_pow,norm_mean_sq (hunit 1)]
    rw [hs]
    have hp:=mul_le_mul_of_nonneg_left ht hm.1
    have hsq : (z 1).re^2≤(meanSquare (z 1))^2:=(sq_le_sq₀ hx hm.1).mpr ha
    nlinarith

/-- The constants precede the entire unit principal-root sequence and its depth. -/
theorem filter_sq_bounds (J : ℕ) (z : ℕ → ℂ)
    (hunit : ∀k,‖z k‖=1) (hsquare : ∀k,z (k+1)^2=z k)
    (hprincipal : ∀k,0≤(z (k+1)).re) : 1/4≤‖filter z J‖^2 ∧ ‖filter z J‖^2≤1 := by
  have hu : ‖filter z J‖^2≤1 := by
    rw [filter,norm_prod,←prod_pow]
    exact prod_le_one (fun k _=>sq_nonneg _) (fun k _=>by rw [norm_mean_sq (hunit (k+1))];exact (meanSquare_bounds (hunit (k+1))).2)
  refine ⟨?_,hu⟩
  cases J with
  | zero=>norm_num [filter_zero]
  | succ J=>
    have ht:=filter_sq_lower J (fun k=>z (k+1)) (fun k=>hunit (k+1)) (fun k=>hsquare (k+1)) (fun k=>hprincipal (k+1))
    have hm:=meanSquare_ge_half (hprincipal 0)
    have hm0:0≤meanSquare (z 1):=(meanSquare_bounds (hunit 1)).1
    rw [filter_succ_shift,norm_mul,mul_pow,norm_mean_sq (hunit 1)]
    have hp:=mul_le_mul_of_nonneg_left ht hm0
    nlinarith

lemma filter_ne_zero (J : ℕ) (z : ℕ → ℂ)
    (hunit : ∀k,‖z k‖=1) (hsquare : ∀k,z (k+1)^2=z k)
    (hprincipal : ∀k,0≤(z (k+1)).re) : filter z J≠0 := by
  have h:=(filter_sq_bounds J z hunit hsquare hprincipal).1
  intro he
  rw [he,norm_zero] at h
  norm_num at h

/-- Exact gradient transport, with its geometric scale factor. -/
theorem filter_gradient (J : ℕ) (z : ℕ → ℂ) (hsquare : ∀k,z (k+1)^2=z k) :
    (2:ℂ)^J*filter z J*(z J-1)=z 0-1 := by
  induction J with
  | zero=>simp only [filter_zero,pow_zero,one_mul]
  | succ J ih=>
    rw [filter_succ,pow_succ]
    have h:=hsquare J
    calc
      _=(2:ℂ)^J*filter z J*(z (J+1)^2-1):=by ring
      _=_:=by rw [h];exact ih

def polarizedFactor (z : ℂ) : ℂ := (1+z)*(1+z⁻¹)

lemma norm_polarizedFactor {z : ℂ} (hz : z≠0) :
    ‖polarizedFactor z‖=(‖z‖^2+1+2*z.re)/‖z‖ := by
  have he : polarizedFactor z=(1+z)^2/z := by
    unfold polarizedFactor
    field_simp
    ring
  rw [he,norm_div,norm_pow]
  congr 1
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,
    Complex.add_im,Complex.one_im,zero_add]
  ring

lemma norm_polarized_pair {z : ℂ} (hz : z≠0) :
    ‖polarizedFactor z‖+‖polarizedFactor (-z)‖=2*(‖z‖+‖z‖⁻¹) := by
  rw [norm_polarizedFactor hz,norm_polarizedFactor (neg_ne_zero.mpr hz),norm_neg,Complex.neg_re]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring

lemma norm_polarized_difference {z : ℂ} (hz : z≠0) :
    ‖polarizedFactor z‖-‖polarizedFactor (-z)‖=4*z.re/‖z‖ := by
  rw [norm_polarizedFactor hz,norm_polarizedFactor (neg_ne_zero.mpr hz),norm_neg,Complex.neg_re]
  ring

lemma norm_polarized_pair_le {z : ℂ} (hz : z≠0) {R : ℝ}
    (hr : ‖z‖≤R) (hi : ‖z‖⁻¹≤R) :
    ‖polarizedFactor z‖+‖polarizedFactor (-z)‖≤4*R := by
  rw [norm_polarized_pair hz]
  linarith

lemma norm_polarized_pair_sq_le {z : ℂ} (hz : z≠0) {R : ℝ} (hR : 1≤R)
    (hr : ‖z‖≤R) (hi : ‖z‖⁻¹≤R) :
    ‖polarizedFactor z‖^2+‖polarizedFactor (-z)‖^2≤16*R^2 := by
  have hs:=norm_polarized_pair_le hz hr hi
  have hs0 : 0≤‖polarizedFactor z‖+‖polarizedFactor (-z)‖:=by positivity
  have hR0 : 0≤R:=by linarith
  have hsum_sq : (‖polarizedFactor z‖+‖polarizedFactor (-z)‖)^2≤16*R^2:=by nlinarith
  have hd : |‖polarizedFactor z‖-‖polarizedFactor (-z)‖|≤4 := by
    rw [norm_polarized_difference hz,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_norm]
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
    nlinarith [Complex.abs_re_le_norm z]
  have hdiff_sq : (‖polarizedFactor z‖-‖polarizedFactor (-z)‖)^2≤16 := by
    rw [←sq_abs]
    nlinarith [abs_nonneg (‖polarizedFactor z‖-‖polarizedFactor (-z)‖)]
  nlinarith [sq_nonneg (R-1)]

def radialProduct (R : ℕ → ℝ) (J : ℕ) : ℝ := ∏k∈range J,R (k+1)

lemma radialProduct_mul (R : ℕ → ℝ) (hs : ∀k,(R (k+1))^2=R k) :
    ∀J,radialProduct R J*R J=R 0 := by
  intro J
  induction J with
  | zero=>simp [radialProduct]
  | succ J ih=>
    rw [radialProduct,prod_range_succ]
    change radialProduct R J*R (J+1)*R (J+1)=R 0
    calc
      _=radialProduct R J*(R (J+1))^2:=by ring
      _=_:=by rw [hs J];exact ih

lemma radialProduct_le (R : ℕ → ℝ) (hR : ∀k,1≤R k) (hs : ∀k,(R (k+1))^2=R k)
    (J : ℕ) : radialProduct R J≤R 0 := by
  have hp : 0≤radialProduct R J:=prod_nonneg (fun k _=>le_trans (by norm_num) (hR (k+1)))
  have h:=mul_le_mul_of_nonneg_left (hR J) hp
  rw [mul_one,radialProduct_mul R hs J] at h
  exact h

end Mettapedia.Analysis.DyadicRootAveraging
