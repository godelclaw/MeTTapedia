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

end Mettapedia.Analysis.DyadicRootAveraging
