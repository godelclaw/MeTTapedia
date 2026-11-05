/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.PeriodicFourierLocalization
import Mettapedia.Analysis.UnitTorusContinuousFourier

/-!
# Periodic descent and Fourier multiplication

Coordinatewise period one suffices for descent to the unit torus; period
2*pi gives the angular version. For continuous complex torus functions,
an absolutely summable Fourier series turns multiplication into exact
coefficient convolution, with convergence included in the statement.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace Mettapedia.Analysis.PeriodicFourierAlgebra
open PeriodicFourierLocalization UnitTorusContinuousFourier UnitAddTorus

lemma periodic_quotient_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    (f : (ι→ℝ)→E) (hf : ∀p i,f (Function.update p i (p i+1))=f p)
    (p q : ι→ℝ) (h : torusQuotient p=torusQuotient q) : f p=f q := by
  have hi (a : ι→ℝ) (i : ι) :
      f (Function.update a i (q i))=f (Function.update a i (p i)) := by
    have hh : ((q i-p i:ℝ):UnitAddCircle)=0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h i).symm
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hh
    have hk' : q i=p i+(k:ℝ) := by
      simp only [zsmul_eq_mul,mul_one] at hk
      linarith
    have hp : Function.Periodic (fun t=>f (Function.update a i t)) 1 := by
      intro t
      simpa only [Function.update_self,Function.update_idem] using hf (Function.update a i t) i
    rw [hk']
    simpa only [mul_one] using hp.int_mul k (p i)
  have hs (s : Finset ι) : f (s.piecewise q p)=f p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hn ih =>
      rw [Finset.piecewise_insert]
      rw [hi]
      have he : Function.update (s.piecewise q p) i (p i)=s.piecewise q p := by
        funext k
        by_cases hk : k=i
        · subst k; simp [hn]
        · simp [hk]
      rw [he,ih]
  simpa using (hs univ).symm

lemma angular_periodic_quotient_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    (f : (ι → ℝ) → E)
    (hf : ∀ p i, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (p q : ι → ℝ) (h : torusQuotient p = torusQuotient q) :
    f (fun i => 2 * Real.pi * p i) = f (fun i => 2 * Real.pi * q i) := by
  apply periodic_quotient_eq _ _ p q h
  intro a i
  have he : (fun k => 2 * Real.pi * (Function.update a i (a i + 1)) k) =
      Function.update (fun k => 2 * Real.pi * a k) i (2 * Real.pi * a i + 2 * Real.pi) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
      ring
    · simp [hk]
  rw [he, hf]

lemma coefficient_character_mul {ι : Type*} [Fintype ι]
    (g : C(UnitAddTorus ι,ℂ)) (k u : ι→ℤ) (c : ℂ) :
    mFourierCoeff ((c • mFourier u)*g) k=c*mFourierCoeff g (k-u) := by
  unfold mFourierCoeff
  have he : (fun x : UnitAddTorus ι=>mFourier (-k) x • (((c • mFourier u)*g) x))=
      (fun x=>c*(mFourier (-(k-u)) x • g x)) := by
    funext x
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rw [show -(k-u)=-k+u by abel,mFourier_add]
    ring
  rw [he,integral_const_mul]

lemma coefficient_mul_hasSum {ι : Type*} [Fintype ι]
    (f g : C(UnitAddTorus ι,ℂ)) (hf : Summable (mFourierCoeff f)) (k : ι→ℤ) :
    HasSum (fun u=>mFourierCoeff f u*mFourierCoeff g (k-u)) (mFourierCoeff (f*g) k) := by
  have hh := (coefficientCLM (E:=ℂ) k).hasSum
    ((hasSum_mFourier_series_of_summable hf).mul_right g)
  simpa only [coefficientCLM_apply,coefficient_character_mul] using hh

end Mettapedia.Analysis.PeriodicFourierAlgebra
