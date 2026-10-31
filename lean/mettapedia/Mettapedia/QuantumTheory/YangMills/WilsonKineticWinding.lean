import Mettapedia.Analysis.PeriodicFourierLocalization
import Mettapedia.Analysis.ExponentialLattice
import Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ordered winding completion of the Wilson kinetic factor

The actual continuous Wilson factor has absolutely summable integer Fourier
coefficients, with explicit weighted bounds uniform in generated depth.
Its finite-torus coefficients are exactly their residue-class sums.
Ordered integer connectors retain the winding paths in a continuous,
gauge-invariant positive nonlinear reference. Its exact difference from the
short-connector reference is a full Gram correction, bounded per plaquette
by `16 * coefficientBudget^2 * exp(-factorDecayRate * floor((n+3)/2)/16)`.
The constant precedes volume, depth and every field; no regularity premise
is required for this value bound.

These reference statements do not identify a generated nonlinear action
or estimate its normalized source partitions. Such comparisons retain their
own action remainders, Haar terms and normalization constants. Scalar factor
reconstruction alone is not an identification of the full real charged and
neutral flat Hessian. Its ordered-Lie and supported-interaction dictionaries
also require separate proofs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Filter
open scoped Classical Topology Quaternion ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open Mettapedia.Analysis.PeriodicFourierLocalization
open WilsonKineticReference WilsonKineticCurvature
open UnitAddTorus

lemma momentumFactor_coordinate_lipschitz (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ)
    (i : Fin 4) (s t : ℝ) :
    ‖momentumFactor j (Function.update p i s) μ ν-momentumFactor j (Function.update p i t) μ ν‖≤
      (40000/(factorRadius/2))*|s-t| := by
  have hd := contDiff_momentumFactor_coordinate j p i μ ν
  have hb (x : ℝ) : ‖deriv (fun y : ℝ=>momentumFactor j (Function.update p i y) μ ν) x‖≤40000/(factorRadius/2) := by
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      momentumFactor_iteratedDeriv_bound j p i μ ν 1 x
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈(Set.univ : Set ℝ))=>hd.differentiable (by simp) x)
    (fun x _=>hb x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hh

lemma continuous_momentumFactor (j : ℕ) (μ ν : Fin 4) :
    Continuous (fun p : Fin 4 → ℝ=>momentumFactor j p μ ν) :=
  continuous_of_coordinate_lipschitz _ (C:=40000/(factorRadius/2)) (by positivity [factorRadius_pos])
    (momentumFactor_coordinate_lipschitz j μ ν)

lemma momentumFactor_phase_invariant (j : ℕ) (μ ν : Fin 4) (p q : Fin 4 → ℝ)
    (h : torusQuotient p=torusQuotient q) :
    momentumFactor j (fun i=>2*Real.pi*p i) μ ν=momentumFactor j (fun i=>2*Real.pi*q i) μ ν := by
  apply congrArg (fun z : ℂ=>Complex.sqrt (z-(wilsonReserve:ℂ)))
  apply momentumCoefficient_eq_of_phases
  intro i
  have hh:=congrArg (fun x : UnitAddTorus (Fin 4)=>fourier (1:ℤ) (x i)) h
  simp only [torusQuotient,fourier_coe_apply,Int.cast_one,mul_one] at hh
  convert hh using 1 <;> congr 1 <;> push_cast <;> ring

def torusFactor (j : ℕ) (μ ν : Fin 4) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p : Fin 4 → ℝ=>momentumFactor j (fun i=>2*Real.pi*p i) μ ν)
    ((continuous_momentumFactor j μ ν).comp (by fun_prop)) (momentumFactor_phase_invariant j μ ν)

lemma realLift_torusFactor (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    realLift (torusFactor j μ ν) p=momentumFactor j p μ ν := by
  unfold realLift torusFactor
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,
    torusDescend_coe]
  congr 1
  funext i
  field_simp

def factorCoefficient (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) : ℂ :=
  mFourierCoeff (torusFactor j μ ν) k

theorem factorCoefficient_exp_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) (i : Fin 4) :
    ‖factorCoefficient j μ ν k‖≤80000*Real.exp (-factorDecayRate*(k i).natAbs) := by
  change ‖mFourierCoeff (torusFactor j μ ν) k‖≤80000*Real.exp (-factorDecayRate*(k i).natAbs)
  have he : realLift (torusFactor j μ ν)=(fun p=>momentumFactor j p μ ν) :=
    funext (realLift_torusFactor j μ ν)
  have hh := norm_mFourierCoeff_exp_decay 3 (torusFactor j μ ν) k i (R:=factorRadius) (B:=40000) factorRadius_pos
  rw [he] at hh
  have h1 : ∀b : Fin 3 → ℝ,ContDiff ℝ ∞ (fun x : ℝ=>momentumFactor j (i.insertNth x b) μ ν) := by
    intro b
    have hh:=contDiff_momentumFactor_coordinate j (i.insertNth 0 b) i μ ν
    simpa only [realLift_torusFactor,Fin.update_insertNth] using hh
  have h2 : ∀b : Fin 3 → ℝ,Function.Periodic (fun x : ℝ=>momentumFactor j (i.insertNth x b) μ ν) (2*Real.pi) := by
    intro b
    have hh:=momentumFactor_coordinate_periodic j (i.insertNth 0 b) i μ ν
    simpa only [realLift_torusFactor,Fin.update_insertNth] using hh
  have h3 : ∀b : Fin 3 → ℝ,∀m : ℕ,∀x : ℝ,‖iteratedDeriv m (fun y : ℝ=>momentumFactor j (i.insertNth y b) μ ν) x‖≤(m.factorial:ℝ)*40000/(factorRadius/2)^m := by
    intro b m x
    have hh:=momentumFactor_iteratedDeriv_bound j (i.insertNth 0 b) i μ ν m x
    simpa only [realLift_torusFactor,Fin.update_insertNth] using hh

  simpa only [show (2:ℝ)*40000=80000 by norm_num,factorDecayRate] using hh h1 h2 h3

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding


namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.Analysis.PeriodicFourierLocalization
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus

theorem factorCoefficient_length_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    ‖factorCoefficient j μ ν k‖≤80000*Real.exp (-(factorDecayRate/4)*(length k:ℝ)) :=
  coordinate_decay_to_length (by norm_num : 0<4) (factorCoefficient j μ ν)
    (by norm_num) factorDecayRate_pos.le (factorCoefficient_exp_decay j μ ν) k

def coefficientBudget : ℝ:=80000*budget 4 (factorDecayRate/8)

lemma coefficientBudget_pos : 0<coefficientBudget := by
  have hh : Real.exp (-(factorDecayRate/8))<1:=Real.exp_lt_one_iff.mpr (by linarith [factorDecayRate_pos])
  have hden : 0<1-Real.exp (-(factorDecayRate/8)) :=sub_pos.mpr hh
  unfold coefficientBudget budget
  exact mul_pos (by norm_num) (pow_pos (div_pos (by positivity) hden) _)

theorem summable_factorCoefficient_weighted (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k=>Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j μ ν k‖) := by
  apply summable_weighted (factorCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/8) (by norm_num) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/8=factorDecayRate/4 by ring] using factorCoefficient_length_decay j μ ν k

theorem tsum_factorCoefficient_weighted_le (j : ℕ) (μ ν : Fin 4) :
    (∑'k,Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j μ ν k‖)≤coefficientBudget := by
  unfold coefficientBudget
  apply tsum_weighted_le (factorCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/8) (by norm_num) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/8=factorDecayRate/4 by ring] using factorCoefficient_length_decay j μ ν k

theorem summable_factorCoefficient (j : ℕ) (μ ν : Fin 4) :
    Summable (factorCoefficient j μ ν) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun k=>norm_nonneg _)
    (factorCoefficient_length_decay j μ ν)
    ((summable_length_kernel (by linarith [factorDecayRate_pos] : 0<factorDecayRate/4) 4).mul_left 80000)

theorem tsum_factorCoefficient_tail_le (j : ℕ) (μ ν : Fin 4) (N : ℕ) :
    (∑'k,tail (factorCoefficient j μ ν) (factorDecayRate/16) N k)≤
      coefficientBudget*Real.exp (-(factorDecayRate/16)*(N:ℝ)) := by
  unfold coefficientBudget
  apply tsum_tail_le (factorCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/16) (r:=factorDecayRate/16)
    (by norm_num) (by linarith [factorDecayRate_pos]) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/16+factorDecayRate/16=factorDecayRate/4 by ring] using factorCoefficient_length_decay j μ ν k

theorem hasSum_factor (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    HasSum (fun k=>factorCoefficient j μ ν k*mFourier k (fun i=>(p i/(2*Real.pi):UnitAddCircle)))
      (momentumFactor j p μ ν) := by
  have hh:=hasSum_mFourier_series_apply_of_summable (f:=torusFactor j μ ν)
    (summable_factorCoefficient j μ ν) (fun i=>(p i/(2*Real.pi):UnitAddCircle))
  have he:=realLift_torusFactor j μ ν p
  unfold realLift at he
  rw [he] at hh
  simpa only [factorCoefficient,smul_eq_mul] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding


namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.Analysis.PeriodicFourierLocalization
open Mettapedia.Analysis.FiniteFourierLocalization
open StrongCouplingCrossing SU2WilsonAveragedFourier
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus

def residue (n : ℕ) (k : Fin 4 → ℤ) : Site 4 n:=fun i=>(k i:ZMod (n+3))
def gridPoint (n : ℕ) (p : Site 4 n) : UnitAddTorus (Fin 4):=
  fun i=>(((p i).val:ℝ)/(n+3:ℝ):UnitAddCircle)

lemma mFourier_gridPoint (n : ℕ) (k : Fin 4 → ℤ) (p : Site 4 n) :
    mFourier k (gridPoint n p)=momentumChar n (residue n k) p := by
  simp only [mFourier,ContinuousMap.coe_mk,gridPoint,fourier_grid]
  rfl

lemma fourier_grid_orthogonality (n : ℕ) (k v : Fin 4 → ℤ) :
    ((n+3:ℂ)^4)⁻¹*(∑p : Site 4 n,
      mFourier (-k) (gridPoint n p)*mFourier v (gridPoint n p))=
      if residue n v=residue n k then 1 else 0 := by
  simp only [mFourier_neg,mFourier_gridPoint]
  rw [←Complex.star_def,sum_star_char]
  by_cases hv : residue n v=residue n k
  · simp only [hv,ite_true]
    have hc : Fintype.card (Site 4 n)=(n+3)^4 :=by simp [Site]
    rw [hc,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_cast))
  · have hc : momentumChar n (residue n k)≠momentumChar n (residue n v) :=by
      intro he;exact hv ((momentumChar_injective n he).symm)
    simp only [hc,hv,ite_false,mul_zero]

theorem hasSum_alias (n j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    HasSum (fun v : Fin 4 → ℤ=>if residue n v=residue n k then factorCoefficient j μ ν v else 0)
      (gridCoefficient n (torusFactor j μ ν) k) := by
  have hs (p : Site 4 n) :=
    (hasSum_mFourier_series_apply_of_summable (f:=torusFactor j μ ν)
      (summable_factorCoefficient j μ ν) (gridPoint n p)).mul_left (mFourier (-k) (gridPoint n p))
  have hh := (hasSum_sum (s:=univ) (fun p _=>hs p)).mul_left (((n+3:ℂ)^4)⁻¹)
  have hterm (v : Fin 4 → ℤ) :
      ((n+3:ℂ)^4)⁻¹*∑p : Site 4 n,
        mFourier (-k) (gridPoint n p)*(factorCoefficient j μ ν v*mFourier v (gridPoint n p))=
        if residue n v=residue n k then factorCoefficient j μ ν v else 0 := by
    calc
      _=factorCoefficient j μ ν v*(((n+3:ℂ)^4)⁻¹*∑p : Site 4 n,
          mFourier (-k) (gridPoint n p)*mFourier v (gridPoint n p)) :=by
        simp only [mul_sum];apply sum_congr rfl;intro p _;ring
      _=_:=by rw [fourier_grid_orthogonality];split_ifs <;> simp
  have hsum : gridCoefficient n (torusFactor j μ ν) k=
      ((n+3:ℂ)^4)⁻¹*∑p : Site 4 n,
        mFourier (-k) (gridPoint n p)*torusFactor j μ ν (gridPoint n p) := by
    have hg:=gridSum_left n ((mFourier (-k))*torusFactor j μ ν)
    simp only [ContinuousMap.mul_apply] at hg
    unfold gridCoefficient
    rw [hg]
    simp only [Fintype.card_fin,Complex.real_smul]
    change (((1:ℝ)/(n+3:ℝ)^4:ℝ):ℂ)*_=((n+3:ℂ)^4)⁻¹*_
    congr 1
    · push_cast; simp only [one_div]
    · exact Finset.sum_congr (by ext x;simp) (fun p _=>rfl)
  rw [hsum]
  exact hh.congr_fun (fun v=>by
    simpa only [factorCoefficient,smul_eq_mul,mul_assoc] using (hterm v).symm)

theorem hasSum_factorKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    HasSum (fun v : Fin 4 → ℤ=>if x+residue n v=y then factorCoefficient j μ ν v else 0)
      (factorKernel n j μ ν x y) := by
  let k : Fin 4 → ℤ:=fun i=>(y i-x i).valMinAbs
  have hk : residue n k=y-x :=by funext i;exact ZMod.coe_valMinAbs _
  have hh:=hasSum_alias n j μ ν k
  rw [gridCoefficient_eq_multi n 3] at hh
  have he : realLift (torusFactor j μ ν)=(fun p=>momentumFactor j p μ ν):=funext (realLift_torusFactor j μ ν)
  rw [he] at hh
  change HasSum _ (multiCoefficient (2*Real.pi) (n+3) 3 (residue n k)
    (fun p=>momentumFactor j p μ ν) 0) at hh
  rw [hk] at hh
  apply hh.congr_fun
  intro v
  simp only [eq_sub_iff_add_eq,add_comm]

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding


namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus
open Mettapedia.Analysis.ExponentialLattice

/-- The coordinate displacement is an integer; it is not shortened modulo the side. -/
def integerPoint {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) (r : ℕ) : Site 4 n:=
  fun i=>x i+if i.val<r then (k i:ZMod (n+3)) else 0

lemma integerPoint_zero {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) : integerPoint x k 0=x :=by
  funext i;simp [integerPoint]
lemma integerPoint_four {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) : integerPoint x k 4=x+residue n k :=by
  funext i;simp [integerPoint,residue,i.isLt]
lemma integerPoint_step {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) (μ : Fin 4) :
    integerPoint x k μ.val+k μ • step μ=integerPoint x k (μ.val+1) :=by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp [integerPoint,step,zsmul_eq_mul]
  · have hv : ν.val≠μ.val:=fun he=>h (Fin.ext he)
    have he : (ν.val<μ.val+1) ↔ (ν.val<μ.val) :=by omega
    simp [integerPoint,step,h,he]

def integerConnector {n : ℕ} {E : Type*} [Group E] (U : Link 4 n → E)
    (x : Site 4 n) (k : Fin 4 → ℤ) : E:=
  axisTransport U (integerPoint x k 0) 0 (k 0)*
  axisTransport U (integerPoint x k 1) 1 (k 1)*
  axisTransport U (integerPoint x k 2) 2 (k 2)*
  axisTransport U (integerPoint x k 3) 3 (k 3)

theorem integerConnector_gauge {n : ℕ} {E : Type*} [Group E] (g : Site 4 n → E)
    (U : Link 4 n → E) (x : Site 4 n) (k : Fin 4 → ℤ) :
    integerConnector (gaugeAct g U) x k=g x*integerConnector U x k*(g (x+residue n k))⁻¹ :=by
  simp only [integerConnector,axisTransport_gauge]
  have h0 : integerPoint x k 0+k 0 • step 0=integerPoint x k 1 :=integerPoint_step x k 0
  have h1 : integerPoint x k 1+k 1 • step 1=integerPoint x k 2 :=integerPoint_step x k 1
  have h2 : integerPoint x k 2+k 2 • step 2=integerPoint x k 3 :=integerPoint_step x k 2
  have h3 : integerPoint x k 3+k 3 • step 3=integerPoint x k 4 :=integerPoint_step x k 3
  rw [h0,h1,h2,h3,integerPoint_zero,integerPoint_four]
  group

@[fun_prop] theorem continuous_integerConnector {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) :
    Continuous (fun U : Field n=>integerConnector U x k) :=by
  unfold integerConnector;fun_prop

def integerBased {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) : SU2:=
  integerConnector U p.1 k*holonomy (fun i=>U (linkAt (p.1+residue n k,p.2) i))*
    (integerConnector U p.1 k)⁻¹

theorem integerBased_gauge {n : ℕ} (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    integerBased (gaugeAct g U) p k=g p.1*integerBased U p k*(g p.1)⁻¹ :=by
  simp only [integerBased,integerConnector_gauge,holonomy_gaugeAct]
  group

@[fun_prop] theorem continuous_integerBased {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    Continuous (fun U : Field n=>integerBased U p k) :=by
  unfold integerBased holonomy;fun_prop

lemma norm_chord_le_two (u : SU2) : ‖WilsonKineticCompletion.chord u‖≤2 :=by
  exact (norm_sub_le _ _).trans (by norm_num [norm_quaternion])

def realCoefficient (j : ℕ) (μ ν : Fin 4) (b : Bool) (k : Fin 4 → ℤ) : ℝ:=
  if b then (factorCoefficient j μ ν k).im else (factorCoefficient j μ ν k).re

lemma abs_realCoefficient_le (j : ℕ) (μ ν : Fin 4) (b : Bool) (k : Fin 4 → ℤ) :
    |realCoefficient j μ ν b k|≤‖factorCoefficient j μ ν k‖ :=by
  unfold realCoefficient;split_ifs
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

lemma norm_integerTerm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) :
    ‖realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased U p k)‖≤
      2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ :=by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (abs_realCoefficient_le _ _ _ _ _)
    (norm_chord_le_two _) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem summable_integerRow {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    Summable (fun k=>realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased U p k)) :=
  Summable.of_norm_bounded ((summable_factorCoefficient j p.2.1.1 p.2.1.2).norm.mul_left 2)
    (norm_integerTerm_le j U p b)

/-- The entire ordered integer path is retained, including every winding. -/
def integerRow {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) : ℍ:=
  ∑'k,realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased U p k)

theorem integerRow_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) :
    integerRow j (gaugeAct g U) p b=frame (g p.1) (g p.1) (integerRow j U p b) :=by
  unfold integerRow
  change _=(frame (g p.1) (g p.1)).toContinuousLinearEquiv _
  rw [ContinuousLinearEquiv.map_tsum]
  apply tsum_congr
  intro k
  simp only [integerBased_gauge,WilsonKineticCompletion.conjugate_chord,map_smul,LinearIsometryEquiv.coe_toContinuousLinearEquiv]

@[fun_prop] theorem continuous_integerRow {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool) :
    Continuous (fun U : Field n=>integerRow j U p b) :=by
  unfold integerRow
  apply continuous_tsum (u:=fun k=>2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖)
  · intro k
    exact (continuous_const : Continuous (fun _ : Field n=>realCoefficient j p.2.1.1 p.2.1.2 b k)).smul (WilsonKineticCompletion.continuous_chord.comp (continuous_integerBased p k))
  · exact (summable_factorCoefficient j p.2.1.1 p.2.1.2).norm.mul_left 2
  · exact fun k U=>norm_integerTerm_le j U p b k

def integerEnergyTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) : ℝ:=
  wilsonReserve*potential (holonomy (fun i=>U (linkAt p i)))+
    (1/2:ℝ)*(‖integerRow j U p false‖^2+‖integerRow j U p true‖^2)

theorem integerEnergyTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) : integerEnergyTerm j (gaugeAct g U) p=integerEnergyTerm j U p :=by
  simp only [integerEnergyTerm,holonomy_gaugeAct,integerRow_gauge,(frame _ _).norm_map]
  have hh : potential (g p.1*holonomy (fun i=>U (linkAt p i))*(g p.1)⁻¹)=potential (holonomy (fun i=>U (linkAt p i))) :=
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _
  rw [hh]

theorem integerEnergyTerm_lower {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    wilsonReserve*potential (holonomy (fun i=>U (linkAt p i)))≤ integerEnergyTerm j U p :=by
  unfold integerEnergyTerm
  nlinarith [sq_nonneg ‖integerRow j U p false‖,sq_nonneg ‖integerRow j U p true‖]

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus
open Mettapedia.Analysis.ExponentialLattice

def shortBased {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) : SU2:=
  basedPlaquette U p.1 (p.1+residue n k,p.2)

def component (b : Bool) : ℂ →L[ℝ] ℝ:=if b then Complex.imCLM else Complex.reCLM

lemma component_apply (b : Bool) (z : ℂ) : component b z=if b then z.im else z.re :=by
  cases b <;> rfl

theorem hasSum_shortRow {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    HasSum (fun k=>realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k))
      (row j U p b) :=by
  have hs (y : Site 4 n) :=((component b).hasSum (hasSum_factorKernel n j p.2.1.1 p.2.1.2 p.1 y)).smul_const
    (WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2)))
  have hh:=hasSum_sum (s:=univ) (fun y _=>hs y)
  have hterm (k : Fin 4 → ℤ) :
      ∑y : Site 4 n,(component b (if p.1+residue n k=y then factorCoefficient j p.2.1.1 p.2.1.2 k else 0)) •
        WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2))=
      realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k) :=by
    cases b <;> simp [component,realCoefficient,shortBased,apply_ite]
  have hvalue : (∑y : Site 4 n,component b (factorKernel n j p.2.1.1 p.2.1.2 p.1 y) •
        WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2)))=row j U p b :=by
    simp only [row,component_apply]
  rw [←hvalue]
  exact hh.congr_fun (fun k=>(hterm k).symm)

def windingTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) : ℍ:=
  realCoefficient j p.2.1.1 p.2.1.2 b k •
    (WilsonKineticCompletion.chord (integerBased U p k)-WilsonKineticCompletion.chord (shortBased U p k))

theorem hasSum_windingTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    HasSum (windingTerm j U p b) (integerRow j U p b-row j U p b) :=by
  have hh:=(summable_integerRow j U p b).hasSum.sub (hasSum_shortRow j U p b)
  exact hh.congr_fun (fun k=>by simp only [windingTerm,smul_sub])

def windingRow {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) : ℍ:=
  ∑'k,windingTerm j U p b k

theorem windingRow_eq {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    windingRow j U p b=integerRow j U p b-row j U p b :=(hasSum_windingTerm j U p b).tsum_eq

lemma integerPoint_eq_coordinatePoint {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) (r : ℕ) :
    integerPoint x k r=coordinatePoint x (x+residue n k) r :=by
  funext i
  by_cases hi : i.val<r <;> simp [integerPoint,coordinatePoint,residue,hi]

lemma integerConnector_eq_short {n : ℕ} {E : Type*} [Group E] (U : Link 4 n → E)
    (x : Site 4 n) (k : Fin 4 → ℤ) (hk : ∀i,(k i:ZMod (n+3)).valMinAbs=k i) :
    integerConnector U x k=WilsonKineticReference.connector U x (x+residue n k) :=by
  simp only [integerConnector,WilsonKineticReference.connector,integerPoint_eq_coordinatePoint,Pi.add_apply,
    add_sub_cancel_left,residue,hk]

lemma integerBased_eq_short {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ)
    (hk : ∀i,(k i:ZMod (n+3)).valMinAbs=k i) : integerBased U p k=shortBased U p k :=by
  simp only [integerBased,shortBased,basedPlaquette,integerConnector_eq_short U p.1 k hk]

lemma valMinAbs_intCast_small (N : ℕ) [NeZero N] (z : ℤ) (hz : 2*z.natAbs<N) :
    (z:ZMod N).valMinAbs=z :=by
  have hm : z.natAbs≤N/2 :=by omega
  rcases z.natAbs_eq with he|he
  · conv_rhs=>rw [he]
    conv_lhs=>rw [he]
    rw [Int.cast_natCast,ZMod.valMinAbs_natCast_of_le_half hm]
  · conv_rhs=>rw [he]
    conv_lhs=>rw [he]
    rw [Int.cast_neg,Int.cast_natCast,ZMod.valMinAbs_neg_of_ne_half,
      ZMod.valMinAbs_natCast_of_le_half hm]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega

lemma short_of_length {n : ℕ} (k : Fin 4 → ℤ) (hk : 2*length k<n+3) :
    ∀i,(k i:ZMod (n+3)).valMinAbs=k i :=by
  intro i
  have hi : (k i).natAbs≤length k :=by
    simpa only [length] using single_le_sum (f:=fun i : Fin 4=>(k i).natAbs) (fun _ _=>Nat.zero_le _) (mem_univ i)
  exact valMinAbs_intCast_small (n+3) (k i) (by omega)

lemma windingTerm_zero_of_length {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) (hk : 2*length k<n+3) : windingTerm j U p b k=0 :=by
  simp only [windingTerm,integerBased_eq_short U p k (short_of_length k hk),sub_self,smul_zero]

lemma norm_windingTerm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) : ‖windingTerm j U p b k‖≤4*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ :=by
  have hc : ‖WilsonKineticCompletion.chord (integerBased U p k)-WilsonKineticCompletion.chord (shortBased U p k)‖≤4 :=
    (norm_sub_le _ _).trans (by linarith [norm_chord_le_two (integerBased U p k),norm_chord_le_two (shortBased U p k)])
  rw [windingTerm,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (abs_realCoefficient_le _ _ _ _ _) hc (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma summable_factorCoefficient_tail (j : ℕ) (μ ν : Fin 4) (N : ℕ) :
    Summable (tail (factorCoefficient j μ ν) (factorDecayRate/16) N) :=by
  apply summable_tail (factorCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/16)
    (r:=factorDecayRate/16) (by norm_num) (by linarith [factorDecayRate_pos]) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/16+factorDecayRate/16=factorDecayRate/4 by ring] using
    factorCoefficient_length_decay j μ ν k

lemma norm_windingTerm_le_tail {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) :
    ‖windingTerm j U p b k‖≤4*tail (factorCoefficient j p.2.1.1 p.2.1.2) (factorDecayRate/16) ((n+3)/2) k :=by
  unfold tail
  split_ifs with hk
  · apply (norm_windingTerm_le j U p b k).trans
    have he : 1≤Real.exp ((factorDecayRate/16)*(length k:ℝ)) :=Real.one_le_exp_iff.mpr (by positivity [factorDecayRate_pos])
    nlinarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (factorCoefficient j p.2.1.1 p.2.1.2 k))]
  · have hz : windingTerm j U p b k=0:=windingTerm_zero_of_length j U p b k (by omega)
    simp only [hz,norm_zero,mul_zero,le_refl]

theorem windingRow_norm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ‖windingRow j U p b‖≤4*coefficientBudget*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
  unfold windingRow
  calc
    _≤∑'k,‖windingTerm j U p b k‖:=norm_tsum_le_tsum_norm (hasSum_windingTerm j U p b).summable.norm
    _≤∑'k,4*tail (factorCoefficient j p.2.1.1 p.2.1.2) (factorDecayRate/16) ((n+3)/2) k :=
      Summable.tsum_le_tsum (norm_windingTerm_le_tail j U p b) (hasSum_windingTerm j U p b).summable.norm
        ((summable_factorCoefficient_tail j p.2.1.1 p.2.1.2 ((n+3)/2)).mul_left 4)
    _≤4*coefficientBudget*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
      rw [tsum_mul_left]
      have hh:=mul_le_mul_of_nonneg_left (tsum_factorCoefficient_tail_le j p.2.1.1 p.2.1.2 ((n+3)/2)) (by norm_num : (0:ℝ)≤4)
      simpa only [mul_assoc] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus
open Mettapedia.Analysis.ExponentialLattice

theorem tsum_factorCoefficient_norm_le (j : ℕ) (μ ν : Fin 4) :
    (∑'k,‖factorCoefficient j μ ν k‖)≤coefficientBudget :=by
  apply le_trans _ (tsum_factorCoefficient_weighted_le j μ ν)
  apply Summable.tsum_le_tsum _ (summable_factorCoefficient j μ ν).norm (summable_factorCoefficient_weighted j μ ν)
  intro k
  have he : 1≤Real.exp ((factorDecayRate/8)*(length k:ℝ)) :=Real.one_le_exp_iff.mpr (by positivity [factorDecayRate_pos])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (factorCoefficient j μ ν k))

theorem integerRow_norm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ‖integerRow j U p b‖≤2*coefficientBudget :=by
  unfold integerRow
  calc
    _≤∑'k,‖realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased U p k)‖ :=
      norm_tsum_le_tsum_norm (summable_integerRow j U p b).norm
    _≤∑'k,2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ :=
      Summable.tsum_le_tsum (norm_integerTerm_le j U p b) (summable_integerRow j U p b).norm
        ((summable_factorCoefficient j p.2.1.1 p.2.1.2).norm.mul_left 2)
    _≤2*coefficientBudget :=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left (tsum_factorCoefficient_norm_le _ _ _) (by norm_num)

theorem shortRow_norm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ‖row j U p b‖≤2*coefficientBudget :=by
  rw [←(hasSum_shortRow j U p b).tsum_eq]
  calc
    _≤∑'k,‖realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k)‖ :=
      norm_tsum_le_tsum_norm (hasSum_shortRow j U p b).summable.norm
    _≤∑'k,2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ :=by
      apply Summable.tsum_le_tsum _ (hasSum_shortRow j U p b).summable.norm
        ((summable_factorCoefficient j p.2.1.1 p.2.1.2).norm.mul_left 2)
      intro k
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (abs_realCoefficient_le _ _ _ _ _) (norm_chord_le_two _) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _≤2*coefficientBudget :=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left (tsum_factorCoefficient_norm_le _ _ _) (by norm_num)

/-- The full nonlinear difference is retained, without a Taylor truncation. -/
def kineticHolonomyTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) : ℝ:=
  integerEnergyTerm j U p-energyTerm j U p

theorem kineticHolonomyTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n) (p : Plaquette 4 n) :
    kineticHolonomyTerm j (gaugeAct g U) p=kineticHolonomyTerm j U p :=by
  simp only [kineticHolonomyTerm,integerEnergyTerm_gauge,energyTerm_gauge]

theorem energyTerm_add_kineticHolonomyTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    energyTerm j U p+kineticHolonomyTerm j U p=integerEnergyTerm j U p :=by
  unfold kineticHolonomyTerm;ring

theorem kineticHolonomyTerm_gram {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    kineticHolonomyTerm j U p=
      ⟪row j U p false,windingRow j U p false⟫_ℝ+⟪row j U p true,windingRow j U p true⟫_ℝ+
      (1/2:ℝ)*(‖windingRow j U p false‖^2+‖windingRow j U p true‖^2) :=by
  have he (b : Bool) : integerRow j U p b=row j U p b+windingRow j U p b :=by
    rw [windingRow_eq];abel
  unfold kineticHolonomyTerm integerEnergyTerm energyTerm
  rw [he false,he true,norm_add_sq_real,norm_add_sq_real]
  ring

lemma abs_norm_sq_sub_norm_sq_le (x y : ℍ) :
    |‖x‖^2-‖y‖^2|≤(‖x‖+‖y‖)*‖x-y‖ :=by
  rw [show ‖x‖^2-‖y‖^2=(‖x‖+‖y‖)*(‖x‖-‖y‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)

theorem kineticHolonomyTerm_abs_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    |kineticHolonomyTerm j U p|≤16*coefficientBudget^2*
      Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
  let D : ℝ:=Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))
  have hd : 0≤D :=(Real.exp_pos _).le
  have hb : 0≤coefficientBudget:=coefficientBudget_pos.le
  have hs (b : Bool) : |‖integerRow j U p b‖^2-‖row j U p b‖^2|≤16*coefficientBudget^2*D :=by
    have hw : ‖integerRow j U p b-row j U p b‖≤4*coefficientBudget*D :=by
      rw [←windingRow_eq];exact windingRow_norm_le j U p b
    have hsum : ‖integerRow j U p b‖+‖row j U p b‖≤4*coefficientBudget :=by
      linarith [integerRow_norm_le j U p b,shortRow_norm_le j U p b]
    calc
      _≤(‖integerRow j U p b‖+‖row j U p b‖)*‖integerRow j U p b-row j U p b‖ :=abs_norm_sq_sub_norm_sq_le _ _
      _≤(4*coefficientBudget)*(4*coefficientBudget*D) :=mul_le_mul hsum hw (norm_nonneg _) (by positivity)
      _=16*coefficientBudget^2*D :=by ring
  have he : kineticHolonomyTerm j U p=(1/2:ℝ)*
      ((‖integerRow j U p false‖^2-‖row j U p false‖^2)+
       (‖integerRow j U p true‖^2-‖row j U p true‖^2)) :=by
    unfold kineticHolonomyTerm integerEnergyTerm energyTerm;ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hh:=abs_add_le (‖integerRow j U p false‖^2-‖row j U p false‖^2)
    (‖integerRow j U p true‖^2-‖row j U p true‖^2)
  nlinarith [hs false,hs true]

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing SU2WilsonAveragedBlock

def windingDisplacement (n : ℕ) (k : Fin 4 → ℤ) (i : Fin 4) : ℤ:=
  k i-(k i:ZMod (n+3)).valMinAbs

theorem windingDisplacement_divisible (n : ℕ) (k : Fin 4 → ℤ) (i : Fin 4) :
    (n+3:ℤ)∣windingDisplacement n k i :=by
  rw [show (n+3:ℤ)=((n+3:ℕ):ℤ) by omega,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [windingDisplacement,Int.cast_sub,ZMod.coe_valMinAbs,sub_self]

theorem windingTerm_ne_zero_has_winding {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) (hne : windingTerm j U p b k≠0) :
    ∃i : Fin 4,∃w : ℤ,w≠0 ∧ windingDisplacement n k i=(n+3:ℤ)*w :=by
  have hn : ¬∀i,(k i:ZMod (n+3)).valMinAbs=k i :=by
    intro hk
    apply hne
    simp only [windingTerm,integerBased_eq_short U p k hk,sub_self,smul_zero]
  obtain ⟨i,hi⟩:=not_forall.mp hn
  have hd : windingDisplacement n k i≠0:=sub_ne_zero.mpr (by intro he;exact hi he.symm)
  obtain ⟨w,hw⟩:=windingDisplacement_divisible n k i
  refine ⟨i,w,?_,hw⟩
  intro hz
  rw [hz,mul_zero] at hw
  exact hd hw

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
