/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonStarActivity
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer

/-!
# A coupled Haar bad insertion with the averaged kernel retained

For two SU(2) variables v,w and a boundary parameter r, keep the eleven-factor
Wilson energy

  E_r = 4 psi(v) + psi(vr) + psi(w) + 4 psi(wr^-1) + psi(vw^-1)

and the ordered sixteen-path mean

  M_r = (6 + 6 rr + 2 v + rw + wr)/16.

The weight is exp(-beta E_r) times the actual normalized averaging kernel
rho_(4 beta)(M_r,1)/rho_(4 beta)(1,1). Both variables are integrated over full
probability Haar measure. The flat regional partition is the integral of
this same weight at r=1, not a product of single-link normalizers.

For beta>=0, t<=1/2, and any continuous 0<=B<=1 supported where
F=psi(vw^-1)>=delta, the proved estimate is

  integral exp(t beta F) B W_r / Z_flat
    <= exp(72-beta delta/2-(3/4)beta psi(r)).

In particular the fixed C4 plaquette cutoff gives delta=theta^2/8, and the
thermal choice theta=p/sqrt(beta) gives the exponent72-p^2/16 minus the
boundary payment. No regularity restriction on r or lower bound on |M_r|
is imposed in the numerator. The flat denominator retains its beta^-3
scale; replacing it by a Haar-volume bound would lose this cancellation.

These are bounds for the explicit coupled regional density. Its proposed
side-eight lattice realization is also checked numerically in the accompanying
diagnostic; that numerical check is not a formal identification with every
factor of a lattice conditional. This flat regional denominator is not the
completed kinetic-reference denominator of the multiscale contract. No
arbitrary generated prior, connected-region reconstruction, fourth-response
activity bound or full-Haar signed curvature reserve is inferred here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonAveragedPairActivity
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer
open SU2WilsonAveragedDissipation
abbrev Config := SU2 × SU2
abbrev haar : Measure Config := (volume : Measure SU2).prod (volume : Measure SU2)

def source (u : Config) : ℝ := potential (u.1*u.2⁻¹)
def energy (r : SU2) (u : Config) : ℝ :=
  4*potential u.1+potential (u.1*r)+potential u.2+
    4*potential (u.2*r⁻¹)+source u

def mean (r : SU2) (u : Config) : ℍ :=
  (3/8:ℝ) • (1:ℍ)+(3/8:ℝ) • quaternion (r*r)+
    (1/8:ℝ) • quaternion u.1+(1/16:ℝ) • quaternion (r*u.2)+
      (1/16:ℝ) • quaternion (u.2*r)

@[fun_prop] lemma continuous_source : Continuous source := potential.continuous.comp (by fun_prop)
@[fun_prop] lemma continuous_energy (r : SU2) : Continuous (energy r) := by
  exact ((((continuous_const.mul (potential.continuous.comp continuous_fst)).add
    (potential.continuous.comp (continuous_fst.mul continuous_const))).add
    (potential.continuous.comp continuous_snd)).add
    (continuous_const.mul (potential.continuous.comp (continuous_snd.mul continuous_const)))).add
    continuous_source
@[fun_prop] lemma continuous_mean (r : SU2) : Continuous (mean r) := by
  have hr : Continuous (fun _ : Config => r) := continuous_const
  have h₀ : Continuous (fun _ : Config =>
      (3/8:ℝ) • (1:ℍ)+(3/8:ℝ) • quaternion (r*r)) := continuous_const
  have h₁ : Continuous (fun u : Config => quaternion u.1) :=
    continuous_quaternion.comp continuous_fst
  have h₂ := continuous_quaternion.comp (hr.mul continuous_snd)
  have h₃ := continuous_quaternion.comp (continuous_snd.mul hr)
  have h := ((h₀.add (h₁.const_smul (1/8:ℝ))).add (h₂.const_smul (1/16:ℝ))).add
    (h₃.const_smul (1/16:ℝ))
  exact h

def cost (β : ℝ) (r : SU2) (u : Config) : ℝ :=
  β*energy r u+relativeKernelCost (4*β) (mean r u) 1

@[fun_prop] lemma continuous_cost (β : ℝ) (r : SU2) : Continuous (cost β r) := by
  have hc : Continuous (fun u : Config=>rho (4*β) (mean r u) 1) := by
    have h := continuous_rho.comp (show Continuous (fun u : Config => ((4*β, mean r u), (1:SU2))) from
      (continuous_const.prodMk (continuous_mean r)).prodMk continuous_const)
    exact h
  have hl:=hc.log (fun u=>(rho_pos (4*β) (mean r u) 1).ne')
  exact (continuous_const.mul (continuous_energy r)).add (hl.neg.add continuous_const)

def weight (β : ℝ) (r : SU2) : C(Config,ℝ) :=
  ⟨fun u=>Real.exp (-cost β r u),by fun_prop⟩

def partition (β : ℝ) : ℝ := ∫u : Config,weight β 1 u ∂haar

lemma potential_inv (r : SU2) : potential r⁻¹=potential r := by
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re,
    SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.re_star]

lemma norm_mean_le (r : SU2) (u : Config) : ‖mean r u‖≤1 := by
  have h := norm_add_le ((3/8:ℝ) • (1:ℍ)+(3/8:ℝ) • quaternion (r*r)+
    (1/8:ℝ) • quaternion u.1+(1/16:ℝ) • quaternion (r*u.2))
    ((1/16:ℝ) • quaternion (u.2*r))
  have h1:=norm_add_le ((3/8:ℝ) • (1:ℍ)+(3/8:ℝ) • quaternion (r*r)+
    (1/8:ℝ) • quaternion u.1) ((1/16:ℝ) • quaternion (r*u.2))
  have h2:=norm_add_le ((3/8:ℝ) • (1:ℍ)+(3/8:ℝ) • quaternion (r*r))
    ((1/8:ℝ) • quaternion u.1)
  have h3:=norm_add_le ((3/8:ℝ) • (1:ℍ)) ((3/8:ℝ) • quaternion (r*r))
  norm_num only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3/8),
    abs_of_pos (by norm_num : (0:ℝ)<1/8),abs_of_pos (by norm_num : (0:ℝ)<1/16),
    norm_quaternion,norm_one,mul_one] at h h1 h2 h3
  unfold mean
  linarith only [h,h1,h2,h3]

lemma mean_flat (u : Config) : mean 1 u=
    (3/4:ℝ) • (1:ℍ)+(1/8:ℝ) • (quaternion u.1+quaternion u.2) := by
  simp only [mean,one_mul,mul_one,quaternion_one,smul_add,←add_smul]
  module

lemma norm_mean_flat_ge (u : Config) : (1/2:ℝ)≤‖mean 1 u‖ := by
  rw [mean_flat]
  have h:=norm_add_le (quaternion u.1) (quaternion u.2)
  rw [norm_quaternion,norm_quaternion] at h
  have hh:=norm_sub_le ((3/4:ℝ) • (1:ℍ)+(1/8:ℝ) • (quaternion u.1+quaternion u.2))
    ((1/8:ℝ) • (quaternion u.1+quaternion u.2))
  simp only [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,norm_one,mul_one] at hh
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<3/4),abs_of_pos (by norm_num : (0:ℝ)<1/8)] at hh
  linarith only [h,hh]

lemma mean_flat_scalar (u : Config) :
    pairing (1:SU2) (mean 1 u)=1-(potential u.1+potential u.2)/8 := by
  simp only [pairing,quaternion_one,Quaternion.inner_def,one_mul,Quaternion.re_star,mean_flat]
  simp only [Quaternion.re_add,Quaternion.re_smul,QuaternionAlgebra.re_one,
    Thermal.potential_eq,scalar_eq_quaternion_re]
  ring

lemma kernel_nonneg {β : ℝ} (hβ : 0≤β) (r : SU2) (u : Config) :
    0≤relativeKernelCost (4*β) (mean r u) 1 := by
  have hp:=(abs_le.mp (abs_pairing_le (1:SU2) (mean r u))).2
  exact (mul_nonneg (by positivity) (sub_nonneg.mpr hp)).trans
    (relativeKernelCost_ge (by positivity) (norm_mean_le r u) 1)

lemma energy_lower (r : SU2) (u : Config) :
    (potential u.1+potential u.2)/2+(3/4:ℝ)*potential r+source u≤energy r u := by
  have h1:=potential_mul_triangle u.1⁻¹ (u.1*r)
  have h2:=potential_mul_triangle u.2⁻¹ (u.2*r⁻¹)
  simp only [inv_mul_cancel_left,potential_inv] at h1 h2
  have hv:=(potential_bounds u.1).1
  have hw:=(potential_bounds (u.2*r⁻¹)).1
  unfold energy
  linarith only [h1,h2,hv,hw]

lemma energy_flat (u : Config) : energy 1 u=5*(potential u.1+potential u.2)+source u := by
  simp only [energy,inv_one,mul_one]
  ring

lemma cost_flat_upper {β : ℝ} (hβ : 0≤β) (u : Config) :
    cost β 1 u≤8*β*(potential u.1+potential u.2)+8 := by
  have hr:=radialRemainder_le (s:=4*β) (by positivity) (norm_mean_flat_ge u) (norm_mean_le 1 u)
  have hn:=norm_mean_le 1 u
  have hl:=norm_mean_flat_ge u
  have hF:=potential_mul_triangle u.1 u.2⁻¹
  rw [potential_inv] at hF
  have hp:=mul_le_mul_of_nonneg_left hF hβ
  have hm:=mul_le_mul_of_nonneg_left hn (show 0≤4*β by positivity)
  have hv:=(potential_bounds u.1).1
  have hw:=(potential_bounds u.2).1
  have hpos:=mul_nonneg hβ (add_nonneg hv hw)
  unfold cost
  rw [energy_flat,relativeKernelCost_eq,mean_flat_scalar]
  change β*source u≤_ at hp
  linarith only [hr,hl,hp,hm,hpos]

lemma source_cost_lower {β t : ℝ} (hβ : 0≤β) (ht : t≤1/2) (r : SU2) (u : Config) :
    β*((potential u.1+potential u.2)/2+(3/4:ℝ)*potential r+source u/2)≤
      cost β r u-t*β*source u := by
  have h:=mul_le_mul_of_nonneg_left (energy_lower r u) hβ
  have hk:=kernel_nonneg hβ r u
  have hF:0≤β*source u:=mul_nonneg hβ (potential_bounds _).1
  have htF:=mul_le_mul_of_nonneg_right ht hF
  unfold cost
  nlinarith only [h,hk,htF]

private lemma ci {f : Config → ℝ} (hf : Continuous f) : Integrable f haar :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

lemma partition_pos (β : ℝ) : 0<partition β :=
  WilsonBlockElimination.partition_pos haar (weight β 1) (fun _=>Real.exp_pos _)

def singlePartition (b : ℝ) : ℝ := ∫v : SU2,Real.exp (-b*potential v)

lemma singlePartition_eq (b : ℝ) : singlePartition b=WilsonStarActivity.flatPartition 1 b := by
  have h:=WilsonStarActivity.integral_single b (1:SU2)
  simpa only [singlePartition,WilsonStarActivity.flatPartition,Nat.cast_one,mul_one,
    SU2WilsonAveragedKernel.pairing,quaternion_one,Quaternion.inner_def,one_mul,
    Quaternion.re_star,Thermal.potential_eq,scalar_eq_quaternion_re] using h

lemma singlePartition_pos (b : ℝ) : 0<singlePartition b := by
  rw [singlePartition_eq]
  exact WilsonStarActivity.flatPartition_pos _ _

lemma pair_integral (b : ℝ) :
    (∫u : Config,Real.exp (-b*(potential u.1+potential u.2)) ∂haar)=singlePartition b^2 := by
  simp_rw [mul_add,Real.exp_add]
  simpa only [singlePartition,pow_two] using
    (integral_prod_mul (μ:=(volume : Measure SU2)) (ν:=(volume : Measure SU2)) (L:=ℝ)
      (fun v : SU2=>Real.exp (-b*potential v)) (fun v : SU2=>Real.exp (-b*potential v)))

lemma partition_lower {β : ℝ} (hβ : 0≤β) :
    Real.exp (-8)*singlePartition (8*β)^2≤partition β := by
  rw [←pair_integral,←integral_const_mul]
  apply integral_mono (ci (by
    have hv:Continuous (fun u : Config=>potential u.1):=potential.continuous.comp continuous_fst
    have hw:Continuous (fun u : Config=>potential u.2):=potential.continuous.comp continuous_snd
    fun_prop)) (ci (weight β 1).continuous)
  intro u
  change Real.exp (-8)*Real.exp (-(8*β)*(potential u.1+potential u.2))≤Real.exp (-cost β 1 u)
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [cost_flat_upper hβ u])

lemma singlePartition_half {b : ℝ} (hb : 0≤b) :
    singlePartition (b/2)≤Real.exp 8*singlePartition b := by
  have h:=WilsonStarActivity.flat_ratio (β:=b) (t:=1/2) hb (by norm_num) (by norm_num) 1
  rw [show (1-(1/2:ℝ))*b=b/2 by ring] at h
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at h
  rw [←singlePartition_eq,←singlePartition_eq] at h
  exact (div_le_iff₀ (singlePartition_pos b)).mp h

lemma singlePartition_ratio {β : ℝ} (hβ : 0≤β) :
    singlePartition (β/2)≤Real.exp 32*singlePartition (8*β) := by
  have h1:=singlePartition_half (b:=2*β) (by positivity)
  have h2:=singlePartition_half (b:=4*β) (by positivity)
  have h3:=singlePartition_half (b:=8*β) (by positivity)
  rw [show 2*β/2=β by ring] at h1
  rw [show 4*β/2=2*β by ring] at h2
  rw [show 8*β/2=4*β by ring] at h3
  calc
    _≤Real.exp 8*singlePartition β:=singlePartition_half hβ
    _≤Real.exp 8*(Real.exp 8*singlePartition (2*β)):=mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _≤Real.exp 8*(Real.exp 8*(Real.exp 8*singlePartition (4*β))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (Real.exp_pos _).le
    _≤Real.exp 8*(Real.exp 8*(Real.exp 8*(Real.exp 8*singlePartition (8*β)))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
    _=_:=by rw [←mul_assoc,←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add,←Real.exp_add];norm_num


/-- Full Haar bad insertion with its flat regional partition retained. -/
theorem sourced_bad_integral {β t δ : ℝ} (hβ : 0≤β) (ht : t≤1/2)
    (r : SU2) (B : C(Config,ℝ)) (hB : ∀u,0≤B u ∧ B u≤1)
    (hzero : ∀u,source u<δ→B u=0) :
    (∫u : Config,Real.exp (t*β*source u)*B u*weight β r u ∂haar)/partition β≤
      Real.exp (72-β*δ/2-(3/4:ℝ)*β*potential r) := by
  let A:ℝ:= -β*δ/2-(3/4:ℝ)*β*potential r
  have hpoint (u : Config) :
      Real.exp (t*β*source u)*B u*weight β r u≤
        Real.exp A*Real.exp (-(β/2)*(potential u.1+potential u.2)) := by
    by_cases hF : δ≤source u
    · have hb:=mul_le_mul_of_nonneg_left (hB u).2 (Real.exp_pos (t*β*source u)).le
      have hm:=mul_le_mul_of_nonneg_right hb (show 0≤weight β r u from (Real.exp_pos _).le)
      simp only [mul_one] at hm
      apply hm.trans
      change Real.exp (t*β*source u)*Real.exp (-cost β r u)≤_
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl:=source_cost_lower hβ ht r u
      have hd:=mul_le_mul_of_nonneg_left hF hβ
      dsimp only [A]
      nlinarith only [hl,hd]
    · rw [hzero u (lt_of_not_ge hF),mul_zero,zero_mul]
      positivity
  have hnum : (∫u : Config,Real.exp (t*β*source u)*B u*weight β r u ∂haar)≤
      Real.exp A*singlePartition (β/2)^2 := by
    rw [←pair_integral,←integral_const_mul]
    apply integral_mono (ci (by fun_prop)) (ci (by
      have hv:Continuous (fun u : Config=>potential u.1):=potential.continuous.comp continuous_fst
      have hw:Continuous (fun u : Config=>potential u.2):=potential.continuous.comp continuous_snd
      fun_prop)) hpoint
  have hsq:=pow_le_pow_left₀ (singlePartition_pos (β/2)).le (singlePartition_ratio hβ) 2
  have he : Real.exp A*(Real.exp 32*singlePartition (8*β))^2=
      Real.exp (72+A)*(Real.exp (-8)*singlePartition (8*β)^2) := by
    rw [mul_pow,←Real.exp_nat_mul,←mul_assoc,←Real.exp_add,←mul_assoc,←Real.exp_add]
    congr 1
    congr 1
    norm_num
    ring
  apply (div_le_iff₀ (partition_pos β)).mpr
  calc
    _≤Real.exp A*singlePartition (β/2)^2:=hnum
    _≤Real.exp A*(Real.exp 32*singlePartition (8*β))^2:=mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _=Real.exp (72+A)*(Real.exp (-8)*singlePartition (8*β)^2):=he
    _≤Real.exp (72+A)*partition β:=mul_le_mul_of_nonneg_left (partition_lower hβ) (Real.exp_pos _).le
    _=_:=by dsimp [A];congr 2;ring

/-- The source comparison retains the boundary's classical payment. -/
theorem sourced_partition {β t : ℝ} (hβ : 0≤β) (ht : t≤1/2) (r : SU2) :
    (∫u : Config,Real.exp (t*β*source u)*weight β r u ∂haar)/partition β≤
      Real.exp (72-(3/4:ℝ)*β*potential r) := by
  have h:=sourced_bad_integral (δ:=0) hβ ht r 1 (by intro u;simp) (by
    intro u hu
    exact (not_lt_of_ge (potential_bounds _).1 hu).elim)
  simpa only [ContinuousMap.one_apply,mul_one,mul_zero,zero_div,sub_zero] using h

/-- At a thermal first-witness threshold the entropy is independent of beta. -/
theorem thermal_bad_integral {β t p : ℝ} (hβ : 0<β) (ht : t≤1/2)
    (r : SU2) (B : C(Config,ℝ)) (hB : ∀u,0≤B u ∧ B u≤1)
    (hzero : ∀u,source u<p^2/(8*β)→B u=0) :
    (∫u : Config,Real.exp (t*β*source u)*B u*weight β r u ∂haar)/partition β≤
      Real.exp (72-p^2/16-(3/4:ℝ)*β*potential r) := by
  have h:=sourced_bad_integral hβ.le ht r B hB hzero
  convert h using 1
  congr 1
  field_simp
  ring


open Mettapedia.Analysis

/-- The fixed C4 plaquette cutoff, with its first witness at chord theta/2. -/
def badCutoff (θ : ℝ) : C(Config,ℝ) :=
  ⟨fun u=>1-PolynomialCutoff.cutoff ((8*source u-θ^2)/(3*θ^2)),
    continuous_const.sub (PolynomialCutoff.contDiff_cutoff.continuous.comp (by fun_prop))⟩

lemma badCutoff_bounds (θ : ℝ) (u : Config) : 0≤badCutoff θ u ∧ badCutoff θ u≤1 := by
  have h:=PolynomialCutoff.cutoff_bounds ((8*source u-θ^2)/(3*θ^2))
  change (0:ℝ)≤1-PolynomialCutoff.cutoff _ ∧ 1-PolynomialCutoff.cutoff _≤1
  constructor <;> linarith only [h.1,h.2]

lemma badCutoff_zero {θ : ℝ} (hθ : 0<θ) (u : Config) (h : source u<θ^2/8) :
    badCutoff θ u=0 := by
  have ha : (8*source u-θ^2)/(3*θ^2)≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity)
  change 1-PolynomialCutoff.cutoff _=0
  rw [PolynomialCutoff.cutoff_of_nonpos ha,sub_self]

/-- Actual smooth first-witness cutoff, full Haar integration and exact kernel normalizer. -/
theorem badCutoff_integral {β t θ : ℝ} (hβ : 0≤β) (ht : t≤1/2) (hθ : 0<θ)
    (r : SU2) :
    (∫u : Config,Real.exp (t*β*source u)*badCutoff θ u*weight β r u ∂haar)/partition β≤
      Real.exp (72-β*θ^2/16-(3/4:ℝ)*β*potential r) := by
  have h:=sourced_bad_integral hβ ht r (badCutoff θ) (badCutoff_bounds θ)
    (badCutoff_zero hθ)
  convert h using 1
  congr 1
  ring

/-- Exact identification of the implemented normalized SU(2) kernel factor. -/
theorem weight_eq_kernel (β : ℝ) (r : SU2) (u : Config) :
    weight β r u=Real.exp (-β*energy r u)*
      (rho (4*β) (mean r u) 1/rho (4*β) 1 1) := by
  change Real.exp (-cost β r u)=_
  unfold cost relativeKernelCost
  rw [show -(β*energy r u+(-Real.log (rho (4*β) (mean r u) 1)+
    Real.log (rho (4*β) 1 1)))= -β*energy r u+
    (Real.log (rho (4*β) (mean r u) 1)-Real.log (rho (4*β) 1 1)) by ring,
    Real.exp_add,Real.exp_sub,Real.exp_log (rho_pos _ _ _),Real.exp_log (rho_pos _ _ _)]

end Mettapedia.QuantumTheory.YangMills.WilsonAveragedPairActivity
