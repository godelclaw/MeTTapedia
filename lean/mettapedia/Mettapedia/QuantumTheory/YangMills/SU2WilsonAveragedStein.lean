/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarHistory
import Mettapedia.Analysis.CompactIntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full Haar integration by parts for averaged Wilson histories

The compact Haar normalizer is smooth in all quaternion coordinates,
including zero path means. The complete normalized history cost is C²
in the actual independent logarithmic coordinates. All generated
interactions and finite-parameter normalizers remain explicit.

The Haar Jacobian and its first derivative vanish at radius pi. The
complete coordinate weight therefore has a compactly supported C¹ zero
extension. Integration by parts holds on the full product of Haar balls
for every C¹ mark. The normalized linear identity expresses departures
from a Gaussian second moment through the actual weighted score residual.
The coordinate normalizer is exactly the existing history partition.

Two integrations by parts also give a second Gaussian identity on full
coordinate slices. A second-order full-dimensional representation,
quantitative spatial estimates and a positive susceptibility reserve
require further results. The first-order identity does not assume a C²
zero extension or small-field conditioning.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
open Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

lemma haarJacobian_hasFDerivAt_boundary {a : Vector} (ha : ‖a‖=Real.pi) :
    HasFDerivAt haarJacobian (0 : Vector →L[ℝ] ℝ) a := by
  have h : HasFDerivAt (fun x : Vector => Real.sinc ‖x‖)
      (fderiv ℝ (fun x : Vector => Real.sinc ‖x‖) a) a :=
    (contDiff_sinc_norm.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hz : Real.sinc ‖a‖=0 := by rw [ha,Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi,zero_div]
  convert! (h.pow 2).mul_const (2*Real.pi^2)⁻¹ using 1
  simp [hz]

private lemma interval_second_stein (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
    (p a b : ℝ) (hwa : w a=0) (hwb : w b=0)
    (hwa' : deriv w a=0) (hwb' : deriv w b=0) :
    (∫x in a..b,(p^2*x^2-p)*w x*Real.exp (-p*x^2/2))=
      ∫x in a..b,deriv (deriv w) x*Real.exp (-p*x^2/2) := by
  let f : ℝ → ℝ := fun x=>Real.exp (-p*x^2/2)
  let g : ℝ → ℝ := fun x=>-p*x*f x
  have hf : Continuous f := by dsimp [f];fun_prop
  have hg : Continuous g := by dsimp [g];fun_prop
  have hw' : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    convert! ((((hasDerivAt_id x).pow 2).const_mul (-p)).div_const 2).exp using 1
    dsimp [f,g]
    ring
  have dg (x : ℝ) : HasDerivAt g ((p^2*x^2-p)*f x) x := by
    convert! (((hasDerivAt_id x).const_mul (-p)).mul (df x)) using 1
    dsimp [g]
    ring
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x (_ : x∈uIcc a b)=>(hw.differentiable (by norm_num) x).hasDerivAt)
    (fun x (_ : x∈uIcc a b)=>dg x)
    (hw'.continuous.intervalIntegrable a b)
    ((by fun_prop : Continuous (fun x=>(p^2*x^2-p)*f x)).intervalIntegrable a b)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x (_ : x∈uIcc a b)=>(hw'.differentiable (by norm_num) x).hasDerivAt)
    (fun x (_ : x∈uIcc a b)=>df x)
    ((hw'.continuous_deriv (by norm_num)).intervalIntegrable a b)
    (hg.intervalIntegrable a b)
  simp only [hwa,hwb,hwa',hwb',zero_mul,sub_zero,zero_sub] at h1 h2
  rw [h2,neg_neg] at h1
  simpa only [f,mul_assoc,mul_left_comm,mul_comm] using h1

lemma productHaar_slice_boundary {ι : Type*} [Fintype ι]
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (A : ι → ℝ → Vector)
    (hA : ∀i,ContDiff ℝ 2 (A i)) (t : ℝ) (hbd : ∃i,‖A i t‖=Real.pi) :
    (F t*∏i,haarJacobian (A i t))=0 ∧
      HasDerivAt (fun x=>F x*∏i,haarJacobian (A i x)) 0 t := by
  classical
  obtain ⟨i,hi⟩:=hbd
  have hJ : ContDiff ℝ 2 haarJacobian :=
    ((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp)
  let R : ℝ → ℝ:=fun x=>F x*∏j∈Finset.univ.erase i,haarJacobian (A j x)
  have hR : ContDiff ℝ 2 R := hF.mul (contDiff_prod (fun j _=>hJ.comp (hA j)))
  have he : (fun x=>F x*∏j,haarJacobian (A j x))=(fun x=>R x*haarJacobian (A i x)) := by
    funext x
    dsimp only [R]
    rw [mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hz : haarJacobian (A i t)=0 := by
    simp [haarJacobian,hi,Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi]
  have hdi := (haarJacobian_hasFDerivAt_boundary hi).comp_hasDerivAt t
    ((hA i).differentiable (by norm_num) t).hasDerivAt
  have hd := ((hR.differentiable (by norm_num) t).hasDerivAt.mul hdi)
  constructor
  · change (fun x=>F x*∏i,haarJacobian (A i x)) t=0
    rw [he]
    simp [hz]
  · rw [he]
    convert! hd using 1
    simp [hz]

/-- Full product-Haar chart slices; the two endpoints may hit different factors. -/
lemma productHaar_slice_second_stein {ι : Type*} [Fintype ι]
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (A : ι → ℝ → Vector)
    (hA : ∀i,ContDiff ℝ 2 (A i)) (a b p : ℝ)
    (ha : ∃i,‖A i a‖=Real.pi) (hb : ∃i,‖A i b‖=Real.pi) :
    (∫t in a..b,(p^2*t^2-p)*(F t*∏i,haarJacobian (A i t))*Real.exp (-p*t^2/2))=
      ∫t in a..b,deriv (deriv (fun t=>F t*∏i,haarJacobian (A i t))) t*Real.exp (-p*t^2/2) := by
  have hJ : ContDiff ℝ 2 haarJacobian :=
    ((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp)
  have hw : ContDiff ℝ 2 (fun t=>F t*∏i,haarJacobian (A i t)) :=
    hF.mul (contDiff_prod (fun i _=>hJ.comp (hA i)))
  have hleft:=productHaar_slice_boundary F hF A hA a ha
  have hright:=productHaar_slice_boundary F hF A hA b hb
  exact interval_second_stein _ hw p a b hleft.1 hright.1 hleft.2.deriv hright.2.deriv


open SU2WilsonBlockPilot SU2WilsonAveragedKernel
open Mettapedia.Analysis.CompactIntegrationByParts

private def pairingOperator : ℍ →L[ℝ] C(SU2,ℝ) :=
  LinearMap.mkContinuous
    {toFun:=fun q=>⟨fun v=>pairing v q,by fun_prop⟩
     map_add':=by intro q r;ext v;simp [pairing,inner_add_right]
     map_smul':=by intro s q;ext v;simp [pairing,inner_smul_right]} 1 (by
       intro q
       rw [one_mul]
       exact (ContinuousMap.norm_le _ (norm_nonneg q)).mpr (fun v=>abs_pairing_le v q))

lemma contDiff_Z (s : ℝ) : ContDiff ℝ ω (Z s) := by
  have : NormedAlgebra ℚ C(SU2,ℝ):=NormedAlgebra.restrictScalars ℚ ℝ C(SU2,ℝ)
  have hexp : ContDiff ℝ ω (NormedSpace.exp : C(SU2,ℝ) → C(SU2,ℝ)) :=
    contDiff_iff_contDiffAt.mpr (fun x=>(NormedSpace.exp_analytic (𝕂:=ℝ) x).contDiffAt)
  have he (q : ℍ) : NormedSpace.exp (s • pairingOperator q)=weight s q := by
    ext v
    have hh:=NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v)
      (ContinuousMap.evalCLM (R:=ℝ) v).continuous (s • pairingOperator q)
    change (NormedSpace.exp (s • pairingOperator q)) v=NormedSpace.exp (s*pairing v q) at hh
    simpa only [weight,ContinuousMap.coe_mk,Real.exp_eq_exp_ℝ] using hh
  have hc:=((CompactTransferGap.IntegralKernel.integralMap (volume : Measure SU2)).contDiff).comp
    (hexp.comp (s • pairingOperator).contDiff)
  change ContDiff ℝ ω (fun q : ℍ=>CompactTransferGap.IntegralKernel.integralMap volume
    (NormedSpace.exp (s • pairingOperator q))) at hc
  have hz : (fun q : ℍ=>CompactTransferGap.IntegralKernel.integralMap volume
      (NormedSpace.exp (s • pairingOperator q)))=Z s := by
    funext q
    rw [he,CompactTransferGap.IntegralKernel.integralMap_apply]
    rfl
  rw [hz] at hc
  exact hc

/-- The full smooth normalizer specializes to any C² parameter curve. -/
lemma contDiff_Z_curve (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (fun t=>Z s (q t)) :=
  ((contDiff_Z s).of_le (by simp : (2:ℕ∞ω)≤ω)).comp hq

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedClassical SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedLaplace
open SU2WilsonAveragedHaarHistory
section Smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma contDiff_relativeKernelCost (s : ℝ) (q : X → ℍ) (v : X → SU2)
    (hq : ContDiff ℝ 2 q) (hv : ContDiff ℝ 2 (fun t=>quaternion (v t))) :
    ContDiff ℝ 2 (fun t=>relativeKernelCost s (q t) (v t)) := by
  have he : (fun t=>relativeKernelCost s (q t) (v t))=
      (fun t=>-(s*⟪quaternion (v t),q t⟫_ℝ)+Real.log (Z s (q t))+Real.log (rho s 1 1)) := by
    funext t
    change -Real.log (rho s (q t) (v t))+Real.log (rho s 1 1)=_
    rw [rho,Real.log_div (weight_pos s (q t) (v t)).ne' (Z_pos s (q t)).ne']
    simp only [weight,ContinuousMap.coe_mk,Real.log_exp,pairing]
    ring
  rw [he]
  exact ((contDiff_const.mul (hv.inner ℝ hq)).neg.add
    (((contDiff_Z s).of_le (by simp) |>.comp hq).log (fun t=>(Z_pos s (q t)).ne'))).add contDiff_const

lemma contDiff_jointCost_section {n : ℕ} (β α : ℝ)
    (V : X → Field n) (u : X → RootConfig n)
    (hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
    (hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))) :
    ContDiff ℝ 2 (fun t=>jointCost β α (V t) (rootedSection n (V t) (u t))) := by
  apply ContDiff.add
  · exact contDiff_const.mul ((contDiff_action_components _ (contDiff_quaternion_section V u hV hu)).of_le
      (by simp))
  · apply ContDiff.sum
    intro l _
    exact contDiff_relativeKernelCost (α*β) _ _
      ((contDiff_mean_section V u hV hu l).of_le (by simp)) ((hV l).of_le (by simp))

lemma contDiff_finest_rootMap (n : ℕ) : ∀j (V : X → Field n) (u : X → NoiseConfig n j)
    (_hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
    (_hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i)))
    (e : Link 4 (scaleIndex n (j+1))),
    ContDiff ℝ ω (fun t=>quaternion (finestField n j (historyRootMap n j (V t) (u t)) e)) := by
  intro j
  induction j with
  | zero=>
    intro V u hV hu e
    exact contDiff_quaternion_section V u hV hu e
  | succ j ih=>
    intro V u hV hu e
    let B (t : X):=finestField n j (historyRootMap n j (V t) (fun i=>u t (.inl i)))
    let w (t : X) (i : RootIndex (scaleIndex n (j+1))):=u t (.inr i)
    exact contDiff_quaternion_section B w (ih V _ hV (fun i=>hu (.inl i)))
      (fun i=>hu (.inr i)) e

/-- Global smoothness of the complete actual cost, with every normalized kernel retained. -/
lemma contDiff_historyCost_rootMap (n : ℕ) (β α : ℝ) :
    ∀j (V : X → Field n) (u : X → NoiseConfig n j)
      (_hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
      (_hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))),
      ContDiff ℝ 2 (fun t=>historyCost n j β α (V t,historyRootMap n j (V t) (u t))) := by
  intro j
  induction j with
  | zero=>
    intro V u hV hu
    convert! contDiff_jointCost_section β α V u hV hu using 1
    funext t
    exact historyCost_zero n β α (V t) _
  | succ j ih=>
    intro V u hV hu
    let B (t : X):=finestField n j (historyRootMap n j (V t) (fun i=>u t (.inl i)))
    let w (t : X) (i : RootIndex (scaleIndex n (j+1))):=u t (.inr i)
    have hB : ∀e,ContDiff ℝ ω (fun t=>quaternion (B t e)):=
      contDiff_finest_rootMap n j V _ hV (fun i=>hu (.inl i))
    have hp:=ih V (fun t i=>u t (.inl i)) hV (fun i=>hu (.inl i))
    have hj:=contDiff_jointCost_section β α B w hB (fun i=>hu (.inr i))
    have hbare : ContDiff ℝ 2 (fun t=>β*SU2WilsonAssembly.ScaleTwo.totalAction _ (B t)):=
      contDiff_const.mul ((contDiff_action_components B hB).of_le (by simp : (2:ℕ∞ω)≤ω))
    convert! (hj.add hp).sub hbare using 1
    funext t
    exact historyCost_succ n j β α (V t) _



end Smooth

lemma contDiff_historyCost_chart (n j : ℕ) (β α : ℝ) (V : Field n) :
    ContDiff ℝ 2 (fun A : HistoryTangent n j=>historyCost n j β α (V,historyChart n j V A)) := by
  change ContDiff ℝ 2 (fun A : HistoryTangent n j=>historyCost n j β α
    (V,historyRootMap n j V (fun i=>expChart (A i))))
  apply contDiff_historyCost_rootMap (X:=HistoryTangent n j) n β α j
    (fun _ : HistoryTangent n j=>V) (fun A i=>expChart (A i)) (fun _=>contDiff_const)
  intro i
  simp only [quaternion_expChart]
  exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp (contDiff_apply ℝ (fun _ => Vector) i)

lemma contDiff_historyCost_chart_line (n j : ℕ) (β α : ℝ) (V : Field n)
    (A B : HistoryTangent n j) :
    ContDiff ℝ 2 (fun t : ℝ=>historyCost n j β α (V,historyChart n j V (A+t • B))) :=
  (contDiff_historyCost_chart n j β α V).comp (by fun_prop)

/-- The complete actual coordinate density; the integration domain stays explicit. -/
def historyCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  Real.exp (-historyCost n j β α (V,historyChart n j V A))*productJacobian A

/-- Retained fields and rooting references are independent throughout the exact chain. -/
lemma chain_density_eq_noise_reference (n : ℕ) (s : ℝ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ))
    (_hW : ∀ (g : Site 4 (scaleIndex n (j+1)) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V R : Field n),
    SU2WilsonAveragedChain.density n s (j+1) W V=
      ∫u : NoiseConfig n j,W (finestField n j (historyRootMap n j R u))*
        historyKernel n s j (V,historyRootMap n j R u) := by
  intro j
  induction j with
  | zero=>
    intro W hW V R
    exact coarseDensity_eq_noise_reference n s W hW V R
  | succ j ih=>
    intro W hW V R
    let H : C(NoiseConfig n j,History n j):=⟨historyRootMap n j R,
      (continuous_historyRootMap n j).comp (continuous_const.prodMk continuous_id)⟩
    let P : C(NoiseConfig n j,Field (scaleIndex n (j+1))):=
      ⟨fun u=>finestField n j (H u),(continuous_finestField n j).comp H.continuous⟩
    change SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V=_
    rw [ih _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ W hW) V R]
    exact integral_chain_rooted_step n j s W hW V H P

lemma relativeDensity_eq_referenceIntegral (n j : ℕ) (β α : ℝ) (V R : Field n) :
    relativeDensity n j β α V=
      ∫u : NoiseConfig n j,Real.exp (-historyCost n j β α (V,historyRootMap n j R u)) := by
  unfold relativeDensity
  simp only [ContinuousMap.coe_mk]
  rw [chain_density_eq_noise_reference n (α*β) j (wilsonDensity (scaleIndex n j) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U) V R]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (exp_neg_historyCost n j β α V (historyRootMap n j R u)).symm


lemma relativeDensity_eq_referenceCoordinateIntegral (n j : ℕ) (β α : ℝ) (V R : Field n) :
    relativeDensity n j β α V=
      ∫A in logDomain (NoiseIndex n j),
        Real.exp (-historyCost n j β α (V,historyChart n j R A))*productJacobian A := by
  rw [relativeDensity_eq_referenceIntegral n j β α V R]
  let F : C(NoiseConfig n j,ℝ):=⟨fun u=>Real.exp (-historyCost n j β α (V,historyRootMap n j R u)),by fun_prop⟩
  change (∫u : NoiseConfig n j,F u)=_
  rw [SU2HaarLaplace.integral_chart _ F.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with A
  simp only [F,ContinuousMap.coe_mk,historyChart,mul_comm]

lemma integral_historyCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n) :
    (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α V A)=relativeDensity n j β α V := by
  simpa only [historyCoordinateWeight] using
    (relativeDensity_eq_referenceCoordinateIntegral n j β α V V).symm

@[fun_prop] lemma contDiff_historyCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n) :
    ContDiff ℝ 2 (historyCoordinateWeight n j β α V) := by
  apply ContDiff.mul
  · exact Real.contDiff_exp.comp (contDiff_historyCost_chart n j β α V).neg
  · apply contDiff_prod
    intro i _
    exact (((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp : (2:ℕ∞ω)≤ω)).comp
      (contDiff_apply ℝ (fun _ => Vector) i)

/-- A full-history Haar chart slice with no small-field or nonzero-center premise. -/
lemma history_slice_second_stein (n j : ℕ) (β α : ℝ) (V : Field n)
    (A B : HistoryTangent n j) (a b p : ℝ)
    (ha : ∃i,‖A i+a • B i‖=Real.pi) (hb : ∃i,‖A i+b • B i‖=Real.pi) :
    let W : ℝ → ℝ:=fun t=>historyCoordinateWeight n j β α V (A+t • B)
    let w : ℝ → ℝ:=fun t=>Real.exp (p*t^2/2)*W t
    (∫t in a..b,(p^2*t^2-p)*W t)=
      ∫t in a..b,deriv (deriv w) t*Real.exp (-p*t^2/2) := by
  dsimp only
  let C : ℝ → ℝ:=fun t=>historyCost n j β α (V,historyChart n j V (A+t • B))
  let E : ℝ → ℝ:=fun t=>Real.exp (-C t+p*t^2/2)
  have hC : ContDiff ℝ 2 C:=contDiff_historyCost_chart_line n j β α V A B
  have hE : ContDiff ℝ 2 E := by dsimp only [E];fun_prop
  have hh:=productHaar_slice_second_stein E hE (fun i t=>A i+t • B i)
    (fun _=>by fun_prop) a b p ha hb
  have hw : (fun t : ℝ=>Real.exp (p*t^2/2)*historyCoordinateWeight n j β α V (A+t • B))=
      (fun t=>E t*∏i,haarJacobian (A i+t • B i)) := by
    funext t
    dsimp only [historyCoordinateWeight,productJacobian,E,C,Pi.add_apply,Pi.smul_apply]
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  rw [hw]
  rw [←hh]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only [historyCoordinateWeight,productJacobian,E,C,Pi.add_apply,Pi.smul_apply]
  have he : Real.exp (-historyCost n j β α (V,historyChart n j V (A+t • B))+p*t^2/2)*
      Real.exp (-p*t^2/2)=Real.exp (-historyCost n j β α (V,historyChart n j V (A+t • B))) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [←he]
  ring

section HaarDomain
variable {ι : Type*} [Fintype ι]

lemma logDomain_eq_ball : logDomain ι=Metric.ball (0 : ι → Vector) Real.pi := by
  simpa only [logDomain,Pi.zero_apply] using (ball_pi (0:ι→Vector) Real.pi_pos).symm

lemma productHaar_boundary (F : (ι → Vector) → ℝ) (hF : ContDiff ℝ 1 F)
    (A : ι → Vector) (hbd : ∃i,‖A i‖=Real.pi) :
    F A*productJacobian A=0 ∧
      HasFDerivAt (fun B=>F B*productJacobian B) (0 : (ι→Vector) →L[ℝ] ℝ) A := by
  classical
  obtain ⟨i,hi⟩:=hbd
  have hJ : ContDiff ℝ 1 haarJacobian :=
    ((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp)
  let R : (ι→Vector) → ℝ:=fun B=>F B*∏j∈Finset.univ.erase i,haarJacobian (B j)
  have hR : ContDiff ℝ 1 R := hF.mul (contDiff_prod
    (fun j _=>hJ.comp (contDiff_apply ℝ (fun _ => Vector) j)))
  have he : (fun B=>F B*productJacobian B)=(fun B=>R B*haarJacobian (B i)) := by
    funext B
    dsimp only [R,productJacobian]
    rw [mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hz : haarJacobian (A i)=0 := by
    simp [haarJacobian,hi,Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi]
  have hdj:= (haarJacobian_hasFDerivAt_boundary hi).comp A
    ((ContinuousLinearMap.proj i : (ι→Vector) →L[ℝ] Vector).hasFDerivAt)
  have hd:= (hR.differentiable (by norm_num) A).hasFDerivAt.mul hdj
  constructor
  · change (fun B=>F B*productJacobian B) A=0
    rw [he]
    simp [hz]
  · rw [he]
    convert! hd using 1
    simp [hz]

lemma logDomain_frontier_has_boundary (A : ι → Vector) (hA : A∈frontier (logDomain ι)) :
    ∃i,‖A i‖=Real.pi := by
  classical
  have hs : IsOpen (logDomain ι) := by rw [logDomain_eq_ball];exact Metric.isOpen_ball
  rw [frontier,hs.interior_eq] at hA
  have hclosed : A∈Metric.closedBall (0 : ι→Vector) Real.pi :=
    (closure_minimal (by rw [logDomain_eq_ball];exact Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall) hA.1
  have hnorm : ‖A‖≤Real.pi := by simpa only [Metric.mem_closedBall,dist_zero_right] using hclosed
  have hnot : ¬∀i,‖A i‖<Real.pi := by
    intro hh
    apply hA.2
    change ∀i∈Set.univ,A i∈Metric.ball 0 Real.pi
    intro i _
    simpa only [Metric.mem_ball,dist_zero_right] using hh i
  obtain ⟨i,hi⟩:=not_forall.mp hnot
  exact ⟨i,le_antisymm ((norm_le_pi_norm A i).trans hnorm) (le_of_not_gt hi)⟩

private lemma contDiff_one_cutHaar (F : (ι→Vector) → ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 ((logDomain ι).indicator (fun A=>F A*productJacobian A)) := by
  have hJ : ContDiff ℝ 1 (productJacobian (ι:=ι)) := by
    apply contDiff_prod
    intro i _
    exact (((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp : (1:ℕ∞ω)≤ω)).comp
      (contDiff_apply ℝ (fun _ => Vector) i)
  apply contDiff_one_indicator_of_frontier _ (by rw [logDomain_eq_ball];exact Metric.isOpen_ball)
    _ (hF.mul hJ)
  intro A hA
  have hh:=productHaar_boundary F hF A (logDomain_frontier_has_boundary A hA)
  exact ⟨hh.1,hh.2.fderiv⟩

private lemma hasCompactSupport_cutHaar (F : (ι→Vector) → ℝ) :
    HasCompactSupport ((logDomain ι).indicator (fun A=>F A*productJacobian A)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ι→Vector) Real.pi)
  intro A hA
  exact indicator_of_notMem (fun h=>hA (Metric.ball_subset_closedBall ((logDomain_eq_ball (ι:=ι)) ▸ h))) _


lemma productHaar_ibp (F g : (ι→Vector) → ℝ) (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g)
    (b : ι→Vector) :
    (∫A in logDomain ι,(F A*productJacobian A)*fderiv ℝ g A b)=
      -(∫A in logDomain ι,fderiv ℝ (fun A=>F A*productJacobian A) A b*g A) := by
  classical
  let W : (ι→Vector) → ℝ:=fun A=>F A*productJacobian A
  let D : (ι→Vector) → ℝ:=(logDomain ι).indicator W
  have hs : IsOpen (logDomain ι):=by rw [logDomain_eq_ball];exact Metric.isOpen_ball
  have hJ : ContDiff ℝ 1 (productJacobian (ι:=ι)) := by
    apply contDiff_prod
    intro i _
    exact (((contDiff_sinc_norm.pow 2).div_const _).of_le (by simp : (1:ℕ∞ω)≤ω)).comp
      (contDiff_apply ℝ (fun _ => Vector) i)
  have hW : ContDiff ℝ 1 W:=hF.mul hJ
  have hD : ContDiff ℝ 1 D:=contDiff_one_cutHaar F hF
  have hbd (A : ι→Vector) (hA : A∈frontier (logDomain ι)) : W A=0 ∧ fderiv ℝ W A=0 := by
    have hh:=productHaar_boundary F hF A (logDomain_frontier_has_boundary A hA)
    exact ⟨hh.1,hh.2.fderiv⟩
  have hd (A : ι→Vector) : fderiv ℝ D A b=(logDomain ι).indicator (fun A=>fderiv ℝ W A b) A := by
    rw [(hasFDerivAt_indicator_of_frontier _ hs W (hW.differentiable (by norm_num)) hbd A).fderiv]
    by_cases hA : A∈logDomain ι <;> simp [hA]
  have hi (f h : (ι→Vector) → ℝ) :
      (∫A,(logDomain ι).indicator f A*h A)=(∫A in logDomain ι,f A*h A) := by
    rw [←integral_indicator hs.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with A
    by_cases hA : A∈logDomain ι <;> simp [hA]
  have h:=integral_mul_fderiv_compact D g hD hg (hasCompactSupport_cutHaar F) b
  rw [hi] at h
  rw [h]
  congr 1
  simp_rw [hd]
  exact hi _ _

end HaarDomain

lemma history_coordinate_ibp (n j : ℕ) (β α : ℝ) (V : Field n)
    (g : HistoryTangent n j → ℝ) (hg : ContDiff ℝ 1 g) (b : HistoryTangent n j) :
    (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α V A*fderiv ℝ g A b)=
      -(∫A in logDomain (NoiseIndex n j),fderiv ℝ (historyCoordinateWeight n j β α V) A b*g A) := by
  let F : HistoryTangent n j → ℝ:=fun A=>Real.exp (-historyCost n j β α (V,historyChart n j V A))
  have hF : ContDiff ℝ 1 F:=Real.contDiff_exp.comp
    ((contDiff_historyCost_chart n j β α V).of_le (by norm_num)).neg
  exact productHaar_ibp F g hF hg b

lemma history_linear_stein (n j : ℕ) (β α : ℝ) (V : Field n)
    (L : HistoryTangent n j →L[ℝ] ℝ) (b : HistoryTangent n j) :
    (∫A in logDomain (NoiseIndex n j),-fderiv ℝ (historyCoordinateWeight n j β α V) A b*L A)=
      L b*relativeDensity n j β α V := by
  have hd (A : HistoryTangent n j) : fderiv ℝ (fun A=>L A) A=L:=L.hasFDerivAt.fderiv
  have hi:=history_coordinate_ibp n j β α V L L.contDiff b
  simp_rw [hd] at hi
  rw [integral_mul_const,integral_historyCoordinateWeight] at hi
  simpa only [_root_.neg_apply,neg_mul,mul_neg,integral_neg,mul_comm] using hi.symm


lemma integrableOn_logDomain_of_continuous {ι : Type*} [Fintype ι]
    (f : (ι→Vector) → ℝ) (hf : Continuous f) : IntegrableOn f (logDomain ι) := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ι→Vector) Real.pi)).mono_set
    (by rw [logDomain_eq_ball];exact Metric.ball_subset_closedBall)

/-- Exact normalized Gaussian correction; its weighted residual keeps the full density. -/
lemma history_gaussian_residual (n j : ℕ) (β α : ℝ) (V : Field n)
    (L : HistoryTangent n j →L[ℝ] ℝ) (b : HistoryTangent n j) :
    (∫A in logDomain (NoiseIndex n j),L A*
      (-(fderiv ℝ (historyCoordinateWeight n j β α V) A b)-L A*historyCoordinateWeight n j β α V A))/
        relativeDensity n j β α V =
      L b-(∫A in logDomain (NoiseIndex n j),(L A)^2*historyCoordinateWeight n j β α V A)/
        relativeDensity n j β α V := by
  let W:=historyCoordinateWeight n j β α V
  have hW : ContDiff ℝ 2 W:=contDiff_historyCoordinateWeight n j β α V
  have hd : Continuous (fun A=>fderiv ℝ W A b):=
    (hW.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfirst : IntegrableOn (fun A=>-(fderiv ℝ W A b)*L A) (logDomain (NoiseIndex n j)) :=
    integrableOn_logDomain_of_continuous _ (hd.neg.mul L.continuous)
  have hsecond : IntegrableOn (fun A=>(L A)^2*W A) (logDomain (NoiseIndex n j)) :=
    integrableOn_logDomain_of_continuous _ ((L.continuous.pow 2).mul hW.continuous)
  have hi : (∫A in logDomain (NoiseIndex n j),L A*(-(fderiv ℝ W A b)-L A*W A))=
      L b*relativeDensity n j β α V-(∫A in logDomain (NoiseIndex n j),(L A)^2*W A) := by
    calc
      _=∫A in logDomain (NoiseIndex n j),-(fderiv ℝ W A b)*L A-(L A)^2*W A := by
        apply integral_congr_ae
        filter_upwards [] with A
        ring
      _=_ := by rw [integral_sub hfirst hsecond,history_linear_stein]
  change _/relativeDensity n j β α V=_
  rw [hi]
  have hZ : relativeDensity n j β α V≠0:=(relativeDensity_pos n j β α V).ne'
  field_simp
  rfl

#print axioms contDiff_Z
#print axioms contDiff_historyCost_chart
#print axioms integral_historyCoordinateWeight
#print axioms history_slice_second_stein
#print axioms history_coordinate_ibp
#print axioms history_gaussian_residual

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
