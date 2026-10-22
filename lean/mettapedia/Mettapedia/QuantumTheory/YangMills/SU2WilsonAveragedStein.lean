/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarHistory
import Mettapedia.Analysis.CompactMeanContinuousRate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full Haar history slices and Gaussian integration by parts

The complete normalized Wilson history cost is C² along smooth rooted
curves, including fields whose averaged paths vanish. Differentiation of
the actual compact Haar normalizer supplies its first two derivatives.
All generated interactions and finite-parameter normalizers are retained.

The logarithmic Haar Jacobian and its first derivative vanish at radius pi.
Two integrations by parts therefore give an exact second Gaussian Stein
identity on full coordinate slices. The product-coordinate density has
exactly the existing history partition function on its original domain.
The Gaussian compensation changes the integrand representation only.

These are slice identities. A full-dimensional Stein representation needs
the corresponding disintegration and integrability arguments. Quantitative
bounds on the correction, spatial decay and positive susceptibility remain
additional analytic obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace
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


open Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockPilot
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
open Mettapedia.Analysis.CompactMeanContinuousRate
open scoped Quaternion

/-- The actual Haar normalizer is C² along any C² center curve, including its zeros. -/
lemma contDiff_Z_curve (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (fun t=>Z s (q t)) := by
  let f : ℝ → SU2 → ℝ:=fun t v=>Real.exp (s*pairing v (q t))
  let b : ℝ → SU2 → ℝ:=fun t v=>s*⟪quaternion v,deriv q t⟫_ℝ
  let c : ℝ → SU2 → ℝ:=fun t v=>s*⟪quaternion v,deriv (deriv q) t⟫_ℝ
  let f1 : ℝ → SU2 → ℝ:=fun t v=>f t v*b t v
  let f2 : ℝ → SU2 → ℝ:=fun t v=>f t v*(b t v^2+c t v)
  have hq1 : ContDiff ℝ 1 (deriv q):=hq.deriv'
  have h0 : Continuous f.uncurry := by
    dsimp [f,pairing]
    exact Real.continuous_exp.comp (continuous_const.mul
      ((continuous_quaternion.comp continuous_snd).inner (hq.continuous.comp continuous_fst)))
  have hb : Continuous b.uncurry := by
    dsimp [b]
    exact continuous_const.mul ((continuous_quaternion.comp continuous_snd).inner
      (hq1.continuous.comp continuous_fst))
  have hc : Continuous c.uncurry := by
    dsimp [c]
    exact continuous_const.mul ((continuous_quaternion.comp continuous_snd).inner
      ((hq1.continuous_deriv (by norm_num)).comp continuous_fst))
  have h1 : Continuous f1.uncurry:=h0.mul hb
  have h2 : Continuous f2.uncurry:=h0.mul ((hb.pow 2).add hc)
  have db (t : ℝ) (v : SU2) : HasDerivAt (fun r=>b r v) (c t v) t := by
    have hh:=((hasDerivAt_const t (quaternion v)).inner ℝ
      (hq1.differentiable (by norm_num) t).hasDerivAt).const_mul s
    simpa [b,c] using hh
  have df (t : ℝ) (v : SU2) : HasDerivAt (fun r=>f r v) (f1 t v) t := by
    have hh:=(((hasDerivAt_const t (quaternion v)).inner ℝ
      (hq.differentiable (by norm_num) t).hasDerivAt).const_mul s).exp
    simpa [f1,f,b,pairing] using hh
  have df1 (t : ℝ) (v : SU2) : HasDerivAt (fun r=>f1 r v) (f2 t v) t := by
    convert! (df t v).mul (db t v) using 1
    dsimp [f1,f2]
    ring
  let N : ℝ → ℝ:=fun t=>∫v : SU2,f1 t v
  let D : ℝ → ℝ:=fun t=>∫v : SU2,f2 t v
  have dZ (t : ℝ) : HasDerivAt (fun r=>Z s (q r)) (N t) t := by
    exact hasDerivAt_integral_of_continuous volume f f1 h0 h1 df t
  have dN (t : ℝ) : HasDerivAt N (D t) t :=
    hasDerivAt_integral_of_continuous volume f1 f2 h1 h2 df1 t
  have hD : Continuous D := by
    simpa only [D,Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=volume) (f:=f2) h2
        (s:=Set.univ) isCompact_univ)
  have hN : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun t=>(dN t).differentiableAt,by simpa only [funext (fun t=>(dN t).deriv)] using hD⟩
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun t=>(dZ t).differentiableAt,?_,?_⟩
  · intro he
    norm_num at he
  · simpa only [funext (fun t=>(dZ t).deriv)] using hN


open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedLaplace SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory

lemma contDiff_relativeKernelCost_curve (s : ℝ) (q : ℝ → ℍ) (v : ℝ → SU2)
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
    ((contDiff_Z_curve s q hq).log (fun t=>(Z_pos s (q t)).ne'))).add contDiff_const

lemma contDiff_jointCost_section_curve {n : ℕ} (β α : ℝ)
    (V : ℝ → Field n) (u : ℝ → RootConfig n)
    (hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
    (hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))) :
    ContDiff ℝ 2 (fun t=>jointCost β α (V t) (rootedSection n (V t) (u t))) := by
  apply ContDiff.add
  · exact contDiff_const.mul ((contDiff_action_components _ (contDiff_quaternion_section V u hV hu)).of_le
      (by simp))
  · apply ContDiff.sum
    intro l _
    exact contDiff_relativeKernelCost_curve (α*β) _ _
      ((contDiff_mean_section V u hV hu l).of_le (by simp)) ((hV l).of_le (by simp))

lemma contDiff_finest_rootMap_curve (n : ℕ) : ∀j (V : ℝ → Field n) (u : ℝ → NoiseConfig n j)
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
    let B (t : ℝ):=finestField n j (historyRootMap n j (V t) (fun i=>u t (.inl i)))
    let w (t : ℝ) (i : RootIndex (scaleIndex n (j+1))):=u t (.inr i)
    exact contDiff_quaternion_section B w (ih V _ hV (fun i=>hu (.inl i)))
      (fun i=>hu (.inr i)) e

/-- Global smoothness of the complete actual cost, with every normalized kernel retained. -/
lemma contDiff_historyCost_rootMap_curve (n : ℕ) (β α : ℝ) :
    ∀j (V : ℝ → Field n) (u : ℝ → NoiseConfig n j)
      (_hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
      (_hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))),
      ContDiff ℝ 2 (fun t=>historyCost n j β α (V t,historyRootMap n j (V t) (u t))) := by
  intro j
  induction j with
  | zero=>
    intro V u hV hu
    convert! contDiff_jointCost_section_curve β α V u hV hu using 1
    funext t
    exact historyCost_zero n β α (V t) _
  | succ j ih=>
    intro V u hV hu
    let B (t : ℝ):=finestField n j (historyRootMap n j (V t) (fun i=>u t (.inl i)))
    let w (t : ℝ) (i : RootIndex (scaleIndex n (j+1))):=u t (.inr i)
    have hB : ∀e,ContDiff ℝ ω (fun t=>quaternion (B t e)):=
      contDiff_finest_rootMap_curve n j V _ hV (fun i=>hu (.inl i))
    have hp:=ih V (fun t i=>u t (.inl i)) hV (fun i=>hu (.inl i))
    have hj:=contDiff_jointCost_section_curve β α B w hB (fun i=>hu (.inr i))
    have hbare : ContDiff ℝ 2 (fun t=>β*SU2WilsonAssembly.ScaleTwo.totalAction _ (B t)):=
      contDiff_const.mul ((contDiff_action_components B hB).of_le (by simp : (2:ℕ∞ω)≤ω))
    convert! (hj.add hp).sub hbare using 1
    funext t
    exact historyCost_succ n j β α (V t) _


lemma contDiff_historyCost_chart_line (n j : ℕ) (β α : ℝ) (V : Field n)
    (A B : HistoryTangent n j) :
    ContDiff ℝ 2 (fun t : ℝ=>historyCost n j β α (V,historyChart n j V (A+t • B))) := by
  apply contDiff_historyCost_rootMap_curve n β α j (fun _=>V)
    (fun t i=>expChart (A i+t • B i)) (fun _=>contDiff_const)
  intro i
  simp only [quaternion_expChart]
  exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp
    (by fun_prop : ContDiff ℝ ω (fun t : ℝ=>A i+t • B i))

/-- The complete actual coordinate density; the integration domain stays explicit. -/
def historyCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  Real.exp (-historyCost n j β α (V,historyChart n j V A))*productJacobian A

lemma integral_historyCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n) :
    (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α V A)=relativeDensity n j β α V := by
  rw [relativeDensity_eq_rootedHistoryIntegral]
  rw [SU2HaarLaplace.integral_chart _ (rootedHistoryWeight n j β α V).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with A
  simp only [historyCoordinateWeight,rootedHistoryWeight,rootedHistoryCost,historyChart,ContinuousMap.coe_mk,
    ContinuousMap.comp_apply,mul_comm]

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

#print axioms contDiff_Z_curve
#print axioms contDiff_historyCost_rootMap_curve
#print axioms integral_historyCoordinateWeight
#print axioms history_slice_second_stein

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
