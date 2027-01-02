/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedActionTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceVariance

/-!
# Wilson action and normalized kernel at a localized rooted center

The exact rooted chart fixes both ordered connectors. Its link chord is
at most the root sup displacement, and every path chord is at most twice
that displacement. For W=rootedChart(V,b), the background path alignment
is therefore at most 2*norm(b), for arbitrary retained V. If V has
plaquette chords at most theta, W has chords at most theta+4*norm(b).
These constants precede volume and all group fields.

The existing Wilson action and complete normalized kernel comparisons
then use one genuine fine-link first derivative. The relative reference
cost retains the original plaquette and path words, all normalizers and
the aligned vacuum. For beta>=1, 0<=alpha<=8, p,C>=0,
beta>=(32*C*p)^2 and norm(b)<=C*p/sqrt(beta), the absolute joint-cost
remainder is bounded by

  2^92*(1+C)*p/sqrt(beta) * sum_e beta*chord(U_e,W_e)^2.

The fluctuating field U ranges over the entire group. This includes the
unchanged kernel calibration alpha*beta=4*betaStart whenever the running
coupling lies between betaStart/2 and betaStart.

The actual sourced minimum of WilsonCurrentChartMargin pays these path
and plaquette premises at one explicit stronger threshold. That minimum
is chosen before U. Its law retains the specified first regular generated
prior, the next normalized kernel and Haar coordinates. The reference
index j is not a nonlinear integration depth. The comparison's Wilson
action term is the primitive Wilson action, not that generated prior.
No replacement of the current Hamiltonian by a Wilson action is made.

This is a pointwise exponent comparison. The generated-prior response,
Haar contacts, source-dependent minimum shift, normalized local partition
ratio, bad-region activities and full-Haar signed reserve remain separate
estimates. General generated-history center localization is not proved.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRootedCenterComparison
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer
open SU2WilsonAveragedCurvature WilsonActionTaylor WilsonConditionalSourceVariance
open WilsonCycleSecondResponse WilsonKernelCurvedComparison WilsonFlatKineticComparison WilsonConditionalKinetic SU2WilsonAveragedHaarQuadratic

lemma rooted_link_chord (n : ℕ) (V : Field n) (b c : Tangent n)
    (e : Link 4 (doubleIndex n)) :
    ‖quaternion (rootedChart n V b e)-quaternion (rootedChart n V c e)‖≤‖b-c‖ := by
  exact (rootedChart_chord_le n V b c e).trans
    (((rootCoordinateL n e).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_rootCoordinateL_le n e)))

lemma rooted_path_chord (n : ℕ) (V : Field n) (b c : Tangent n)
    (l : Link 4 n) (i : PathIndex) :
    ‖quaternion (path (rootedChart n V b) l i)-quaternion (path (rootedChart n V c) l i)‖≤2*‖b-c‖ := by
  simp only [path_eq_gaugeFix_pair,gaugeFix_rootedChart,quaternion_mul]
  let e : Link 4 (doubleIndex n):=(MaxwellAveragedBlock.cellPoint l.1 i,l.2)
  let f : Link 4 (doubleIndex n):=(MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2)
  have he : quaternion (rootedChart n V b e)*quaternion (rootedChart n V b f)-
      quaternion (rootedChart n V c e)*quaternion (rootedChart n V c f)=
      (quaternion (rootedChart n V b e)-quaternion (rootedChart n V c e))*quaternion (rootedChart n V b f)+
      quaternion (rootedChart n V c e)*(quaternion (rootedChart n V b f)-quaternion (rootedChart n V c f)):=by noncomm_ring
  change ‖quaternion (rootedChart n V b e)*quaternion (rootedChart n V b f)-
    quaternion (rootedChart n V c e)*quaternion (rootedChart n V c f)‖≤_
  rw [he]
  exact (norm_add_le _ _).trans (by
    simp only [norm_mul,norm_quaternion,mul_one,one_mul]
    linarith only [rooted_link_chord n V b c e,rooted_link_chord n V b c f])

lemma rooted_path_alignment (n : ℕ) (V : Field n) (b : Tangent n)
    (l : Link 4 n) (i : PathIndex) :
    ‖quaternion (path (rootedChart n V b) l i*(V l)⁻¹)-1‖≤2*‖b‖ := by
  rw [norm_relative_chord]
  simpa only [rootedChart_zero,path_referenceLift,sub_zero] using rooted_path_chord n V b 0 l i

lemma rooted_plaquette_regular (n : ℕ) (V : Field n) (b : Tangent n) {θ : ℝ}
    (hθ : 0≤θ) (hV : WilsonCovariantCommutator.Regular V θ)
    (p : Plaquette 4 (doubleIndex n)) :
    ‖quaternion (holonomy (fun i=>rootedChart n V b (linkAt p i)))-1‖≤θ+4*‖b‖ := by
  have hV' : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤θ:=fun q=>hV q.1 q.2.1.1 q.2.1.2
  have h0:=WilsonConditionalKinetic.fine_reference_chord V hθ hV' p
  have hδ:=(plaquette_chord_le n V b 0 p).trans (sum_le_sum (fun i _=>
    ((rootCoordinateL n (linkAt p i)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_rootCoordinateL_le n _))))
  simp only [rootedChart_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hδ
  let P : ℍ:=quaternion (holonomy (fun i=>rootedChart n V b (linkAt p i)))
  let Q : ℍ:=quaternion (holonomy (fun i=>referenceLift V (linkAt p i)))
  calc
    ‖P-1‖=‖(P-Q)+(Q-1)‖:=by congr 1;abel
    _≤‖P-Q‖+‖Q-1‖:=norm_add_le _ _
    _≤θ+4*‖b‖:=by
      change ‖P-Q‖≤4*‖b‖ at hδ
      change ‖Q-1‖≤θ at h0
      linarith only [hδ,h0]

/-- First response in the same actual fine-link directions for both terms. -/
def primitiveFirstResponse {n : ℕ} (β s : ℝ)
    (U W : Field (doubleIndex n)) (V : Field n) : ℝ :=
  β*(∑e,inner ℝ (relativeScore (U e) (W e)) (SU2WilsonAveragedDissipation.wilsonForce W e))+
    ∑l,cellFirstResponse s U W (V l) l

lemma hasDerivAt_primitiveFirstResponse {n : ℕ} (β α : ℝ)
    (U W : Field (doubleIndex n)) (V : Field n) :
    HasDerivAt (fun t=>jointCost β α V
      (leftVariation W (fun e=>relativeScore (U e) (W e)) t))
      (primitiveFirstResponse β (α*β) U W V) 0 := by
  have hpure (e : Link 4 (doubleIndex n)) :
      (relativeScore (U e) (W e)).im=relativeScore (U e) (W e):=by
    rw [←Quaternion.sub_re_self,relativeScore_re]
    simp
  have ha:=SU2WilsonAveragedDissipation.hasDerivAt_totalAction_exp_left W
    (fun e=>vectorL (relativeScore (U e) (W e)))
  simp only [imaginary_vectorL,hpure] at ha
  have hk:=HasDerivAt.fun_sum (u:=univ) (fun l _=>hasDerivAt_cellFirstResponse (α*β) U W (V l) l)
  exact (ha.const_mul β).add hk

/-- Relative path and plaquette words retain their original order and vacuum. -/
def relativePrimitiveCost {n : ℕ} (β s : ℝ)
    (U W : Field (doubleIndex n)) : ℝ :=
  β*(∑p : Plaquette 4 (doubleIndex n),potential
    (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹))+
    ∑l : Link 4 n,(relativeKernelCost s
      (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1-relativeKernelCost s 1 1)

theorem primitive_comparison {n : ℕ} {β α θ : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (hθ : 0≤θ) (U : Field (doubleIndex n)) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V θ) (b : Tangent n) (hb : ‖b‖≤1/32) :
    |jointCost β α V U-jointCost β α V (rootedChart n V b)-
      primitiveFirstResponse β (α*β) U (rootedChart n V b) V-
      relativePrimitiveCost β (α*β) U (rootedChart n V b)|≤
      (12*β*(θ+4*‖b‖)+(2:ℝ)^88*(α*β+1)*‖b‖)*
        (∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (rootedChart n V b e)‖^2) := by
  let W:=rootedChart n V b
  let A:=SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) W-
    (∑e,inner ℝ (relativeScore (U e) (W e)) (SU2WilsonAveragedDissipation.wilsonForce W e))-
    ∑p : Plaquette 4 (doubleIndex n),potential
      (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹)
  let K:=∑l : Link 4 n,(relativeKernelCost (α*β) (mean U l) (V l)-
    relativeKernelCost (α*β) (mean W l) (V l)-cellFirstResponse (α*β) U W (V l) l-
    relativeKernelCost (α*β) (average (fun i=>quaternion (path U l i*(path W l i)⁻¹))) 1+
    relativeKernelCost (α*β) 1 1)
  have hA:=action_curved_comparison U W (fun p=>rooted_plaquette_regular n V b hθ hV p)
  have hK:=lattice_curved_comparison (mul_nonneg hα hβ)
    (show 2*‖b‖≤(1/16:ℝ) by linarith only [hb]) U W V
    (fun l i=>rooted_path_alignment n V b l i)
  have he : jointCost β α V U-jointCost β α V W-
      primitiveFirstResponse β (α*β) U W V-relativePrimitiveCost β (α*β) U W=β*A+K:=by
    simp only [jointCost,primitiveFirstResponse,relativePrimitiveCost,A,K,sum_sub_distrib,sum_add_distrib]
    ring
  change |jointCost β α V U-jointCost β α V W-
    primitiveFirstResponse β (α*β) U W V-relativePrimitiveCost β (α*β) U W|≤_
  rw [he]
  have hBA : |β*A|≤β*(12*(θ+4*‖b‖)*(∑e,‖quaternion (U e)-quaternion (W e)‖^2)):=by
    rw [abs_mul,abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hA hβ
  exact ((abs_add_le _ _).trans (add_le_add hBA hK)).trans_eq (by ring)


/-- The relative comparison is thermally small in one volume-independent threshold. -/
theorem primitive_thermal_comparison {n : ℕ} {β α p C : ℝ}
    (hβ : 1≤β) (hα0 : 0≤α) (hα8 : α≤8) (hp : 0≤p) (hC : 0≤C)
    (hlarge : (32*C*p)^2≤β) (U : Field (doubleIndex n)) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p/Real.sqrt β))
    (b : Tangent n) (hb : ‖b‖≤C*(p/Real.sqrt β)) :
    |jointCost β α V U-jointCost β α V (rootedChart n V b)-
      primitiveFirstResponse β (α*β) U (rootedChart n V b) V-
      relativePrimitiveCost β (α*β) U (rootedChart n V b)|≤
      ((2:ℝ)^92*(1+C)*p/Real.sqrt β)*
        (∑e : Link 4 (doubleIndex n),β*‖quaternion (U e)-quaternion (rootedChart n V b e)‖^2) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hr : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ0
  have hθ : 0≤p/Real.sqrt β:=div_nonneg hp hr.le
  have h32 : 32*C*p≤Real.sqrt β:=(sq_le_sq₀ (by positivity) hr.le).mp
    (by rw [Real.sq_sqrt hβ0.le];exact hlarge)
  have hb32 : ‖b‖≤(1/32:ℝ):=hb.trans (by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    linarith only [h32])
  have hh:=primitive_comparison hβ0.le hα0 hθ U V hV b hb32
  apply hh.trans
  have hcoef : 12*β*(p/Real.sqrt β+4*‖b‖)+(2:ℝ)^88*(α*β+1)*‖b‖≤
      (2:ℝ)^92*(1+C)*(p/Real.sqrt β)*β:=by
    have hs : α*β+1≤9*β:=by nlinarith only [hα8,hβ]
    have hs0 : 0≤α*β+1:=by positivity
    have ha:=mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2^88)
    have hk:=mul_le_mul ha hb (norm_nonneg _) (by positivity : 0≤(2:ℝ)^88*(9*β))
    have hb' : 12*β*(p/Real.sqrt β+4*‖b‖)≤12*β*(p/Real.sqrt β+4*(C*(p/Real.sqrt β))):=by
      nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0≤48*β)]
    have hpos : 0≤β*(p/Real.sqrt β):=mul_nonneg hβ0.le hθ
    have hcpos := mul_nonneg hC hpos
    nlinarith only [hk,hb',hpos,hcpos]
  have hm:=mul_le_mul_of_nonneg_right hcoef
    (sum_nonneg (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>sq_nonneg ‖quaternion (U e)-quaternion (rootedChart n V b e)‖))
  exact hm.trans_eq (by rw [←mul_sum];ring)

open WilsonCurrentChartMargin WilsonRegularCovariance

def currentCenterThreshold (p : ℝ) : ℝ :=
  max (couplingThreshold p) ((32*sourceCenterConstant*p)^2)

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma currentCenterThreshold_pos (p : ℝ) : 0<currentCenterThreshold p:=
  (couplingThreshold_pos p).trans_le (le_max_left _ _)

/-- The actual sourced current center pays the path-alignment premise.
The prior is the first regular generated Wilson integral, as in the
existing current-center theorem; its full-Haar extension is not assumed. -/
theorem exists_current_center_comparison {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t)
    (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : currentCenterThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃b : Tangent n, ‖b‖≤sourceCenterConstant*(p/Real.sqrt R.β) ∧
      ‖b‖≤enclosingRadius/4 ∧ ‖b‖≤1/32 ∧
      IsMinOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius) b ∧
      fderiv ℝ (currentSource R hn (α*R.β) V j T t) b=0 ∧
      (∀l i,‖quaternion (path (rootedChart n V b) l i*(V l)⁻¹)-1‖≤
        2*sourceCenterConstant*(p/Real.sqrt R.β)) ∧
      (∀q : Plaquette 4 (doubleIndex n),
        ‖quaternion (holonomy (fun i=>rootedChart n V b (linkAt q i)))-1‖≤
          (1+4*sourceCenterConstant)*(p/Real.sqrt R.β)) ∧
      (∀U : Field (doubleIndex n),
        |jointCost R.β α V U-jointCost R.β α V (rootedChart n V b)-
          primitiveFirstResponse R.β (α*R.β) U (rootedChart n V b) V-
          relativePrimitiveCost R.β (α*R.β) U (rootedChart n V b)|≤
          ((2:ℝ)^92*(1+sourceCenterConstant)*p/Real.sqrt R.β)*
            (∑e : Link 4 (doubleIndex n),R.β*‖quaternion (U e)-quaternion (rootedChart n V b e)‖^2)) := by
  have hbaseβ : couplingThreshold p≤R.β:=(le_max_left _ _).trans hβ
  obtain ⟨b,hb,hmargin,hmin,hstat⟩:=exists_source_center hp ht0 ht R hn hα4 hα8 V hbase
    hparam hreg hbaseβ hcutoff hradius hbext j T
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hr : 0<Real.sqrt R.β:=Real.sqrt_pos.mpr hβ0
  have h32 : 32*sourceCenterConstant*p≤Real.sqrt R.β:=
    (sq_le_sq₀ (by positivity [sourceCenterConstant_pos]) hr.le).mp
      (by rw [Real.sq_sqrt hβ0.le];exact (le_max_right _ _).trans hβ)
  have hb32 : ‖b‖≤(1/32:ℝ):=hb.trans (by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    linarith only [h32])
  refine ⟨b,hb,hmargin,hb32,hmin,hstat,?_,?_,?_⟩
  · intro l i
    exact (rooted_path_alignment n V b l i).trans (by linarith only [hb])
  · intro q
    exact (rooted_plaquette_regular n V b (div_nonneg hp hr.le) hreg q).trans
      (by nlinarith only [hb])
  · intro U
    exact primitive_thermal_comparison (by linarith [R.coupling])
      (by linarith only [hα4]) hα8 hp sourceCenterConstant_pos.le
      ((le_max_right _ _).trans hβ) U V hreg b hb

end Mettapedia.QuantumTheory.YangMills.WilsonRootedCenterComparison
