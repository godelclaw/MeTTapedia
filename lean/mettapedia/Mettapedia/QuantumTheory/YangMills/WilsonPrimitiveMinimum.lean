/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRelativeCoercivity

/-!
# A genuine global minimum of the primitive conditional Wilson cost

The group cost retains the original normalized sixteen-path kernel. Its
rooted chart is exactly the existing Hamiltonian minus the logarithmic Haar
Jacobian. The separable Jacobian has weighted Hessian at most 64*exp(2)
times weighted squared mass. Under the stated retained-field regularity
and thermalThreshold hypotheses, beta>=256*exp(2)/centerGap ensures that
subtracting it leaves weighted Hessian at least beta*centerGap/4 on the fixed
chart.
The reference force is unchanged. Every chart minimum is therefore within
Cstar*p/sqrt(beta), where Cstar=2*WilsonConditionalCenter.centerConstant.
All constants precede volume and retained fields.

The explicit primitiveCenterThreshold locates an interior minimum of this
actual group cost. A local logarithmic-coordinate argument transfers its
minimum to the product group. The actual relative left-link first response
then vanishes; stationarity of a Hamiltonian with a Haar Jacobian is never
substituted for group-cost stationarity.

At globalMinimumThreshold(p), for p>=0 and 4<=alpha<=8, every retained
field with plaquette chords at most p/sqrt(beta) has a center chosen before
all fine group fields U, satisfying

  cost(V,U)-cost(V,W) >= beta*2^(-22)*sum_e chord(gaugeFix(U)_e,W_e)^2.

There is no chart restriction on U. This is a true global minimum of the
primitive conditional cost, unique after the fixed internal gauge reduction.
On the rooted product group the cost increment lies between
`beta * 2^(-21)` and `28 * beta` times the sum of the centered link potentials.
All original normalizers and flat retained holonomies remain. In the frozen
coupling window alpha=4*betaStart/beta lies in [4,8].

This does not replace the actual generated prior by a Wilson action.
Generated-law minimum shifts, normalized local/reference partition ratios,
physical cutoff margins, connected bad-field activities and the signed
integrated reserve remain separate obligations. In particular, the root
coordinate bound does not assert a half-cutoff bound on the center's
physical plaquette curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset Set Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonPrimitiveMinimum
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedRooted SU2WilsonAveragedClassical SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock SU2WilsonAveragedSmallFieldHessian WilsonConditionalCenter WilsonConditionalKinetic
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave

section Separable
variable {ι : Type*} [Fintype ι]

private def haarSum (B : ι→Vector) : ℝ:=∑i,haarPotential (B i)

private lemma haarSum_smooth (B : ι→Vector) (hB : ∀i,‖B i‖<Real.pi) :
    ContDiffAt ℝ 2 (haarSum (ι:=ι)) B := by
  apply ContDiffAt.sum
  intro i _
  exact ContDiffAt.comp (g:=haarPotential) (f:=fun B : ι→Vector=>B i) B
    ((contDiffAt_haarPotential (hB i)).of_le (by norm_num : (2:ℕ∞ω)≤ω))
    (show ContDiffAt ℝ 2 (fun B : ι→Vector=>B i) B from
      (ContinuousLinearMap.proj i : (ι→Vector)→L[ℝ] Vector).contDiff.contDiffAt)

private lemma haarSum_hessian (B A C : ι→Vector) (hB : ∀i,‖B i‖<Real.pi) :
    fderiv ℝ (fderiv ℝ (haarSum (ι:=ι))) B A C=
      ∑i,fderiv ℝ (fderiv ℝ haarPotential) (B i) (A i) (C i) := by
  have hf (i : ι) : ContDiffAt ℝ 2 (fun B : ι→Vector=>haarPotential (B i)) B :=
    ContDiffAt.comp (g:=haarPotential) (f:=fun B : ι→Vector=>B i) B
      ((contDiffAt_haarPotential (hB i)).of_le (by norm_num : (2:ℕ∞ω)≤ω))
      (show ContDiffAt ℝ 2 (fun B : ι→Vector=>B i) B from
      (ContinuousLinearMap.proj i : (ι→Vector)→L[ℝ] Vector).contDiff.contDiffAt)
  have he : fderiv ℝ (fderiv ℝ (haarSum (ι:=ι))) B A C=
      ∑i,fderiv ℝ (fderiv ℝ (fun B : ι→Vector=>haarPotential (B i))) B A C:=by
    have hh:=iteratedFDeriv_fun_sum_apply (fun i (_ : i∈(univ : Finset ι))=>hf i)
    have hh' :=congrArg (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ι→Vector) ℝ=>H ![A,C]) hh
    change fderiv ℝ (fderiv ℝ (fun z : ι→Vector=>∑i,haarPotential (z i))) B A C=_
    simpa only [iteratedFDeriv_two_apply,_root_.sum_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hh'
  rw [he]
  apply sum_congr rfl
  intro i _
  have hp : ContDiffOn ℝ 2 haarPotential (Metric.ball 0 Real.pi):=by
    intro x hx
    exact ((contDiffAt_haarPotential (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).of_le
      (by norm_num : (2:ℕ∞ω)≤ω)).contDiffWithinAt
  have hx : (ContinuousLinearMap.proj i : (ι→Vector)→L[ℝ] Vector) B∈Metric.ball 0 Real.pi:=by
    simpa only [ContinuousLinearMap.proj_apply,Metric.mem_ball,dist_zero_right] using hB i
  exact hessian_comp_linear_apply_on_open haarPotential
    (ContinuousLinearMap.proj i : (ι→Vector)→L[ℝ] Vector) Metric.isOpen_ball hp B A C hx

private lemma haarSum_weighted_hessian (B A : ι→Vector) (hB : ∀i,‖B i‖≤1) (s : ι→ℝ) :
    fderiv ℝ (fderiv ℝ (haarSum (ι:=ι))) B A (scale (fun i=>(s i)^2) A)≤
      (64*Real.exp 2)*mass (scale s A) := by
  rw [haarSum_hessian B A _ (fun i=>(hB i).trans_lt (by linarith only [Real.two_le_pi]))]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hb:=haarPotential_ray_second_bound (hB i) (A i)
  rw [deriv2_ray_at ((contDiffAt_haarPotential ((hB i).trans_lt (by linarith only [Real.two_le_pi]))).of_le
    (by norm_num : (2:ℕ∞ω)≤ω)) (A i)] at hb
  have hh:=mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hb) (sq_nonneg (s i))
  simpa only [scale,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_assoc,mul_left_comm,mul_comm] using hh

private lemma haarSum_first_zero : fderiv ℝ (haarSum (ι:=ι)) 0=0 := by
  have hmin : IsLocalMin (haarSum (ι:=ι)) 0:=by
    filter_upwards [Metric.ball_mem_nhds (0 : ι→Vector) Real.pi_pos] with B hB
    apply sum_le_sum
    intro i _
    exact haarPotential_minimum ((norm_le_pi_norm B i).trans_lt
      (by simpa only [Metric.mem_ball,dist_zero_right] using hB))
  exact hmin.fderiv_eq_zero
end Separable

def groupCost (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) : ℝ :=
  hamiltonian n β α V B-haarSum B

lemma groupCost_eq (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) :
    groupCost n β α V B=jointCost β α V (rootedChart n V B) := by
  unfold groupCost hamiltonian fixedLogHamiltonian haarSum
  change fixedChartCost n 0 β α V B+haarSum B-haarSum B=_
  rw [add_sub_cancel_right]
  unfold fixedChartCost
  rw [SU2WilsonAveragedLaplace.historyCost_zero]
  rfl

lemma contDiffAt_groupCost (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (groupCost n β α V) B := by
  have hH:=contDiffAt_hamiltonian n β α V B hr hrsmall hB
  have hJ:=haarSum_smooth B (fun i=>(hB i).trans_lt (hrsmall.trans_lt
    (by linarith only [Real.two_le_pi] : (1/66:ℝ)<Real.pi)))
  exact hH.sub hJ

lemma groupCost_weighted_hessian (n : ℕ) {β α p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (hpay : 4*(64*Real.exp 2)/centerGap≤β)
    (V : Field n) (B A : Tangent n) (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (weight n o) A)≤
      fderiv ℝ (fderiv ℝ (groupCost n β α V)) B A
        (scale (fun i=>(weight n o i)^2) A) := by
  let C:=scale (fun i=>(weight n o i)^2) A
  have hH:=contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB
  have hJ:=haarSum_smooth B (fun i=>(hB i).trans_lt ((min_le_left _ _).trans_lt
    (by linarith only [Real.two_le_pi] : (1/66:ℝ)<Real.pi)))
  have he : fderiv ℝ (fderiv ℝ (groupCost n β α V)) B A C=
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A C-
        fderiv ℝ (fderiv ℝ (haarSum (ι:=RootIndex n))) B A C:=by
    have hh:=iteratedFDeriv_sub_apply hH hJ
    have hh':=congrArg (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2=>Tangent n) ℝ=>H ![A,C]) hh
    have heq : groupCost n β α V = hamiltonian n β α V - haarSum := rfl
    rw [heq]
    simpa only [iteratedFDeriv_two_apply,_root_.sub_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hh'
  have hgap:=hamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge V B A hB hV o
  have hj:=haarSum_weighted_hessian B A (fun i=>(hB i).trans ((min_le_left _ _).trans (by norm_num)))
    (weight n o)
  have hb:=(div_le_iff₀ centerGap_pos).mp hpay
  have hm:=mul_le_mul_of_nonneg_right hb (show 0≤mass (scale (weight n o) A) from sum_nonneg (fun _ _=>sq_nonneg _))
  change _≤fderiv ℝ (fderiv ℝ (groupCost n β α V)) B A C
  rw [he]
  nlinarith only [hgap,hj,hm]

lemma groupCost_force_bound (n : ℕ) {β α θ : ℝ}
    (hβ : 0≤β) (hα : 0≤α) (hθ : 0≤θ) (V : Field n)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤θ)
    (A : Tangent n) :
    |fderiv ℝ (groupCost n β α V) 0 A|≤18*β*θ*(∑i,‖A i‖) := by
  have hH:=contDiffAt_hamiltonian n β α V 0 (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)≤1/66) (by simp)
  have hJ:=haarSum_smooth (0 : Tangent n) (by simpa using fun _ : RootIndex n=>Real.pi_pos)
  change |fderiv ℝ (hamiltonian n β α V-haarSum) 0 A|≤_
  rw [fderiv_sub (hH.differentiableAt (by norm_num)) (hJ.differentiableAt (by norm_num)),
    haarSum_first_zero,sub_zero]
  exact logHamiltonian_force_bound n hβ hα hθ V hV A

def primitiveCenterConstant : ℝ:=2*centerConstant
lemma primitiveCenterConstant_pos : 0<primitiveCenterConstant:=mul_pos (by norm_num) centerConstant_pos

theorem groupCost_chart_minimum_bound (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (hpay : 4*(64*Real.exp 2)/centerGap≤β) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β)
    (B : Tangent n) (hB : B ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (groupCost n β α V) (Metric.closedBall 0 calibratedRadius) B)
    (o : RootIndex n) : ‖B o‖ ≤ primitiveCenterConstant * (p / Real.sqrt β) := by
  have hβ0 : 0 < β := by linarith
  have hθ : 0 ≤ p / Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hBB (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius :=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB)
  have htB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : RootIndex n) :
      ‖(t • B) i‖ ≤ calibratedRadius := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hBB i)
  have hw (i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hw1 (i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hgrad := weighted_gradient_lower (groupCost n β α V) (weight n o) B
    (fun t ht => contDiffAt_groupCost n β α V (t • B) calibratedRadius_pos.le
      (min_le_left _ _) (htB t ht))
    (fun t ht => groupCost_weighted_hessian n hα4 hα8 hp hβ hlarge hpay V (t • B) B
      (htB t ht) hV o)
  have hforce : |fderiv ℝ (groupCost n β α V) 0
      (scale (fun i => (weight n o i) ^ 2) B)| ≤
      (18 * β * (p / Real.sqrt β)) * ∑ i, (weight n o i) ^ 2 * ‖B i‖ := by
    have h := groupCost_force_bound n (α := α) hβ0.le (by linarith) hθ V hV
      (scale (fun i => (weight n o i) ^ 2) B)
    simpa only [scale, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (weight n o _))] using h
  have hstat := weighted_stationary_of_isMinOn_closedBall (groupCost n β α V)
    (weight n o) B calibratedRadius_pos.le hw hw1 hB hmin
    ((contDiffAt_groupCost n β α V B calibratedRadius_pos.le (min_le_left _ _) hBB).differentiableAt (by norm_num))
  have hmass := mass_le_of_weighted_stationary (groupCost n β α V) (weight n o) B
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) hw hgrad hforce hstat
  have hsingle : ‖B o‖ ^ 2 ≤ mass (scale (weight n o) B) := by
    have h := single_le_sum (fun i (_ : i ∈ (univ : Finset (RootIndex n))) =>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass, scale, weight, dist_self, mul_zero, Real.exp_zero, one_smul] using h
  have hlo := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (β * centerGap / 4))
  have hhi := mul_le_mul_of_nonneg_left (centerWeight_mass_le n o)
    (sq_nonneg (18 * β * (p / Real.sqrt β)))
  have hboth : (β * centerGap / 4) ^ 2 * ‖B o‖ ^ 2 ≤
      (18 * β * (p / Real.sqrt β)) ^ 2 * centerWeightMass := hlo.trans (hmass.trans hhi)
  have hcancel : centerGap ^ 2 * ‖B o‖ ^ 2 ≤
      (72 * (p / Real.sqrt β)) ^ 2 * centerWeightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hboth]
  have hC : (centerGap * (primitiveCenterConstant * (p / Real.sqrt β))) ^ 2 =
      (72 * (p / Real.sqrt β)) ^ 2 * centerWeightMass := by
    unfold primitiveCenterConstant centerConstant
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt centerWeightMass_pos.le]
    ring
  have hh : (centerGap * ‖B o‖) ^ 2 ≤
      (centerGap * (primitiveCenterConstant * (p / Real.sqrt β))) ^ 2 := by
    rw [hC, mul_pow]
    exact hcancel
  have hh' := (sq_le_sq₀ (mul_nonneg centerGap_pos.le (norm_nonneg _))
    (mul_nonneg centerGap_pos.le (mul_nonneg primitiveCenterConstant_pos.le hθ))).mp hh
  exact (mul_le_mul_iff_right₀ centerGap_pos).mp hh'

def primitiveCenterThreshold (p : ℝ) : ℝ:=max 1
  (max (thermalThreshold 4 p) (max (4*(64*Real.exp 2)/centerGap)
    ((2*primitiveCenterConstant*p/calibratedRadius)^2)))

lemma primitiveCenterThreshold_margin {p β : ℝ} (hp : 0≤p)
    (hβ : primitiveCenterThreshold p≤β) :
    primitiveCenterConstant*(p/Real.sqrt β)≤calibratedRadius/2 := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0<β:=by linarith only [hβ1]
  have hCpos:=primitiveCenterConstant_pos
  have hrpos:=calibratedRadius_pos
  have hs : (2*primitiveCenterConstant*p/calibratedRadius)^2≤β:=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hroot : 2*primitiveCenterConstant*p/calibratedRadius≤Real.sqrt β:=
    (Real.le_sqrt (by positivity) hβ0.le).mpr hs
  have hh:=(div_le_iff₀ calibratedRadius_pos).mp hroot
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _=(2*primitiveCenterConstant*p)/Real.sqrt β:=by ring
    _≤calibratedRadius:=(div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr (by nlinarith only [hh])

lemma exists_chart_center (p : ℝ) (hp : 0≤p) {β α : ℝ}
    (hβ : primitiveCenterThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Field n)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) :
    ∃b : Tangent n,
      (∀i,‖b i‖≤primitiveCenterConstant*(p/Real.sqrt β)) ∧
      ‖b‖<calibratedRadius ∧
      fderiv ℝ (groupCost n β α V) b=0 ∧
      IsMinOn (groupCost n β α V) (Metric.closedBall 0 calibratedRadius) b := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hlarge : thermalThreshold 4 p≤β:=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hpay : 4*(64*Real.exp 2)/centerGap≤β:=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hc : ContinuousOn (groupCost n β α V) (Metric.closedBall 0 calibratedRadius):=by
    intro B hB
    exact (contDiffAt_groupCost n β α V B calibratedRadius_pos.le (min_le_left _ _) (fun i=>(norm_le_pi_norm B i).trans
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB))).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hmin⟩:=(isCompact_closedBall (0 : Tangent n) calibratedRadius).exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using calibratedRadius_pos.le⟩ hc
  have hbound (i : RootIndex n):=groupCost_chart_minimum_bound n hα4 hα8 hp hβ1 hlarge hpay V hV b hb hmin i
  have hb2 : ‖b‖≤calibratedRadius/2:=
    (pi_norm_le_iff_of_nonneg (by positivity [calibratedRadius_pos] : (0:ℝ)≤calibratedRadius/2)).mpr
      (fun i=>(hbound i).trans (primitiveCenterThreshold_margin hp hβ))
  have hbin : ‖b‖<calibratedRadius:=hb2.trans_lt (by linarith only [calibratedRadius_pos])
  have hnhds : Metric.closedBall (0 : Tangent n) calibratedRadius∈𝓝 b:=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hbin))
      Metric.ball_subset_closedBall
  exact ⟨b,hbound,hbin,(hmin.isLocalMin hnhds).fderiv_eq_zero,hmin⟩

private lemma chart_minimum_is_group_local (n : ℕ) (F : RootConfig n→ℝ)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (b : Tangent n) (hb : ‖b‖<r)
    (hmin : IsMinOn (fun B : Tangent n=>F (fun i=>expChart (B i))) (Metric.closedBall 0 r) b) :
    IsLocalMin F (fun i=>expChart (b i)) := by
  have hw (i : RootIndex n) : Real.arccos (Thermal.scalar (expChart (b i)))<r:=by
    rw [scalar_expChart,Real.arccos_cos (norm_nonneg _)
      (((norm_le_pi_norm b i).trans_lt hb).trans hrπ).le]
    exact (norm_le_pi_norm b i).trans_lt hb
  have hn : ∀ᶠu : RootConfig n in 𝓝 (fun i=>expChart (b i)),
      ∀i,Real.arccos (Thermal.scalar (u i))<r:=by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun u : RootConfig n=>Real.arccos (Thermal.scalar (u i))):=by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (hw i)
  filter_upwards [hn] with u hu
  let B : Tangent n:=fun i=>logChart (u i)
  have hB : B∈Metric.closedBall 0 r:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hr.le).mpr (fun i=>(norm_logChart_le (u i)).trans (hu i).le)
  have he : (fun i=>expChart (B i))=u:=by
    funext i
    exact expChart_logChart (u i) (Real.arccos_lt_pi.mp ((hu i).trans hrπ))
  have hh:=hmin hB
  change F (fun i=>expChart (b i))≤F (fun i=>expChart (B i)) at hh
  rw [he] at hh
  exact hh

open WilsonFlatKineticComparison WilsonActionTaylor SU2WilsonAveragedHaarFrames

private def relativeRootCurve {n : ℕ} (u w : RootConfig n) (t : ℝ) : RootConfig n:=
  fun i=>expChart (t • vectorL (relativeScore (u i) (w i)))*w i

private lemma relativeScore_mul_right (u w r : SU2) : relativeScore (u*r) (w*r)=relativeScore u w := by
  unfold relativeScore
  have he : (u*r)*(w*r)⁻¹=u*w⁻¹:=by group
  rw [he]

private lemma rooted_relative_variation (n : ℕ) (V : Field n) (u w : RootConfig n) (t : ℝ) :
    leftVariation (rootedSection n V w)
      (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)) t=
        rootedSection n V (relativeRootCurve u w t) := by
  funext e
  simp only [leftVariation,rootedSection_eq_extendNoise,Pi.mul_apply]
  obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases x with (i|i)|j
  all_goals simp only [extendNoise_index]
  · simp only [relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,map_zero]
    simp
  · rw [relativeScore_mul_right]
    simp only [relativeRootCurve,mul_assoc]
  · split_ifs
    · simp only [relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,map_zero]
      simp
    · rw [relativeScore_mul_right]
      simp only [relativeRootCurve,mul_assoc]

lemma firstResponse_zero_of_chart_minimum (n : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (b : Tangent n) (hb : ‖b‖<r)
    (hmin : IsMinOn (groupCost n β α V) (Metric.closedBall 0 r) b)
    (u : RootConfig n) :
    WilsonRootedCenterComparison.primitiveFirstResponse β (α*β)
      (rootedSection n V u) (rootedChart n V b) V=0 := by
  let w : RootConfig n:=fun i=>expChart (b i)
  let F : RootConfig n→ℝ:=fun v=>jointCost β α V (rootedSection n V v)
  have hm : IsMinOn (fun B : Tangent n=>F (fun i=>expChart (B i))) (Metric.closedBall 0 r) b:=by
    intro B hB
    change jointCost β α V (rootedChart n V b)≤jointCost β α V (rootedChart n V B)
    rw [←groupCost_eq,←groupCost_eq]
    exact hmin hB
  have hlocal:=chart_minimum_is_group_local n F hr hrπ b hb hm
  have hc : ContinuousAt (relativeRootCurve u w) 0:=by
    apply Continuous.continuousAt
    apply continuous_pi
    intro i
    exact ((continuous_expChart.comp (continuous_id.smul continuous_const)).mul continuous_const)
  have hz : relativeRootCurve u w 0=w:=by funext i;simp [relativeRootCurve]
  change IsLocalMin F w at hlocal
  rw [←hz] at hlocal
  have hl:=hlocal.comp_continuous hc
  change IsLocalMin (fun t=>F (relativeRootCurve u w t)) 0 at hl
  have he : (fun t=>F (relativeRootCurve u w t))=
      fun t=>jointCost β α V (leftVariation (rootedChart n V b)
        (fun e=>relativeScore (rootedSection n V u e) (rootedChart n V b e)) t):=by
    funext t
    change jointCost β α V (rootedSection n V (relativeRootCurve u w t))=_
    rw [←rooted_relative_variation]
    rfl
  rw [he] at hl
  exact hl.hasDerivAt_eq_zero
    (WilsonRootedCenterComparison.hasDerivAt_primitiveFirstResponse β α
      (rootedSection n V u) (rootedChart n V b) V)

def globalMinimumThreshold (p : ℝ) : ℝ:=max (primitiveCenterThreshold p)
  (((2:ℝ)^115*(1+primitiveCenterConstant)*p)^2)

lemma globalMinimumThreshold_ge_one (p : ℝ) : 1≤globalMinimumThreshold p :=
  (le_max_left 1 _).trans (le_max_left _ _)

section CenteredCost

open SU2WilsonAveragedCurvature (PathIndex average norm_average_le_one sum_linkAt_total)
open SU2WilsonAveragedFiniteEnergy (norm_holonomy_difference_le norm_quaternion_mul_difference_le)
open SU2WilsonAveragedKernel (pairing)
open SU2WilsonAveragedHessian (radialZ hasDerivAt_log_radialZ)
open SU2WilsonAveragedNormalizer (radialRemainder relativeKernelCost_eq)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open WilsonKernelCompletion (quaternion_chord_sq)
open WilsonRootedCenterComparison (primitive_thermal_comparison relativePrimitiveCost)

private lemma kernelCost_average_le {s : ℝ} (hs : 0 ≤ s) (P : PathIndex → SU2) :
    relativeKernelCost s (average (fun i => quaternion (P i))) 1 ≤
      (s / 16) * ∑ i, potential (P i) := by
  let q := average (fun i => quaternion (P i))
  have hq : ‖q‖ ≤ 1 := norm_average_le_one _ (fun _ => (norm_quaternion _).le)
  have hd (r : ℝ) := hasDerivAt_log_radialZ s r
  have hm : MonotoneOn (fun r => Real.log (radialZ s r)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)).continuousOn
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [(hd r).deriv]
    exact mul_nonneg hs (radialMean_nonneg hs (interior_subset hr).1)
  have hz := hm ⟨norm_nonneg q, hq⟩ (by simp) hq
  have hgap : 1 - pairing 1 q = (1 / 16 : ℝ) * ∑ i, potential (P i) := by
    simp only [q, average, pairing, inner_smul_right, inner_sum]
    change 1 - (1 / 16 : ℝ) * (∑ i, pairing 1 (quaternion (P i))) = _
    simp only [pairing_quaternion, inv_one, mul_one, sum_sub_distrib, sum_const,
      card_univ, PathIndex, MaxwellAveragedBlock.Cell, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  change relativeKernelCost s q 1 ≤ _
  rw [relativeKernelCost_eq, radialRemainder, show (s / 16) * (∑ i, potential (P i)) =
    s * (1 - pairing 1 q) by rw [hgap]; ring]
  linarith only [hz]

private lemma relative_cost_upper (n : ℕ) (V : Field n) (u w : RootConfig n)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hα8 : α ≤ 8) :
    relativePrimitiveCost β (α * β) (rootedSection n V u) (rootedSection n V w) ≤
      13 * β * ∑ e : Link 4 (doubleIndex n),
        ‖quaternion (rootedSection n V u e) - quaternion (rootedSection n V w e)‖ ^ 2 := by
  let U := rootedSection n V u
  let W := rootedSection n V w
  let a (e : Link 4 (doubleIndex n)) := ‖quaternion (U e) - quaternion (W e)‖
  have hplaquette (p : Plaquette 4 (doubleIndex n)) :
      potential (holonomy (fun i => U (linkAt p i)) *
        (holonomy (fun i => W (linkAt p i)))⁻¹) ≤ 2 * ∑ i : Fin 4, a (linkAt p i) ^ 2 := by
    have h := norm_holonomy_difference_le (fun i => U (linkAt p i)) (fun i => W (linkAt p i))
    change _ ≤ ∑ i : Fin 4, a (linkAt p i) at h
    have hsq := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ => norm_nonneg _))).mpr h
    rw [quaternion_chord_sq] at hsq
    have hc := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 4 => a (linkAt p i))
    norm_num only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at hc
    linarith only [hsq, hc]
  have hP := sum_le_sum (s := univ) (fun p _ => hplaquette p)
  rw [← mul_sum, sum_linkAt_total (fun e => a e ^ 2)] at hP
  have hU : gaugeFix U = U := SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
  have hW : gaugeFix W = W := SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
  have hpath (l : Link 4 n) (i : PathIndex) :
      potential (path U l i * (path W l i)⁻¹) ≤
        a (MaxwellAveragedBlock.cellPoint l.1 i, l.2) ^ 2 +
        a (MaxwellAveragedBlock.cellPoint l.1 i + step l.2, l.2) ^ 2 := by
    let e : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 i, l.2)
    let f : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 i + step l.2, l.2)
    have h : ‖quaternion (path U l i) - quaternion (path W l i)‖ ≤ a e + a f := by
      rw [path_eq_gaugeFix_pair, path_eq_gaugeFix_pair, hU, hW]
      exact norm_quaternion_mul_difference_le (U e) (U f) (W e) (W f)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
    rw [quaternion_chord_sq] at hsq
    change _ ≤ a e ^ 2 + a f ^ 2
    nlinarith only [hsq, sq_nonneg (a e - a f)]
  have hK := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ =>
    (kernelCost_average_le (mul_nonneg hα hβ) (fun i => path U l i * (path W l i)⁻¹)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hpath l i)) (by positivity)))
  rw [← mul_sum, sum_cells_pair n (fun e => a e ^ 2)] at hK
  have hzero : relativeKernelCost (α * β) 1 1 = 0 := by
    unfold relativeKernelCost
    ring
  change relativePrimitiveCost β (α * β) U W ≤ 13 * β * ∑ e, (a e) ^ 2
  simp only [relativePrimitiveCost, hzero, sub_zero]
  have hP' := mul_le_mul_of_nonneg_left hP hβ
  have hK' := mul_le_mul_of_nonneg_right (show α * β ≤ 8 * β from
    mul_le_mul_of_nonneg_right hα8 hβ) (sum_nonneg (s := Finset.univ) (fun e _ => sq_nonneg (a e)))
  nlinarith only [hP', hK, hK']

/-- The same center gives both quadratic barriers for the exact normalized
cost on the entire older rooted product group. -/
theorem exists_centered_cost_bounds (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : globalMinimumThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p / Real.sqrt β)) :
    ∃ b : Tangent n, (∀ i, ‖b i‖ ≤ primitiveCenterConstant * (p / Real.sqrt β)) ∧
      ‖b‖ < calibratedRadius ∧ ∀ u : RootConfig n,
        let m := ∑ i, potential (u i * (expChart (b i))⁻¹)
        let c := jointCost β α V (rootedSection n V u) - jointCost β α V (rootedChart n V b)
        (β / (2 : ℝ) ^ 21) * m ≤ c ∧ c ≤ 28 * β * m := by
  have hβp : primitiveCenterThreshold p ≤ β := (le_max_left _ _).trans hβ
  have hβ1 := (globalMinimumThreshold_ge_one p).trans hβ
  have hβ0 : 0 ≤ β := by linarith only [hβ1]
  have hα0 : 0 ≤ α := by linarith only [hα4]
  have hC := primitiveCenterConstant_pos.le
  have hlarge : ((2 : ℝ) ^ 115 * (1 + primitiveCenterConstant) * p) ^ 2 ≤ β :=
    (le_max_right _ _).trans hβ
  obtain ⟨b, hbound, hbin, _, hmin⟩ := exists_chart_center p hp hβp hα4 hα8 n V
    (fun q => hV q.1 q.2.1.1 q.2.1.2)
  have hb : ‖b‖ ≤ primitiveCenterConstant * (p / Real.sqrt β) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC (div_nonneg hp (Real.sqrt_nonneg _)))).mpr hbound
  refine ⟨b, hbound, hbin, ?_⟩
  intro u
  let U := rootedSection n V u
  let w : RootConfig n := fun i => expChart (b i)
  let W := rootedSection n V w
  let D := ∑ e : Link 4 (doubleIndex n), ‖quaternion (U e) - quaternion (W e)‖ ^ 2
  have hD : 0 ≤ D := sum_nonneg (fun _ _ => sq_nonneg _)
  have hmass : D = 2 * ∑ i, potential (u i * (w i)⁻¹) := by
    change (∑ e : Link 4 (doubleIndex n),
      ‖quaternion (rootedSection n V u e) - quaternion (rootedSection n V w e)‖ ^ 2) = _
    rw [WilsonRelativeCoercivity.rooted_relative_mass, rootedDistance_rootedSection]
    simp only [Pi.mul_apply, Pi.inv_apply]
  have hz := firstResponse_zero_of_chart_minimum n β α V calibratedRadius_pos
    ((min_le_left _ _).trans_lt (by linarith only [Real.two_le_pi] : (1 / 66 : ℝ) < Real.pi))
    b hbin hmin u
  have hlo := WilsonRelativeCoercivity.primitive_thermal_lower hβ1 hα4 hα8 hp hC hlarge V hV b hb u
  rw [hz, sub_zero] at hlo
  change (β / (2 : ℝ) ^ 22) * D ≤ jointCost β α V U - jointCost β α V W at hlo
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith only [hβ1])
  have hsize : (2 : ℝ) ^ 115 * (1 + primitiveCenterConstant) * p ≤ Real.sqrt β := by
    have hsq := hlarge.trans_eq (Real.sq_sqrt hβ0).symm
    exact le_of_sq_le_sq hsq hsqrt.le
  have h32 : (32 * primitiveCenterConstant * p) ^ 2 ≤ β := by
    rw [← Real.sq_sqrt hβ0]
    apply (sq_le_sq₀ (by positivity) hsqrt.le).mpr
    exact (show 32 * primitiveCenterConstant * p ≤ (2 : ℝ) ^ 115 * (1 + primitiveCenterConstant) * p
      by nlinarith only [mul_nonneg hC hp, hp]).trans hsize
  have hratio : (2 : ℝ) ^ 92 * (1 + primitiveCenterConstant) * p / Real.sqrt β ≤ 1 := by
    apply (div_le_iff₀ hsqrt).mpr
    nlinarith only [hsize, mul_nonneg (show 0 ≤ 1 + primitiveCenterConstant by positivity) hp]
  have herr := primitive_thermal_comparison hβ1 hα0 hα8 hp hC h32 U V hV b hb
  rw [hz, sub_zero, ← mul_sum] at herr
  change |jointCost β α V U - jointCost β α V W - relativePrimitiveCost β (α * β) U W| ≤
    ((2 : ℝ) ^ 92 * (1 + primitiveCenterConstant) * p / Real.sqrt β) * (β * D) at herr
  have herr' := (abs_le.mp herr).2.trans (mul_le_of_le_one_left (mul_nonneg hβ0 hD) hratio)
  have hrel := relative_cost_upper n V u w hβ0 hα0 hα8
  change relativePrimitiveCost β (α * β) U W ≤ 13 * β * D at hrel
  change (β / (2 : ℝ) ^ 21) * (∑ i, potential (u i * (w i)⁻¹)) ≤
    jointCost β α V U - jointCost β α V W ∧
    jointCost β α V U - jointCost β α V W ≤ 28 * β * ∑ i, potential (u i * (w i)⁻¹)
  rw [hmass] at hlo herr' hrel
  constructor <;> nlinarith only [hlo, herr', hrel]

end CenteredCost

/-- The primitive minimum is chosen before all group fluctuations. -/
theorem exists_global_minimum (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : globalMinimumThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p / Real.sqrt β)) :
    ∃ b : Tangent n,
      (∀ i, ‖b i‖ ≤ primitiveCenterConstant * (p / Real.sqrt β)) ∧
      ‖b‖ < calibratedRadius ∧ ∀ u : RootConfig n,
        (β / (2 : ℝ) ^ 22) * (∑ e : Link 4 (doubleIndex n),
          ‖quaternion (rootedSection n V u e) - quaternion (rootedChart n V b e)‖ ^ 2) ≤
          jointCost β α V (rootedSection n V u) - jointCost β α V (rootedChart n V b) := by
  obtain ⟨b, hbound, hbin, hcost⟩ := exists_centered_cost_bounds p hp hβ hα4 hα8 n V hV
  refine ⟨b, hbound, hbin, fun u => ?_⟩
  let w : RootConfig n := fun i => expChart (b i)
  change (β / (2 : ℝ) ^ 22) * (∑ e : Link 4 (doubleIndex n),
    ‖quaternion (rootedSection n V u e) - quaternion (rootedSection n V w e)‖ ^ 2) ≤ _
  rw [WilsonRelativeCoercivity.rooted_relative_mass, rootedDistance_rootedSection]
  simp only [Pi.mul_apply, Pi.inv_apply]
  have h := (hcost u).1
  change (β / (2 : ℝ) ^ 21) * (∑ i, potential (u i * (w i)⁻¹)) ≤ _ at h
  nlinarith only [h]

def rootCoordinates {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) : RootConfig n
  | .inl l=>blockField (gaugeFix U) l*(V l)⁻¹
  | .inr j=>gaugeFix U j.val.val*(SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V j)⁻¹

lemma rootedSection_rootCoordinates {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    rootedSection n V (rootCoordinates V U)=gaugeFix U := by
  have hc : (fun l=>rootCoordinates V U (.inl l))*V=blockField (gaugeFix U):=by
    funext l;simp only [Pi.mul_apply,rootCoordinates,inv_mul_cancel_right]
  have hv : (fun j=>rootCoordinates V U (.inr j))*
      SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V=(fun j=>gaugeFix U j.val.val):=by
    funext j;simp only [Pi.mul_apply,rootCoordinates,inv_mul_cancel_right]
  rw [rootedSection,hc,hv]
  exact SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_restrict_of_tree n _ (gaugeFix_tree U)

/-- The true minimum and a rooted gauge distance barrier over every fine group field. -/
theorem exists_full_group_minimum (p : ℝ) (hp : 0≤p) {β α : ℝ}
    (hβ : globalMinimumThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p/Real.sqrt β)) :
    ∃b : Tangent n,
      (∀i,‖b i‖≤primitiveCenterConstant*(p/Real.sqrt β)) ∧
      ∀U : Field (doubleIndex n),
        (β/(2:ℝ)^22)*(∑e : Link 4 (doubleIndex n),‖quaternion (gaugeFix U e)-
          quaternion (rootedChart n V b e)‖^2)≤
          jointCost β α V U-jointCost β α V (rootedChart n V b) := by
  obtain ⟨b,hbound,hbin,hcost⟩:=exists_global_minimum p hp hβ hα4 hα8 n V hV
  refine ⟨b,hbound,?_⟩
  intro U
  have hh:=hcost (rootCoordinates V U)
  rw [rootedSection_rootCoordinates,jointCost_gaugeFix] at hh
  exact hh

/-- There is a unique minimizing tree-fixed fine field; redundant gauges remain free. -/
theorem exists_unique_global_minimum (p : ℝ) (hp : 0≤p) {β α : ℝ}
    (hβ : globalMinimumThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p/Real.sqrt β)) :
    ∃b : Tangent n,
      (∀i,‖b i‖≤primitiveCenterConstant*(p/Real.sqrt β)) ∧
      IsMinOn (jointCost β α V) Set.univ (rootedChart n V b) ∧
      ∀U : Field (doubleIndex n),
        jointCost β α V U=jointCost β α V (rootedChart n V b)→
          gaugeFix U=rootedChart n V b := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ0 : 0<β:=by linarith only [hβ1]
  obtain ⟨b,hbound,hcost⟩:=exists_full_group_minimum p hp hβ hα4 hα8 n V hV
  refine ⟨b,hbound,?_,?_⟩
  · intro U _
    change jointCost β α V (rootedChart n V b)≤jointCost β α V U
    have hh:=hcost U
    have hn : 0≤(β/(2:ℝ)^22)*(∑e : Link 4 (doubleIndex n),‖quaternion (gaugeFix U e)-
        quaternion (rootedChart n V b e)‖^2):=by positivity
    linarith only [hh,hn]
  · intro U he
    have hh:=hcost U
    rw [he,sub_self] at hh
    have hzero : (∑e : Link 4 (doubleIndex n),‖quaternion (gaugeFix U e)-
        quaternion (rootedChart n V b e)‖^2)≤0:=
      nonpos_of_mul_nonpos_right hh (div_pos hβ0 (by norm_num))
    funext e
    apply quaternion_injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs:=single_le_sum (fun k (_ : k∈(univ : Finset (Link 4 (doubleIndex n))))=>
      sq_nonneg ‖quaternion (gaugeFix U k)-quaternion (rootedChart n V b k)‖) (mem_univ e)
    nlinarith only [hs,hzero,norm_nonneg (quaternion (gaugeFix U e)-quaternion (rootedChart n V b e))]

end Mettapedia.QuantumTheory.YangMills.WilsonPrimitiveMinimum
