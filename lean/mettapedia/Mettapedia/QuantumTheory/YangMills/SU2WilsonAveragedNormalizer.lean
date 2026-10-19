import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# A curvature budget for the actual averaged-kernel normalizer

Away from zero centers, the finite-parameter normalizer correction is paid
by Wilson curvature, with constants independent of the parameter and volume.
Every intermediate action in a finite history is retained explicitly as an
error budget. Unit-center tangent limits have vanishing corrections even
when the kernel parameter diverges.

These are bounds on the actual joint cost. They do not compare the Haar
entropy at different terminal fields or prove a generated free-energy barrier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical Quaternion Topology
open Finset Set Filter
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer
open SU2WilsonAveragedHessian SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonCoordinates SU2WilsonBlockPilot

/-- The exact radial correction to the classical soft cost. -/
def radialRemainder (s r : ℝ) : ℝ :=
  Real.log (radialZ s r)-s*r-(Real.log (radialZ s 1)-s)

lemma radialMean_scale (s r : ℝ) : radialMean s r=radialMean (s*r) 1 := by
  simp [radialMean,radialMoment,radialZ_eq]

lemma radial_coefficient_le_sixteen {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    s*(1-radialMean s r)≤16 := by
  have h := normalizer_coefficient_le (mul_nonneg hs (by linarith : 0≤r))
  rw [←radialMean_scale] at h
  have hp := mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s r))
  have hw := mul_le_mul_of_nonneg_right hr hp
  nlinarith

lemma radialRemainder_nonneg {s r : ℝ} (hs : 0≤s) (hr : r≤1) :
    0≤radialRemainder s r := by
  have h := log_Z_radial_lower hs hr
  unfold radialRemainder radialZ
  simpa only [one_smul] using (by linarith :
    0≤Real.log (Z s (r • (1:ℍ)))-s*r-(Real.log (Z s (1:ℍ))-s))

/-- This bound is uniform in the nonnegative kernel parameter, including
arbitrarily large s. There is no logarithm of s or volume factor. -/
theorem radialRemainder_le {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    radialRemainder s r≤16*(1-r) := by
  let f : ℝ → ℝ := fun x => Real.log (radialZ s x)-s*x+16*x
  have hd (x : ℝ) : HasDerivAt f (s*radialMean s x-s+16) x := by
    convert! ((hasDerivAt_log_radialZ s x).sub ((hasDerivAt_id x).const_mul s)).add
      ((hasDerivAt_id x).const_mul 16) using 1; simp only [mul_one]
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hm : MonotoneOn f (Icc (1/2:ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    hf.continuousOn (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (by
      intro x hx
      rw [(hd x).deriv]
      have hx' := interior_subset hx
      have hc := radial_coefficient_le_sixteen hs hx'.1
      linarith)
  have hh := hm ⟨hr,hr1⟩ ⟨by norm_num,le_rfl⟩ hr1
  dsimp [f] at hh
  unfold radialRemainder
  linarith

lemma relativeKernelCost_eq (s : ℝ) (q : ℍ) (v : SU2) :
    relativeKernelCost s q v=s*(‖q‖-pairing v q)+radialRemainder s ‖q‖ := by
  unfold relativeKernelCost rho radialRemainder radialZ
  rw [Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne',
    Real.log_div (weight_pos s (1:ℍ) 1).ne' (Z_pos s (1:ℍ)).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp,pairing_one,quaternion_one,
    QuaternionAlgebra.re_one,one_smul,Z_eq_radial s q]
  ring

lemma norm_defect_le_meanDefect {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    1-‖mean U l‖≤meanDefect U l := by
  have h := (abs_le.mp (abs_pairing_le (WilsonDyadicGeometry.blockField U l) (mean U l))).2
  unfold meanDefect
  linarith

/-- Actual Wilson curvature pays the complete one-step normalizer correction.
The center-length condition excludes the singular zero-center region. -/
theorem sum_radialRemainder_le {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : Link 4 (doubleIndex n) → SU2) (hU : ∀ l, (1/2:ℝ)≤‖mean U l‖) :
    (∑ l : Link 4 n, radialRemainder s ‖mean U l‖)≤
      16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  calc
    _ ≤ ∑ l : Link 4 n, 16*meanDefect U l := sum_le_sum (fun l _ =>
      (radialRemainder_le hs (hU l) (norm_mean_le U l)).trans
        (mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect U l) (by norm_num)))
    _ = 16*∑ l : Link 4 n, meanDefect U l := (mul_sum ..).symm
    _ ≤ _ := by nlinarith [sum_meanDefect_le U]

lemma jointCost_sub_classicalAction {n : ℕ} (β α : ℝ)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    jointCost β α V U-β*classicalAction α V U=
      ∑ l : Link 4 n, radialRemainder (α*β) ‖mean U l‖ := by
  simp only [jointCost,classicalAction,softPenalty,relativeKernelCost_eq,sum_add_distrib,←mul_sum]
  ring

/-- A uniform nonlinear cost comparison, with no extensive constant. -/
theorem jointCost_error {n : ℕ} {β α : ℝ} (hs : 0≤α*β)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (hU : ∀ l, (1/2:ℝ)≤‖mean U l‖) :
    0≤jointCost β α V U-β*classicalAction α V U ∧
    jointCost β α V U-β*classicalAction α V U≤
      16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  rw [jointCost_sub_classicalAction]
  exact ⟨sum_nonneg (fun l _ => radialRemainder_nonneg hs (norm_mean_le U l)),
    sum_radialRemainder_le hs U hU⟩

/-- A sufficient action threshold for the center-length condition. -/
theorem norm_mean_ge_half_of_action_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤(1/2048:ℝ))
    (l : Link 4 n) : (1/2:ℝ)≤‖mean U l‖ := by
  have h := action_ge_of_norm_mean_le U l (le_refl ‖mean U l‖)
  linarith


/-- Unit-center limits are uniform over every nonnegative, possibly unbounded,
sequence of kernel parameters. -/
theorem tendsto_radialRemainder_zero {ι : Type*} {l : Filter ι} (s r : ι → ℝ)
    (hs : ∀ᶠ i in l, 0≤s i) (hr : ∀ᶠ i in l, r i≤1)
    (hlim : Tendsto r l (𝓝 (1:ℝ))) :
    Tendsto (fun i => radialRemainder (s i) (r i)) l (𝓝 (0:ℝ)) := by
  have hhalf : ∀ᶠ i in l, (1/2:ℝ)≤r i :=
    (hlim.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))).mono (fun _ h => h.le)
  have hu : Tendsto (fun i => 16*(1-r i)) l (𝓝 (0:ℝ)) := by
    convert (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)) using 1 <;> norm_num
  exact squeeze_zero' (by filter_upwards [hs,hr] with i hi hri;exact radialRemainder_nonneg hi hri)
    (by filter_upwards [hs,hr,hhalf] with i hi hri hhi;exact radialRemainder_le hi hhi hri) hu

/-- The full actual kernel cost has a vanishing normalizer correction in a
unit-center tangent limit, without a restriction on the coarse mark. -/
theorem tendsto_kernel_correction_zero {ι : Type*} {l : Filter ι}
    (s : ι → ℝ) (q : ι → ℍ) (v : ι → SU2)
    (hs : ∀ᶠ i in l, 0≤s i) (hq : ∀ᶠ i in l, ‖q i‖≤1)
    (hlim : Tendsto (fun i => ‖q i‖) l (𝓝 (1:ℝ))) :
    Tendsto (fun i => relativeKernelCost (s i) (q i) (v i)-s i*(‖q i‖-pairing (v i) (q i)))
      l (𝓝 (0:ℝ)) := by
  have h := tendsto_radialRemainder_zero s (fun i => ‖q i‖) hs hq hlim
  convert h using 1
  funext i
  rw [relativeKernelCost_eq]
  ring


/-- Bare Wilson curvature at every integrated level. Intermediate actions
are an error budget here, not extra terms of the classical history action. -/
def historyCurvatureSum (n : ℕ) : (j : ℕ) → SU2WilsonAveragedLaplace.History n j → ℝ
  | 0,U => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  | j+1,h => SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) h.1+
      historyCurvatureSum n j h.2

/-- Every center in the actual finite sequence is outside the zero region. -/
def WellCentered (n : ℕ) : (j : ℕ) → SU2WilsonAveragedLaplace.History n j → Prop
  | 0,U => ∀ l : Link 4 n, (1/2:ℝ)≤‖mean U l‖
  | j+1,h => (∀ l : Link 4 (scaleIndex n (j+1)), (1/2:ℝ)≤‖mean h.1 l‖) ∧
      WellCentered n j h.2

/-- The true finite Haar history has a curvature correction budget with a
constant chosen before volume and depth, rather than a count of all links. -/
theorem historyCost_error (n : ℕ) {β α : ℝ} (hs : 0≤α*β) :
    ∀ j (V : SU2WilsonAveragedBlock.Field n) (h : SU2WilsonAveragedLaplace.History n j),
      WellCentered n j h →
      0≤SU2WilsonAveragedLaplace.historyCost n j β α (V,h)-
        β*SU2WilsonAveragedLaplace.historyAction n j α (V,h) ∧
      SU2WilsonAveragedLaplace.historyCost n j β α (V,h)-
        β*SU2WilsonAveragedLaplace.historyAction n j α (V,h)≤16384*historyCurvatureSum n j h := by
  intro j
  induction j with
  | zero =>
    intro V U hU
    rw [SU2WilsonAveragedLaplace.historyCost_zero]
    change 0≤jointCost β α V U-β*classicalAction α V U ∧ _
    exact jointCost_error hs V U hU
  | succ j ih =>
    intro V h hh
    have hi := ih V h.2 hh.2
    have ht := jointCost_error hs (SU2WilsonAveragedLaplace.finestField n j h.2) h.1 hh.1
    rw [SU2WilsonAveragedLaplace.historyCost_succ,SU2WilsonAveragedLaplace.historyAction_succ]
    constructor
    · nlinarith [hi.1,ht.1]
    · dsimp only [historyCurvatureSum]
      simp only [scaleIndex] at ht hi ⊢
      nlinarith [hi.2,ht.2]


theorem jointCost_error_of_action_le {n : ℕ} {β α : ℝ} (hs : 0≤α*β)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤(1/2048:ℝ)) :
    0≤jointCost β α V U-β*classicalAction α V U ∧
    jointCost β α V U-β*classicalAction α V U≤
      16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U :=
  jointCost_error hs V U (norm_mean_ge_half_of_action_le U hU)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer
