import Mettapedia.Analysis.HilbertNormJets
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalFluctuations
import Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance

/-!
# Local third responses of the actual Wilson conditional Hamiltonian

Independent rooted coordinates keep each fine link constant or a single
ordered exponential times its fixed unitary background. Local jet bounds
retain this order and the actual radial kernel normalization. The finite
quaternion-norm jet budget is the numerical constant `3072` on one fixed
annulus, before any lattice, coupling or retained background.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedHessian SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian WilsonCumulantVariance
open SU2WilsonAveragedPaths
open SU2WilsonAveragedKernel SU2WilsonAveragedEntropy
open SU2WilsonAveragedClassical
open WilsonCumulantVariance.SU2Radial
open SU2WilsonAveragedRegional SU2WilsonAveragedSmallFieldVariance
open WilsonConditionalKinetic
open WilsonConditionalCenter (logFactor logFactor_depends hamiltonian_eq_factors hamiltonian)

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

def normJetBudget : ℝ := 3072

lemma normJetBudget_one_le : 1 ≤ normJetBudget := by norm_num [normJetBudget]

lemma normJetBudget_bound (k : ℕ) (hk : k ≤ 3) (q : ℍ)
    (hhalf : (1/2:ℝ) ≤ ‖q‖) (hone : ‖q‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ => ‖a‖) q‖ ≤ normJetBudget :=
  Mettapedia.Analysis.HilbertNormJets.norm_jet_annulus_bound q hhalf hone k hk

private def JetBoundAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℍ) (x : E) (L : ℝ) : Prop :=
  ContDiff ℝ ω f ∧ ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ L^k

private lemma jet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} {x : E} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : JetBoundAt f x L) (hg : JetBoundAt g x M) :
    JetBoundAt (fun A => f A*g A) x (L+M) := by
  refine ⟨hf.1.mul hg.1,fun k => ?_⟩
  simpa only [mul_one,one_mul] using norm_iteratedFDeriv_mul_envelope hf.1 hg.1 hL hM
    zero_le_one zero_le_one x (by simpa only [mul_one] using hf.2)
      (by simpa only [mul_one] using hg.2) k

private lemma jet_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (U : SU2) : JetBoundAt (fun _ : E => quaternion U) x 0 := by
  refine ⟨contDiff_const,fun k => ?_⟩
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

private lemma jet_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} {x : E} {L : ℝ} (hf : JetBoundAt f x L) :
    JetBoundAt (fun A => star (f A)) x L := by
  refine ⟨(starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hf.1,fun k => ?_⟩
  let T : ℍ →L[ℝ] ℍ := (starL' ℝ).toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simp [T]
  have hh := T.norm_iteratedFDeriv_comp_left (x := x) hf.1.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  exact hh.trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans ((one_mul _).le.trans (hf.2 k)))

private lemma jet_root_exp (n : ℕ) (B : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1) (i : RootIndex n) :
    JetBoundAt (fun A : Tangent n => quaternion (expChart (A i))) B 3 := by
  let L : Tangent n →L[ℝ] ℍ := imaginaryL.comp (ContinuousLinearMap.proj i)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    simpa only [L,ContinuousLinearMap.comp_apply,imaginaryL_apply,norm_imaginary,ContinuousLinearMap.proj_apply,one_mul] using
      norm_le_pi_norm A i
  have hc : ContDiff ℝ ω (fun A : Tangent n => quaternion (expChart (A i))) :=
    contDiff_quaternion_expChart.comp (contDiff_apply ℝ Vector i)
  refine ⟨hc,fun k => ?_⟩
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k =>
    have hh := norm_iteratedFDeriv_exp_comp_le L hL B (k+1)
    have he : (fun A : Tangent n => quaternion (expChart (A i))) =
        (fun A => NormedSpace.exp (L A)) := by
      funext A
      simp only [quaternion_expChart,L,ContinuousLinearMap.comp_apply,imaginaryL_apply,ContinuousLinearMap.proj_apply]
    rw [he]
    calc
      _ ≤ Real.exp ‖L B‖ := hh
      _ ≤ 3 := (Real.exp_le_exp.mpr (by simpa only [L,ContinuousLinearMap.comp_apply,
        imaginaryL_apply,norm_imaginary,ContinuousLinearMap.proj_apply] using hB i)).trans Real.exp_one_lt_three.le
      _ ≤ 3^(k+1) := le_self_pow₀ (by norm_num) (by omega)

private lemma jet_root_link (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (e : Link 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion (rootedChart n V A e)) B 3 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  · simp only [rootedChart,rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    refine ⟨contDiff_const,fun k => ?_⟩
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  · simp only [rootedChart,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul]
    simpa only [add_zero] using jet_mul (by norm_num) le_rfl (jet_root_exp n B hB (.inl i))
      (jet_const B (V i))
  · simp only [rootedChart,rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hj : IsTree j.val
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply]
      refine ⟨contDiff_const,fun k => ?_⟩
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,quaternion_mul]
      simpa only [add_zero] using jet_mul (by norm_num) le_rfl (jet_root_exp n B hB (.inr ⟨j,hj⟩))
        (jet_const B (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V ⟨j,hj⟩))

theorem rooted_link_jet_bound (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (e : Link 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => quaternion (rootedChart n V A e)) B‖ ≤ 3^k :=
  (jet_root_link n V B hB e).2 k

private lemma jet_root_plaquette (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion
      (holonomy (fun j => rootedChart n V A (linkAt p j)))) B 12 := by
  have h0 := jet_root_link n V B hB (linkAt p 0)
  have h1 := jet_root_link n V B hB (linkAt p 1)
  have h2 := jet_star (jet_root_link n V B hB (linkAt p 2))
  have h3 := jet_star (jet_root_link n V B hB (linkAt p 3))
  have hh := jet_mul (by norm_num) (by norm_num)
    (jet_mul (by norm_num) (by norm_num) (jet_mul (by norm_num) (by norm_num) h0 h1) h2) h3
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    show (3+3+3+3:ℝ)=12 by norm_num] using hh


theorem rooted_plaquette_jet_bound (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => quaternion
      (holonomy (fun j => rootedChart n V A (linkAt p j)))) B‖ ≤ 12^k :=
  (jet_root_plaquette n V B hB p).2 k

theorem rooted_mean_jet_bound (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (l : Link 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => mean (rootedChart n V A) l) B‖ ≤ 6^k := by
  let f (ε : MaxwellAveragedBlock.Cell 4) (A : Tangent n) :=
    quaternion (path (rootedChart n V A) l ε)
  have hj (ε : MaxwellAveragedBlock.Cell 4) : JetBoundAt (f ε) B 6 := by
    dsimp only [f]
    simp only [path_eq_gaugeFix_pair,gaugeFix_rootedChart,quaternion_mul]
    simpa only [show (3+3:ℝ)=6 by norm_num] using jet_mul (by norm_num) (by norm_num)
      (jet_root_link n V B hB (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))
      (jet_root_link n V B hB (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))
  have hsum : ContDiff ℝ ω (fun A => ∑ ε : MaxwellAveragedBlock.Cell 4,f ε A) :=
    ContDiff.sum (fun ε _ => (hj ε).1)
  change ‖iteratedFDeriv ℝ k (fun A : Tangent n => (1/16:ℝ) • ∑ ε : MaxwellAveragedBlock.Cell 4,f ε A) B‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hsum.of_le (by simp)).contDiffAt,norm_smul]
  rw [iteratedFDeriv_fun_sum_apply (fun ε _ => ((hj ε).1.of_le (by simp)).contDiffAt)]
  calc
    _ ≤ |(1/16:ℝ)| * ∑ ε : MaxwellAveragedBlock.Cell 4,‖iteratedFDeriv ℝ k (f ε) B‖ := by
      simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg (1/16:ℝ))
    _ ≤ |(1/16:ℝ)| * ∑ _ε : MaxwellAveragedBlock.Cell 4,(6:ℝ)^k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ε _ => (hj ε).2 k)) (abs_nonneg _)
    _ = _ := by
      norm_num [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
      ring

def radialJetBudget : ℝ := 512+8*thermalThirdConstant

lemma radialJetBudget_pos : 0 < radialJetBudget := by
  unfold radialJetBudget thermalThirdConstant
  positivity

lemma analytic_radialRemainder (s : ℝ) : ContDiff ℝ ω (radialRemainder s) := by
  have hz : ContDiff ℝ ω (radialZ s) := by
    change ContDiff ℝ ω (fun r : ℝ => Z s (r • (1:ℍ)))
    exact (SU2WilsonAveragedStein.contDiff_Z s).comp (contDiff_id.smul contDiff_const)
  change ContDiff ℝ ω (fun r : ℝ => Real.log (radialZ s r)-s*r-(Real.log (radialZ s 1)-s))
  exact ((hz.log (fun r => (radialZ_pos s r).ne')).sub (contDiff_const.mul contDiff_id)).sub contDiff_const

lemma radial_jet_bound {s r : ℝ} (hs : 0 ≤ s) (hhalf : (1/2:ℝ) ≤ r) (hone : r ≤ 1)
    (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (radialRemainder s) r‖ ≤ radialJetBudget := by
  have hC : 0 ≤ thermalThirdConstant := by unfold thermalThirdConstant; positivity
  have h512 : (512:ℝ) ≤ radialJetBudget := by unfold radialJetBudget; linarith only [hC]
  have h3 : 8*thermalThirdConstant ≤ radialJetBudget := by unfold radialJetBudget; linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · change |radialRemainder s r| ≤ _
    rw [abs_of_nonneg (radialRemainder_nonneg hs hone)]
    exact (radialRemainder_le hs hhalf hone).trans (by linarith only [hhalf,h512])
  · simp only [iteratedDeriv_succ',iteratedDeriv_zero,Real.norm_eq_abs]
    apply (radialRemainder_deriv_abs_le hs (by linarith : 0 < r)).trans
    apply (div_le_iff₀ (by linarith : 0 < r)).mpr
    nlinarith only [hhalf,h512]
  · simp only [iteratedDeriv_succ',iteratedDeriv_zero,Real.norm_eq_abs]
    have hh := radialRemainder_second_le_fourSixteen hs hhalf
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans (by linarith only [h512])
  · simp only [iteratedDeriv_succ',iteratedDeriv_zero,Real.norm_eq_abs]
    exact (abs_thirdDeriv_radialRemainder_uniform_le_half hs hhalf).trans h3

theorem radial_norm_jet_bound {s : ℝ} (hs : 0 ≤ s) (q : ℍ)
    (hhalf : (1/2:ℝ) ≤ ‖q‖) (hone : ‖q‖ ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ => radialRemainder s ‖a‖) q‖ ≤
      (k.factorial : ℝ)*radialJetBudget*normJetBudget^k := by
  let S : Set ℍ := {q | q ≠ 0}
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hq : q ∈ S := by intro hz;rw [hz,norm_zero] at hhalf;linarith only [hhalf]
  have hf : ContDiffOn ℝ ω (fun a : ℍ => ‖a‖) S := by
    intro a ha
    exact (contDiffAt_norm ℝ ha).contDiffWithinAt
  have hh := norm_iteratedFDerivWithin_comp_le (analytic_radialRemainder s).contDiffOn hf
    (by simp : (k:ℕ∞ω) ≤ ω) uniqueDiffOn_univ hS.uniqueDiffOn
    (mapsTo_univ _ _) hq
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact radial_jet_bound hs hhalf hone i (hi.trans hk))
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen i hS hq]
      exact (normJetBudget_bound i (hi'.trans hk) q hhalf hone).trans
        (le_self_pow₀ normJetBudget_one_le (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k hS hq] at hh
  exact hh

def kernelJetBudget : ℝ := 2*normJetBudget+6*radialJetBudget*normJetBudget^3

lemma kernelJetBudget_pos : 0 < kernelJetBudget := by
  have hM : 0 < normJetBudget := lt_of_lt_of_le (by norm_num) normJetBudget_one_le
  unfold kernelJetBudget
  positivity [radialJetBudget_pos]

private lemma radial_norm_jet_uniform {s : ℝ} (hs : 0 ≤ s) (q : ℍ)
    (hhalf : (1/2:ℝ) ≤ ‖q‖) (hone : ‖q‖ ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ => radialRemainder s ‖a‖) q‖ ≤
      6*radialJetBudget*normJetBudget^3 := by
  apply (radial_norm_jet_bound hs q hhalf hone k hk).trans
  have hf : (k.factorial : ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hk : k.factorial ≤ (3:ℕ).factorial)
  have hp : normJetBudget^k ≤ normJetBudget^3 := pow_le_pow_right₀ normJetBudget_one_le hk
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf radialJetBudget_pos.le) hp
    (pow_nonneg (by linarith only [normJetBudget_one_le]) _) (by positivity [radialJetBudget_pos])

private lemma pairing_jet_bound (v : SU2) (q : ℍ) (hone : ‖q‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ => pairing v a) q‖ ≤ 1 := by
  let L : ℍ →L[ℝ] ℝ := innerSL ℝ (quaternion v)
  have he : (fun a : ℍ => pairing v a) = L := rfl
  have hL : ‖L‖ ≤ 1 := by simp [L]
  rw [he]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm q).trans ((mul_le_mul hL hone (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (L : ℍ → ℝ) = (fun _ : ℍ => L) := funext (fun x => L.fderiv)
    rw [hfd]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

lemma analytic_relativeKernelCost (s : ℝ) (v : SU2) :
    ContDiff ℝ ω (fun q : ℍ => relativeKernelCost s q v) := by
  have he : (fun q : ℍ => relativeKernelCost s q v) =
      (fun q => -(s*pairing v q)+Real.log (Z s q)+Real.log (rho s 1 1)) := by
    funext q
    change -Real.log (rho s q v)+Real.log (rho s 1 1) = _
    rw [rho,Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne']
    simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
    ring
  rw [he]
  have hp : ContDiff ℝ ω (fun q : ℍ => pairing v q) := (innerSL ℝ (quaternion v)).contDiff
  exact ((contDiff_const.mul hp).neg.add
    ((SU2WilsonAveragedStein.contDiff_Z s).log (fun q => (Z_pos s q).ne'))).add contDiff_const

theorem kernel_jet_bound {s : ℝ} (hs : 0 ≤ s) (v : SU2) (q : ℍ)
    (hhalf : (1/2:ℝ) ≤ ‖q‖) (hone : ‖q‖ ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun a : ℍ => relativeKernelCost s a v) q‖ ≤
      (s+1)*kernelJetBudget := by
  have hq0 : q ≠ 0 := by intro h;rw [h,norm_zero] at hhalf;linarith only [hhalf]
  have hnorm : ContDiffAt ℝ ω (fun a : ℍ => ‖a‖) q := contDiffAt_norm ℝ hq0
  have hpair : ContDiffAt ℝ ω (fun a : ℍ => pairing v a) q :=
    (innerSL ℝ (quaternion v)).contDiff.contDiffAt
  have hrad : ContDiffAt ℝ ω (fun a : ℍ => radialRemainder s ‖a‖) q :=
    (analytic_radialRemainder s).contDiffAt.comp q hnorm
  have he : (fun a : ℍ => relativeKernelCost s a v) =
      (fun a => s*(‖a‖-pairing v a)+radialRemainder s ‖a‖) := by
    funext a
    exact relativeKernelCost_eq s a v
  rw [he]
  change ‖iteratedFDeriv ℝ k ((fun a : ℍ => s*(‖a‖-pairing v a))+
    (fun a => radialRemainder s ‖a‖)) q‖ ≤ _
  have hscale : ContDiffAt ℝ ω (fun a : ℍ => s*(‖a‖-pairing v a)) q :=
    contDiffAt_const.mul (hnorm.sub hpair)
  rw [iteratedFDeriv_add_apply (hscale.of_le (by simp))
    (hrad.of_le (by simp))]
  have hsm : iteratedFDeriv ℝ k (fun a : ℍ => s*(‖a‖-pairing v a)) q =
      s • iteratedFDeriv ℝ k (fun a : ℍ => ‖a‖-pairing v a) q := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := s) ((hnorm.sub hpair).of_le (by simp))
  rw [hsm]
  have hd := norm_sub_le (iteratedFDeriv ℝ k (fun a : ℍ => ‖a‖) q)
    (iteratedFDeriv ℝ k (fun a : ℍ => pairing v a) q)
  have hc : ‖iteratedFDeriv ℝ k (fun a : ℍ => ‖a‖-pairing v a) q‖ ≤ normJetBudget+1 := by
    change ‖iteratedFDeriv ℝ k ((fun a : ℍ => ‖a‖)-(fun a => pairing v a)) q‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hnorm.of_le (by simp)) (hpair.of_le (by simp))]
    exact hd.trans (add_le_add (normJetBudget_bound k hk q hhalf hone) (pairing_jet_bound v q hone k))
  have hn := norm_add_le (s • iteratedFDeriv ℝ k (fun a : ℍ => ‖a‖-pairing v a) q)
    (iteratedFDeriv ℝ k (fun a : ℍ => radialRemainder s ‖a‖) q)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hn
  have hb := add_le_add (mul_le_mul_of_nonneg_left hc hs) (radial_norm_jet_uniform hs q hhalf hone k hk)
  apply (hn.trans hb).trans
  unfold kernelJetBudget
  have hM := normJetBudget_one_le
  have hR := radialJetBudget_pos
  nlinarith only [hM,hR,hs,mul_nonneg hs (mul_nonneg hR.le (pow_nonneg (by linarith only [hM]) 3))]

private lemma scalar_potential_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℍ) (hf : ContDiff ℝ ω f) (x : E) {C : ℝ}
    {k : ℕ} (hk : k ≠ 0) (hC : ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun y => 1-realCLM (f y)) x‖ ≤ C := by
  change ‖iteratedFDeriv ℝ k ((fun _ : E => (1:ℝ))-(realCLM ∘ f)) x‖ ≤ C
  rw [iteratedFDeriv_sub_apply contDiffAt_const ((realCLM.contDiff.comp hf).of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_of_ne hk,Pi.zero_apply,zero_sub,norm_neg]
  have h := realCLM.norm_iteratedFDeriv_comp_left (x := x) hf.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  exact h.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
    ((one_mul _).le.trans hC))

/-- Actual Wilson plaquette jets in the independent rooted chart. The
observable is the existing physical fine plaquette mark. -/
theorem finePlaquetteMark_jet_bound (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) (hk : k ≠ 0) :
    ‖iteratedFDeriv ℝ k (fun X : Tangent n => finePlaquetteMark n 0 V p X) B‖ ≤ 12^k := by
  let q (X : Tangent n) := quaternion (holonomy (fun i => rootedChart n V X (linkAt p i)))
  have hq := jet_root_plaquette n V B hB p
  have he : (fun X : Tangent n => finePlaquetteMark n 0 V p X) =
      (fun X : Tangent n => 1-realCLM (q X)) := by
    funext X
    change SU2WilsonBlockIntegration.potential (holonomy (fun i => rootedChart n V X (linkAt p i))) = _
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  rw [he]
  exact scalar_potential_jet q hq.1 B hk (hq.2 k)

lemma analytic_logFactor (n : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n 0) :
    ContDiff ℝ ω (logFactor n β α V f) := by
  cases f with
  | inl p =>
    have he : logFactor n β α V (.inl p) = (fun B : Tangent n => β *
        (1-realCLM (quaternion (holonomy (fun i => rootedChart n V B (linkAt p i)))))) := by
      funext B
      simp only [logFactor,factorValue,groupFinePlaquetteMark,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,
        SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
      rfl
    rw [he]
    exact contDiff_const.mul (contDiff_const.sub
      (realCLM.contDiff.comp (jet_root_plaquette n V 0 (by simp) p).1))
  | inr l =>
    change ContDiff ℝ ω (fun B : Tangent n =>
      relativeKernelCost (α*β) (mean (rootedChart n V B) l) (V l))
    exact (analytic_relativeKernelCost (α*β) (V l)).comp (contDiff_mean_rootedChart n V l)

def factorThirdBudget : ℝ := 1728+11664*kernelJetBudget

lemma factorThirdBudget_pos : 0 < factorThirdBudget := by
  unfold factorThirdBudget
  positivity [kernelJetBudget_pos]

theorem factor_third_bound (n : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (B : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1)
    (hmean : ∀ l, (1/2:ℝ) ≤ ‖mean (rootedChart n V B) l‖) (f : FactorIndex n 0) :
    ‖iteratedFDeriv ℝ 3 (logFactor n β α V f) B‖ ≤ β*factorThirdBudget := by
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  cases f with
  | inl p =>
    let q (A : Tangent n) := quaternion (holonomy (fun i => rootedChart n V A (linkAt p i)))
    have hq := jet_root_plaquette n V B hB p
    have hc : ContDiffAt ℝ 3 (fun A : Tangent n => 1-realCLM (q A)) B :=
      (contDiff_const.sub (realCLM.contDiff.comp hq.1)).contDiffAt.of_le (by simp)
    have he : logFactor n β α V (.inl p) = (fun A : Tangent n => β*(1-realCLM (q A))) := by
      funext A
      simp only [logFactor,factorValue,groupFinePlaquetteMark,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,
        SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
      rfl
    rw [he]
    have hs : iteratedFDeriv ℝ 3 (fun A : Tangent n => β*(1-realCLM (q A))) B =
        β • iteratedFDeriv ℝ 3 (fun A : Tangent n => 1-realCLM (q A)) B := by
      simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := β) hc
    rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ0]
    have hh := scalar_potential_jet q hq.1 B (k := 3) (by decide) (hq.2 3)
    apply (mul_le_mul_of_nonneg_left hh hβ0).trans
    unfold factorThirdBudget
    have hk := kernelJetBudget_pos
    nlinarith only [hk,hβ0,mul_nonneg hβ0 hk.le]
  | inr l =>
    have hs : 0 ≤ α*β := mul_nonneg hα0 hβ0
    have hm := norm_mean_le (rootedChart n V B) l
    have hh := norm_iteratedFDeriv_comp_le (analytic_relativeKernelCost (α*β) (V l))
      (contDiff_mean_rootedChart n V l) (by simp : (3:ℕ∞ω) ≤ ω) B
      (fun i hi => kernel_jet_bound hs (V l) _ (hmean l) hm i hi)
      (fun i _ _ => rooted_mean_jet_bound n V B hB l i)
    change ‖iteratedFDeriv ℝ 3 (logFactor n β α V (.inr l)) B‖ ≤ _ at hh
    apply hh.trans
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      one_mul,pow_succ,pow_zero]
    unfold factorThirdBudget
    have hk := kernelJetBudget_pos
    have hαβ := mul_le_mul_of_nonneg_right hα8 hβ0
    nlinarith only [hβ,hk,hαβ,mul_nonneg (by linarith only [hβ,hαβ] : 0 ≤ 9*β-(α*β+1)) hk.le]

lemma rooted_mean_half (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) (l : Link 4 n) :
    (1/2:ℝ) ≤ ‖mean (rootedChart n V B) l‖ := by
  have h := wellCentered_fixedChart n 0 V B (by norm_num : (0:ℝ) ≤ 1/66) le_rfl hB
  exact h l

private def projectSupport (n : ℕ) (S : Finset (RootIndex n)) : Tangent n →L[ℝ] Tangent n :=
  (Mettapedia.ProbabilityTheory.LogConcave.insertCoordinates S).comp
    (ContinuousLinearMap.pi (fun i : S => ContinuousLinearMap.proj i.val))

private lemma projectSupport_apply (n : ℕ) (S : Finset (RootIndex n)) (A : Tangent n) (i : RootIndex n) :
    projectSupport n S A i = if i ∈ S then A i else 0 := by
  simp only [projectSupport,ContinuousLinearMap.comp_apply,
    Mettapedia.ProbabilityTheory.LogConcave.insertCoordinates_apply,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  split_ifs <;> rfl

private lemma projectSupport_square (n : ℕ) (S : Finset (RootIndex n)) (A : Tangent n) :
    ‖projectSupport n S A‖^2 ≤ ∑ i ∈ S,‖A i‖^2 := by
  have hsum : 0 ≤ ∑ i ∈ S,‖A i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : ‖projectSupport n S A‖ ≤ Real.sqrt (∑ i ∈ S,‖A i‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hsum,projectSupport_apply]
    split_ifs with hi
    · exact Finset.single_le_sum (fun j (_ : j ∈ S) => sq_nonneg ‖A j‖) hi
    · simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using hsum
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rwa [Real.sq_sqrt hsum] at hh

private lemma projectSupport_norm (n : ℕ) (S : Finset (RootIndex n)) (A : Tangent n) :
    ‖projectSupport n S A‖ ≤ ∑ i ∈ S,‖A i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro i
  rw [projectSupport_apply]
  split_ifs with hi
  · exact Finset.single_le_sum (fun j (_ : j ∈ S) => norm_nonneg (A j)) hi
  · simpa only [norm_zero] using Finset.sum_nonneg (fun j (_ : j ∈ S) => norm_nonneg (A j))

/-- A local factor's true third response depends on the squared fluctuations
inside its declared support. No whole-volume supremum of the fluctuation
is used. -/
theorem factor_third_local (n : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (V : Field n) (B A C : Tangent n) (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) (f : FactorIndex n 0) :
    |iteratedFDeriv ℝ 3 (logFactor n β α V f) B ![A,A,C]| ≤
      β*factorThirdBudget*(∑ i ∈ factorSupport n 0 f,‖A i‖^2)*
        (∑ i ∈ factorSupport n 0 f,‖C i‖) := by
  let S := factorSupport n 0 f
  let P := projectSupport n S
  let F := logFactor n β α V f
  have he : F = F ∘ P := by
    funext X
    apply logFactor_depends n β α V f
    intro i hi
    change i ∈ S at hi
    change X i = projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 3 F B =
      (iteratedFDeriv ℝ 3 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 3 (F ∘ P) B := congrArg (fun g => iteratedFDeriv ℝ 3 g B) he
      _ = _ := P.iteratedFDeriv_comp_right (analytic_logFactor n β α V f) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖ ≤ (1/66:ℝ) := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound := factor_third_bound n hα0 hα8 hβ V (P B)
    (fun i => (hPB i).trans (by norm_num)) (rooted_mean_half n V (P B) hPB) f
  change |iteratedFDeriv ℝ 3 F B ![A,A,C]| ≤ _
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 3 F (P B)).le_opNorm (fun i : Fin 3 => P (![A,A,C] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at hh
  have hp : ‖P A‖*‖P A‖ ≤ ∑ i ∈ S,‖A i‖^2 := by
    calc
      _ = ‖P A‖^2 := (sq _).symm
      _ ≤ _ := projectSupport_square n S A
  have hpc : ‖P C‖ ≤ ∑ i ∈ S,‖C i‖ := projectSupport_norm n S C
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  change |(iteratedFDeriv ℝ 3 F (P B)) (fun i : Fin 3 => P (![A,A,C] i))| ≤
    ‖iteratedFDeriv ℝ 3 F (P B)‖*(‖P A‖*‖P A‖*‖P C‖) at hh
  calc
    _ ≤ ‖iteratedFDeriv ℝ 3 F (P B)‖*(‖P A‖*‖P A‖*‖P C‖) := by simpa only [mul_assoc] using hh
    _ ≤ (β*factorThirdBudget)*(‖P A‖*‖P A‖*‖P C‖) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ (β*factorThirdBudget)*((∑ i ∈ S,‖A i‖^2)*(∑ i ∈ S,‖C i‖)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hβ0 factorThirdBudget_pos.le)
      exact mul_le_mul hp hpc (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by ring

/-- The second response of the actual Wilson mark uses squared
fluctuations on its declared support. -/
theorem finePlaquetteMark_hessian_local (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) :
    |iteratedFDeriv ℝ 2 (fun X : Tangent n => finePlaquetteMark n 0 V p X) B ![A,A]| ≤
      144*(∑ i ∈ factorSupport n 0 (.inl p),‖A i‖^2) := by
  let S : Finset (RootIndex n) := factorSupport n 0 (.inl p)
  let P := projectSupport n S
  let F : Tangent n → ℝ := finePlaquetteMark n 0 V p
  have hdep : _root_.DependsOn F {i : RootIndex n | i ∈ S} := by
    have hh := logFactor_depends n 1 0 V (.inl p)
    rw [WilsonConditionalCenter.logFactor_finePlaquetteMark] at hh
    exact hh
  have he : F = F ∘ P := by
    funext X
    apply hdep
    intro i hi
    change i ∈ S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 2 F B =
      (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun g => iteratedFDeriv ℝ 2 g B) he
      _ = _ := P.iteratedFDeriv_comp_right (contDiff_finePlaquetteMark n 0 V p) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖ ≤ 1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hjet := finePlaquetteMark_jet_bound n V (P B) hPB p 2 (by decide)
  norm_num only [pow_succ,pow_zero,mul_one] at hjet
  change |iteratedFDeriv ℝ 2 F B ![A,A]| ≤ _
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 2 F (P B)).le_opNorm (fun i : Fin 2 => P (![A,A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp : ‖P A‖*‖P A‖ ≤ ∑ i ∈ S,‖A i‖^2 := by
    calc
      _ = ‖P A‖^2 := (sq _).symm
      _ ≤ _ := projectSupport_square n S A
  exact hh.trans ((mul_le_mul_of_nonneg_right hjet (by positivity)).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 144)))

/-- A local second-order remainder for the genuine Wilson plaquette
observable. No quadratic field observable is substituted for it. -/
theorem finePlaquetteMark_remainder_local (n : ℕ) (V : Field n) (b X : Tangent n)
    (hb : ∀ i,‖b i‖ ≤ 1) (hX : ∀ i,‖X i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) :
    |finePlaquetteMark n 0 V p X-finePlaquetteMark n 0 V p b-
      fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V p X) b (X-b)| ≤
        144*(∑ i ∈ factorSupport n 0 (.inl p),‖X i-b i‖^2) := by
  let F : Tangent n → ℝ := finePlaquetteMark n 0 V p
  let K := 144*(∑ i ∈ factorSupport n 0 (.inl p),‖X i-b i‖^2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+t • (X-b)) i‖ ≤ 1 :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) ht
  have hh := Mettapedia.ProbabilityTheory.LocalConvexity.quadratic_taylor_remainder_le F b (X-b) hK
    (fun _ _ => ((contDiff_finePlaquetteMark n 0 V p).of_le (by simp)).contDiffAt)
    (fun t ht => by
      simpa only [F,K,Pi.sub_apply] using
        finePlaquetteMark_hessian_local n V _ (X-b) (hseg t ht) p)
  simpa only [F,K,add_sub_cancel] using hh

private lemma haar_root_third (n : ℕ) (i : RootIndex n) (B A C : Tangent n)
    (hB : ‖B i‖ ≤ 1) :
    |iteratedFDeriv ℝ 3 (fun X : Tangent n => haarPotential (X i)) B ![A,A,C]| ≤
      (2048*Real.exp 3)*‖A i‖^2*‖C i‖ := by
  let P : Tangent n →L[ℝ] Vector := ContinuousLinearMap.proj i
  have hpi : ‖P B‖ < Real.pi := hB.trans_lt (by linarith [Real.two_le_pi])
  have he := iteratedFDeriv_haarPotential_comp P B 3 hpi
  change iteratedFDeriv ℝ 3 (fun X : Tangent n => haarPotential (X i)) B = _ at he
  rw [he,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 3 haarPotential (P B)).le_opNorm
    (fun k : Fin 3 => P (![A,A,C] k))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at hh
  change |(iteratedFDeriv ℝ 3 haarPotential (P B)) (fun k : Fin 3 => P (![A,A,C] k))| ≤
    ‖iteratedFDeriv ℝ 3 haarPotential (P B)‖*(‖A i‖*‖A i‖*‖C i‖) at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (norm_haarPotential_third_le hB)
    (by positivity)).trans_eq (by ring))

lemma contDiffAt_hamiltonian_three (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ < Real.pi) : ContDiffAt ℝ 3 (hamiltonian n β α V) B := by
  have hf : ContDiffAt ℝ 3 (fun X => ∑ f : FactorIndex n 0,logFactor n β α V f X) B :=
    ContDiffAt.sum (fun f _ => (analytic_logFactor n β α V f).contDiffAt.of_le (by simp))
  have hh : ContDiffAt ℝ 3 (fun X : Tangent n => ∑ i : RootIndex n,haarPotential (X i)) B :=
    ContDiffAt.sum (fun i _ => ContDiffAt.comp (g := haarPotential)
      (f := fun X : Tangent n => X i) B ((contDiffAt_haarPotential (hB i)).of_le (by simp))
      (ContinuousLinearMap.proj i : Tangent n →L[ℝ] Vector).contDiff.contDiffAt)
  have he : hamiltonian n β α V = (fun X =>
      (∑ f : FactorIndex n 0,logFactor n β α V f X)+∑ i : RootIndex n,haarPotential (X i)) :=
    funext (hamiltonian_eq_factors n β α V)
  rw [he]
  exact hf.add hh

/-- The actual conditional Hamiltonian has a third response with a local
squared-fluctuation budget. The normalized kernel and Haar contribution
are both included. -/
theorem hamiltonian_third_local (n : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (V : Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (hamiltonian n β α V) B ![A,A,C]| ≤
      β*factorThirdBudget*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖A i‖^2*‖C i‖) := by
  let fs : FactorIndex n 0 ⊕ RootIndex n → Tangent n → ℝ :=
    Sum.elim (logFactor n β α V) (fun i X => haarPotential (X i))
  have hc (f : FactorIndex n 0 ⊕ RootIndex n) : ContDiffAt ℝ 3 (fs f) B := by
    cases f with
    | inl f => exact (analytic_logFactor n β α V f).contDiffAt.of_le (by simp)
    | inr i =>
      have hb : ‖B i‖ < Real.pi := (hB i).trans_lt (by linarith [Real.two_le_pi])
      exact ContDiffAt.comp (g := haarPotential) (f := fun X : Tangent n => X i) B
        ((contDiffAt_haarPotential hb).of_le (by simp))
        (ContinuousLinearMap.proj i : Tangent n →L[ℝ] Vector).contDiff.contDiffAt
  have he : hamiltonian n β α V = (fun X => ∑ f,fs f X) := by
    funext X
    rw [Fintype.sum_sum_type,hamiltonian_eq_factors]
    rfl
  have hd := iteratedFDeriv_fun_sum_apply
    (fun f (_ : f ∈ (univ : Finset (FactorIndex n 0 ⊕ RootIndex n))) => hc f)
  have hh := congrArg (fun L : (Tangent n) [×3]→L[ℝ] ℝ => L ![A,A,C]) hd
  simp only [_root_.sum_apply] at hh
  rw [he,hh]
  calc
    _ ≤ ∑ f,|iteratedFDeriv ℝ 3 (fs f) B ![A,A,C]| := abs_sum_le_sum_abs _ _
    _ = (∑ f : FactorIndex n 0,|iteratedFDeriv ℝ 3 (logFactor n β α V f) B ![A,A,C]|)+
        ∑ i : RootIndex n,|iteratedFDeriv ℝ 3 (fun X : Tangent n => haarPotential (X i)) B ![A,A,C]| :=
      Fintype.sum_sum_type _
    _ ≤ (∑ f : FactorIndex n 0,β*factorThirdBudget*(∑ i ∈ factorSupport n 0 f,‖A i‖^2)*
        (∑ i ∈ factorSupport n 0 f,‖C i‖))+
        ∑ i : RootIndex n,(2048*Real.exp 3)*‖A i‖^2*‖C i‖ := by
      apply add_le_add
      · exact Finset.sum_le_sum (fun f _ => factor_third_local n hα0 hα8 hβ V B A C hB f)
      · exact Finset.sum_le_sum (fun i _ => haar_root_third n i B A C
          ((hB i).trans (by norm_num)))
    _ = _ := by
      simp only [mul_assoc,←Finset.mul_sum]


/-- The local third-response estimate controls the true score remainder
about any two points of the regular chart, including all contact terms. -/
theorem score_remainder_local (n : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (V : Field n) (b X C : Tangent n)
    (hb : ∀ i,‖b i‖ ≤ (1/66:ℝ)) (hX : ∀ i,‖X i‖ ≤ (1/66:ℝ)) :
    |fderiv ℝ (hamiltonian n β α V) X C-fderiv ℝ (hamiltonian n β α V) b C-
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) b (X-b) C| ≤
      β*factorThirdBudget*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖) := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+t • (X-b)) i‖ ≤ (1/66:ℝ) := by
    change ‖b i+t • (X i-b i)‖ ≤ _
    exact Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) ht
  let K := β*factorThirdBudget*(∑ f : FactorIndex n 0,
      (∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
    (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)
  have hK : 0 ≤ K := by
    have hβ0 : 0 ≤ β := by linarith only [hβ]
    have hM0 := factorThirdBudget_pos.le
    dsimp only [K]
    positivity
  have hh := Mettapedia.ProbabilityTheory.LocalConvexity.score_taylor_remainder_le
    (hamiltonian n β α V) b (X-b) C (K := K) hK
    (fun t ht => contDiffAt_hamiltonian_three n β α V _
      (fun i => (hseg t ht i).trans_lt (by linarith [Real.two_le_pi])))
    (fun t ht => hamiltonian_third_local n hα0 hα8 hβ V _ (X-b) C (hseg t ht))
  simpa only [add_sub_cancel,Pi.sub_apply] using hh

lemma factor_support_sum_le (n : ℕ) (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i) :
    (∑ f : FactorIndex n 0,∑ i ∈ factorSupport n 0 f,a i) ≤ 67*∑ i,a i := by
  let S : FactorIndex n 0 → Finset (RootIndex n) := factorSupport n 0
  change (∑ f,∑ i ∈ S f,a i) ≤ _
  calc
    _ = ∑ i : RootIndex n,∑ f : FactorIndex n 0,
        if i ∈ S f then a i else 0 := by
      rw [Finset.sum_comm]
      congr 1
      funext f
      simp
    _ = ∑ i : RootIndex n,
        (((univ : Finset (FactorIndex n 0)).filter (fun f => i ∈ S f)).card : ℝ)*a i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i : RootIndex n,67*a i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (ha i)
      have hi : ((univ : Finset (FactorIndex n 0)).filter (fun f => i ∈ S f)).card ≤ 67 := by
        simpa only [S,SU2WilsonAveragedRootedHistory.NoiseIndex,
          SU2WilsonAveragedRootedHistory.noiseIndexFintype] using factor_incidence_le n 0 i
      exact_mod_cast hi
    _ = _ := (Finset.mul_sum _ _ _).symm

def scoreRemainderBudget : ℝ := WilsonConditionalFluctuations.fluctuationEntropy*
  (33*67*factorThirdBudget+2048*Real.exp 3)

lemma scoreRemainderBudget_pos : 0 < scoreRemainderBudget := by
  have hF := WilsonConditionalFluctuations.fluctuationEntropy_pos
  have hM := factorThirdBudget_pos
  unfold scoreRemainderBudget
  positivity

private lemma mean_local_form_le (n : ℕ) (μ : Measure (Tangent n))
    (b C : Tangent n) {m a h : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hi : ∀ T : Finset (RootIndex n),Integrable (fun X => ∑ i ∈ T,‖X i-b i‖^2) μ)
    (hmean : ∀ T : Finset (RootIndex n),
      (∫ X,∑ i ∈ T,‖X i-b i‖^2 ∂μ) ≤ m*(T.card : ℝ)) :
    (∫ X,a*(∑ f : FactorIndex n 0,
      (∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      h*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖) ∂μ) ≤
        m*(33*67*a+h)*(∑ i : RootIndex n,‖C i‖) := by
  let S : FactorIndex n 0 → Finset (RootIndex n) := factorSupport n 0
  let D (T : Finset (RootIndex n)) (X : Tangent n) := ∑ i ∈ T,‖X i-b i‖^2
  have his (i : RootIndex n) : Integrable (fun X : Tangent n => ‖X i-b i‖^2) μ := by
    simpa only [Finset.sum_singleton] using hi {i}
  have hms (i : RootIndex n) : (∫ X : Tangent n,‖X i-b i‖^2 ∂μ) ≤ m := by
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one] using hmean {i}
  have hsf (f : FactorIndex n 0) : (∫ X,D (S f) X ∂μ) ≤ 33*m := by
    have hc : ((S f).card : ℝ) ≤ 33 := by exact_mod_cast card_factorSupport_le n 0 f
    exact (hmean (S f)).trans ((mul_le_mul_of_nonneg_left hc hm).trans_eq (mul_comm _ _))
  have hiff (f : FactorIndex n 0) : Integrable
      (fun X => D (S f) X*(∑ i ∈ S f,‖C i‖)) μ := (hi (S f)).mul_const _
  have hics (i : RootIndex n) : Integrable
      (fun X : Tangent n => ‖X i-b i‖^2*‖C i‖) μ := (his i).mul_const _
  change (∫ X,a*(∑ f,D (S f) X*(∑ i ∈ S f,‖C i‖))+
      h*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖) ∂μ) ≤ _
  rw [integral_add ((integrable_finsetSum _ (fun f _ => hiff f)).const_mul a)
      ((integrable_finsetSum _ (fun i _ => hics i)).const_mul h),integral_const_mul,
    integral_const_mul,integral_finsetSum _ (fun f _ => hiff f),
    integral_finsetSum _ (fun i _ => hics i)]
  simp only [integral_mul_const]
  calc
    _ ≤ a*(∑ f : FactorIndex n 0,(33*m)*(∑ i ∈ S f,‖C i‖))+
        h*(∑ i : RootIndex n,m*‖C i‖) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ ha
        exact Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right (hsf f)
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
      · apply mul_le_mul_of_nonneg_left _ hh
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hms i) (norm_nonneg _))
    _ = a*(33*m)*(∑ f : FactorIndex n 0,∑ i ∈ S f,‖C i‖)+
        h*m*(∑ i : RootIndex n,‖C i‖) := by simp only [←Finset.mul_sum,mul_assoc]
    _ ≤ a*(33*m)*(67*∑ i : RootIndex n,‖C i‖)+h*m*(∑ i : RootIndex n,‖C i‖) := by
      have hs : (∑ f : FactorIndex n 0,∑ i ∈ S f,‖C i‖) ≤ 67*∑ i : RootIndex n,‖C i‖ := by
        simpa only [S,SU2WilsonAveragedRootedHistory.NoiseIndex,
          SU2WilsonAveragedRootedHistory.noiseIndexFintype] using
          factor_support_sum_le n (fun i => ‖C i‖) (fun _ => norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl
    _ = _ := by ring

/-- A local score Taylor estimate and selected second moments give its
normalized absolute mean remainder under the very same Hamiltonian. -/
theorem chart_score_remainder_integral_le (n : ℕ) (H : Tangent n → ℝ)
    (hH : ∀ X,‖X‖ < (1/66:ℝ) → ContDiffAt ℝ 3 H X)
    (b C : Tangent n) (hb : ‖b‖ ≤ WilsonConditionalKinetic.calibratedRadius)
    (hstat : fderiv ℝ H b=0) {m a h : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hM : ∀ T : Finset (RootIndex n),
      (∫ X in Metric.closedBall 0 calibratedRadius,(∑ i ∈ T,‖X i-b i‖^2)*Real.exp (-H X)) /
        (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) ≤ m*(T.card : ℝ))
    (hTaylor : ∀ X,‖X‖ ≤ calibratedRadius →
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| ≤
        a*(∑ f : FactorIndex n 0,(∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*
          (∑ i ∈ factorSupport n 0 f,‖C i‖))+
        h*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| * Real.exp (-H X)) /
        (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) ≤
          m*(33*67*a+h)*(∑ i : RootIndex n,‖C i‖) := by
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let D (T : Finset (RootIndex n)) (X : Tangent n) := ∑ i ∈ T,‖X i-b i‖^2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmem : ∀ᵐ X ∂μ,X ∈ K :=
    (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_closedBall)
  have hnorm (X : Tangent n) (hX : X ∈ K) : ‖X‖ ≤ calibratedRadius := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
  obtain ⟨J,hJ,hJe⟩ := Mettapedia.ProbabilityTheory.LogConcave.exists_contDiff_extension_ball H
    (r := (calibratedRadius+1/66)/2) (R := 1/66)
    (by linarith only [calibratedRadius_pos])
    (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]) hH
  have he (X : Tangent n) (hX : ‖X‖ ≤ calibratedRadius) : J =ᶠ[𝓝 X] H :=
    hJe X (hX.trans_lt (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]))
  let R (X : Tangent n) := fderiv ℝ J X C-fderiv ℝ J b C-fderiv ℝ (fderiv ℝ J) b (X-b) C
  have hR : Continuous (fun X => |R X|) := by
    have hd := (hJ.fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).continuous
    have hs : Continuous (fun X => fderiv ℝ J X C) := hd.clm_apply continuous_const
    unfold R
    fun_prop
  have hReq (X : Tangent n) (hX : X ∈ K) :
      R X=fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C := by
    dsimp only [R]
    rw [(he X (hnorm X hX)).fderiv_eq,(he b hb).fderiv_eq,(he b hb).fderiv.fderiv_eq,hstat]
    simp only [_root_.zero_apply,sub_zero]
  have hiD (T : Finset (RootIndex n)) : Integrable (D T) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      (D T) (by unfold D;fun_prop) hK 1).integrable le_rfl
  have hmD (T : Finset (RootIndex n)) : (∫ X,D T X ∂μ) ≤ m*(T.card : ℝ) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact hM T
  let L (X : Tangent n) := a*(∑ f : FactorIndex n 0,
    D (factorSupport n 0 f) X*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      h*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)
  have hL : Continuous L := by unfold L D;fun_prop
  have hiR : Integrable (fun X => |R X|) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ hR hK 1).integrable le_rfl
  have hiL : Integrable L μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      L hL hK 1).integrable le_rfl
  have hRL : (∫ X,|R X| ∂μ) ≤ ∫ X,L X ∂μ := by
    apply integral_mono_ae hiR hiL
    filter_upwards [hmem] with X hX
    rw [hReq X hX]
    exact hTaylor X (hnorm X hX)
  have hfinal := hRL.trans (mean_local_form_le n μ b C hm ha hh hiD hmD)
  have heq : (∫ X,|R X| ∂μ) = ∫ X,
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with X hX
    rw [hReq X hX]
  rw [heq,Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg] at hfinal
  exact hfinal

/-- At the actual stationary minimum of the normalized regular conditional
law, the nonlinear score remainder has an absolute first moment bounded
by a counting-sum norm of the test direction. Constants precede the
coupling, volume and retained field. -/
theorem exists_centered_score_remainders (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : WilsonConditionalCenter.centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ WilsonConditionalCenter.centerConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      (∀ T : Finset (RootIndex n),
        (∫ X in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ T,‖X i-b i‖^2)*Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            WilsonConditionalFluctuations.fluctuationEntropy*(T.card : ℝ)/β) ∧
      ∀ C : Tangent n,
        (∫ X in Metric.closedBall 0 calibratedRadius,
          |fderiv ℝ (hamiltonian n β α V) X C-
            fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) b (X-b) C| *
            Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            scoreRemainderBudget*(∑ i : RootIndex n,‖C i‖) := by
  open Mettapedia.ProbabilityTheory in
  obtain ⟨b,hb,hb2,hstat,hmin,hM⟩ :=
    WilsonConditionalFluctuations.exists_centered_second_moments p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,hM,?_⟩
  intro C
  let H := hamiltonian n β α V
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hbn : ‖b‖ ≤ calibratedRadius := (pi_norm_le_iff_of_nonneg calibratedRadius_pos.le).mpr
    (fun i => (hb2 i).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2)))
  have hbsmall (i : RootIndex n) : ‖b i‖ ≤ (1/66:ℝ) :=
    ((norm_le_pi_norm b i).trans hbn).trans (min_le_left _ _)
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) : ContDiffAt ℝ 3 H X :=
    contDiffAt_hamiltonian_three n β α V X (fun i =>
      ((norm_le_pi_norm X i).trans hX.le).trans_lt (by linarith [Real.two_le_pi]))
  have hh := chart_score_remainder_integral_le n H hH b C hbn hstat
    (div_nonneg WilsonConditionalFluctuations.fluctuationEntropy_pos.le hβ0.le)
    (mul_nonneg hβ0.le factorThirdBudget_pos.le) (by positivity : 0 ≤ 2048*Real.exp 3)
    (fun T => (hM T).trans_eq (by ring))
    (fun X hX => by
      have hr := score_remainder_local n (by linarith only [hα4]) hα8 hβ1 V b X C hbsmall
        (fun i => ((norm_le_pi_norm X i).trans hX).trans (min_le_left _ _))
      simpa only [H,hstat,_root_.zero_apply,sub_zero] using hr)
  have hcoef : (WilsonConditionalFluctuations.fluctuationEntropy/β)*
      (33*67*(β*factorThirdBudget)+2048*Real.exp 3) ≤ scoreRemainderBudget := by
    unfold scoreRemainderBudget
    have hh : 1/β ≤ (1:ℝ) := (div_le_one hβ0).mpr hβ1
    have he : (WilsonConditionalFluctuations.fluctuationEntropy/β)*
        (33*67*(β*factorThirdBudget)+2048*Real.exp 3) =
      WilsonConditionalFluctuations.fluctuationEntropy*(33*67*factorThirdBudget)+
      (WilsonConditionalFluctuations.fluctuationEntropy*(2048*Real.exp 3))*(1/β) := by
      field_simp
    rw [he,mul_add]
    have hprod : (WilsonConditionalFluctuations.fluctuationEntropy*(2048*Real.exp 3))*(1/β) ≤
        WilsonConditionalFluctuations.fluctuationEntropy*(2048*Real.exp 3) :=
      mul_le_of_le_one_right
        (mul_nonneg WilsonConditionalFluctuations.fluctuationEntropy_pos.le
          (by positivity : 0 ≤ 2048*Real.exp 3)) hh
    exact add_le_add le_rfl hprod
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

/-- The linearized mean response is paid by the true score and its
absolute Taylor remainder, under one unchanged chart normalization. -/
theorem chart_linear_response_le (n : ℕ) (H : Tangent n → ℝ)
    (hH : ∀ X,‖X‖ < (1/66:ℝ) → ContDiffAt ℝ 1 H X) (b C : Tangent n)
    (hZ : 0 < ∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) {a r : ℝ}
    (hscore : |∫ X in Metric.closedBall 0 calibratedRadius,fderiv ℝ H X C*Real.exp (-H X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) ≤ a)
    (hrem : (∫ X in Metric.closedBall 0 calibratedRadius,
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| * Real.exp (-H X)) /
        (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) ≤ r) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (fderiv ℝ H) b (X-b) C*Real.exp (-H X)| /
        (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-H X)) ≤ a+r := by
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let Z := ∫ X in K,Real.exp (-H X)
  let L (X : Tangent n) := fderiv ℝ (fderiv ℝ H) b (X-b) C
  let R (X : Tangent n) := fderiv ℝ H X C-L X
  have hc (X : Tangent n) (hX : X ∈ K) : ContDiffAt ℝ 1 H X := hH X
    ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX : ‖X‖ ≤ calibratedRadius).trans_lt
      WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius)
  have hHc : ContinuousOn H K := fun X hX => (hc X hX).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (fderiv ℝ H) K := fun X hX =>
    ((hc X hX).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hL : Continuous L := by unfold L;fun_prop
  have hiL : IntegrableOn (fun X => L X*Real.exp (-H X)) K :=
    (hL.continuousOn.mul hHc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have hiS : IntegrableOn (fun X => fderiv ℝ H X C*Real.exp (-H X)) K :=
    ((hDc.clm_apply continuousOn_const).mul hHc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have he : (∫ X in K,R X*Real.exp (-H X)) =
      (∫ X in K,fderiv ℝ H X C*Real.exp (-H X))-(∫ X in K,L X*Real.exp (-H X)) := by
    simp only [R,sub_mul]
    exact integral_sub hiS hiL
  have hn : |∫ X in K,R X*Real.exp (-H X)| ≤ ∫ X in K,|R X| * Real.exp (-H X) := by
    have hh := norm_integral_le_integral_norm (μ := volume.restrict K) (fun X => R X*Real.exp (-H X))
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using hh
  calc
    _ = |(∫ X in K,fderiv ℝ H X C*Real.exp (-H X))-
        (∫ X in K,R X*Real.exp (-H X))|/Z := by congr 2;linarith only [he]
    _ ≤ (|∫ X in K,fderiv ℝ H X C*Real.exp (-H X)|+
        ∫ X in K,|R X| * Real.exp (-H X))/Z :=
      div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl hn)) hZ.le
    _ = |∫ X in K,fderiv ℝ H X C*Real.exp (-H X)|/Z+
        (∫ X in K,|R X| * Real.exp (-H X))/Z := add_div _ _ _
    _ ≤ a+r := add_le_add hscore hrem

def meanScoreBiasBudget : ℝ :=
  WilsonConditionalFluctuations.boundaryScoreBudget+scoreRemainderBudget

lemma meanScoreBiasBudget_pos : 0 < meanScoreBiasBudget :=
  add_pos WilsonConditionalFluctuations.boundaryScoreBudget_pos scoreRemainderBudget_pos

/-- The Hessian applied to the actual mean displacement has a uniform
counting-sum dual bound. This pays both the finite-boundary score and the
true nonlinear Taylor remainder; neither is silently set to zero. -/
theorem exists_centered_linear_response_bias (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : WilsonConditionalCenter.centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ WilsonConditionalCenter.centerConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      (∀ T : Finset (RootIndex n),
        (∫ X in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ T,‖X i-b i‖^2)*Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            WilsonConditionalFluctuations.fluctuationEntropy*(T.card : ℝ)/β) ∧
      (∀ C : Tangent n,
        (∫ X in Metric.closedBall 0 calibratedRadius,
          |fderiv ℝ (hamiltonian n β α V) X C-
            fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) b (X-b) C| *
            Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            scoreRemainderBudget*(∑ i : RootIndex n,‖C i‖)) ∧
      ∀ C : Tangent n,
        |∫ X in Metric.closedBall 0 calibratedRadius,
          fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) b (X-b) C*
            Real.exp (-hamiltonian n β α V X)| /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            meanScoreBiasBudget*(∑ i : RootIndex n,‖C i‖) := by
  obtain ⟨b,hb,hb2,hstat,hmin,hM,hR⟩ := exists_centered_score_remainders p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,hM,hR,?_⟩
  intro C
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (hamiltonian n β α V) X :=
    (WilsonConditionalCenter.contDiffAt_hamiltonian n β α V X (by norm_num : (0:ℝ) ≤ 1/66)
      le_rfl (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  have hbn : ‖b‖ ≤ calibratedRadius/2 := (pi_norm_le_iff_of_nonneg
    (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hS := WilsonConditionalFluctuations.normalized_score_le n hα4 hα8 hp
    ((le_max_left _ _).trans hβ) hlarge V hV b hbn hstat C
  have hh := chart_linear_response_le n (hamiltonian n β α V) hH b C
    (WilsonConditionalFluctuations.chart_partition_pos n β α V) hS (hR C)
  exact hh.trans_eq (by unfold meanScoreBiasBudget;ring)

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird
