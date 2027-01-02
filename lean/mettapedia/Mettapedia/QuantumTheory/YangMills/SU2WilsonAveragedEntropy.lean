import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLocalHistory
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer

/-!
# Global normalizer control before volume and the remaining Haar entropy

The actual radial normalizer remainder is paid by
`(16+2 kernelCorrection(s)) (1-r)` for every `0 <= r <= 1`, including
zero path means. Summed over the actual Wilson field, its coefficient is
`A(s) = 1024 (16+2 kernelCorrection(s))` times fine Wilson action.

The extensive classical history theorem then pays all intermediate bare
actions with an explicit depth-dependent amplification `R_j(alpha)`:
`R_0=1`, `R_(j+1)=1+(1+1/kappa(alpha))*R_j`.
No bound independent of depth is asserted for this amplification.

For `alpha > 0`, `epsilon > 0` and fixed finite depth, the explicit
`normalizerThreshold` precedes every volume, retained field and actual
history. Above it,

`beta H_alpha <= historyCost <= beta (1+epsilon) H_alpha`.

The integral of the unchanged normalized kernels therefore lies between
the two displayed classical product-Haar history integrals. This controls
the full kernel normalizers with a threshold before volume. It does not
cancel the identity-reference vacuum entropy or prove a normalized
free-energy lower bound. All generated measures remain the existing ones.

At zero fine action the rooted fine field is the canonical reference lift
of its actual ordered coarse product. A zero-cost soft step fixes that
rooted field to the reference lift of the supplied retained field. For
positive alpha and beta, the full finite-parameter history cost has exactly
the classical zero locus. This gives zero-state geometry; no Haar Laplace
prefactor or background-uniform entropy comparison is inferred.

The global rooted distance to the supplied coarse reference is at most
`65536 S_fine + 32 softPenalty`. For positive alpha it is paid by
`(65536+32/alpha) classicalAction`, before volume and both fields. This
comparison includes zero and small path means and leaves the implementing
full-cell average and its exact normalized kernel unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropy
open SU2WilsonAveragedHessian SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedNormalizer SU2WilsonAveragedStability SU2WilsonAveragedLaplace SU2WilsonAveragedBlock
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedPaths SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor

/-! ## All-center kernel corrections -/

lemma radialRemainder_le_kernelCorrection {s r : ℝ} (hs : 0≤s) (hr : 0≤r) :
    radialRemainder s r≤kernelCorrection s := by
  have h:=log_Z_le hs (r • (1:ℍ))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,norm_one,mul_one] at h
  change Real.log (radialZ s r)≤s*r at h
  unfold radialRemainder kernelCorrection
  simp only [radialZ,one_smul] at h ⊢
  linarith only [h]

/-- A curvature payment valid even at a zero path mean. -/
theorem radialRemainder_global_le {s r : ℝ} (hs : 0≤s) (hr0 : 0≤r) (hr1 : r≤1) :
    radialRemainder s r≤(16+2*kernelCorrection s)*(1-r) := by
  have hk:=kernelCorrection_nonneg hs
  by_cases hh : (1/2:ℝ)≤r
  · have h:=radialRemainder_le hs hh hr1
    have hp:=mul_nonneg (by linarith only [hk] : 0≤2*kernelCorrection s) (sub_nonneg.mpr hr1)
    nlinarith only [h,hp]
  · have h:=radialRemainder_le_kernelCorrection hs hr0
    have hp:=mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hh)) hk
    have hd : 0≤1-r:=sub_nonneg.mpr hr1
    nlinarith only [h,hp,hd]

def globalNormalizerCoefficient (s : ℝ) : ℝ:=1024*(16+2*kernelCorrection s)
lemma globalNormalizerCoefficient_nonneg {s : ℝ} (hs : 0≤s) : 0≤globalNormalizerCoefficient s := by
  have h:=kernelCorrection_nonneg hs
  unfold globalNormalizerCoefficient
  positivity

theorem sum_radialRemainder_global_le {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,radialRemainder s ‖mean U l‖)≤
      globalNormalizerCoefficient s*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have hc : 0≤16+2*kernelCorrection s:=by nlinarith only [kernelCorrection_nonneg hs]
  calc
    _≤∑l : Link 4 n,(16+2*kernelCorrection s)*meanDefect U l:=sum_le_sum (fun l _=>
      (radialRemainder_global_le hs (norm_nonneg _) (norm_mean_le U l)).trans
        (mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect U l) hc))
    _=(16+2*kernelCorrection s)*∑l : Link 4 n,meanDefect U l:=(mul_sum ..).symm
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left (sum_meanDefect_le U) hc
      exact h.trans_eq (by unfold globalNormalizerCoefficient;ring)

theorem jointCost_error_global {n : ℕ} {β α : ℝ} (hs : 0≤α*β)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    0≤jointCost β α V U-β*classicalAction α V U ∧
      jointCost β α V U-β*classicalAction α V U≤
        globalNormalizerCoefficient (α*β)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  rw [jointCost_sub_classicalAction]
  exact ⟨sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le U l)),sum_radialRemainder_global_le hs U⟩

theorem historyCost_error_global (n : ℕ) {β α : ℝ} (hs : 0≤α*β) :
    ∀j (V : SU2WilsonAveragedBlock.Field n) (h : SU2WilsonAveragedLaplace.History n j),
      0≤SU2WilsonAveragedLaplace.historyCost n j β α (V,h)-
        β*SU2WilsonAveragedLaplace.historyAction n j α (V,h) ∧
      SU2WilsonAveragedLaplace.historyCost n j β α (V,h)-
        β*SU2WilsonAveragedLaplace.historyAction n j α (V,h)≤
          globalNormalizerCoefficient (α*β)*historyCurvatureSum n j h := by
  intro j
  induction j with
  | zero=>
    intro V U
    rw [SU2WilsonAveragedLaplace.historyCost_zero]
    exact jointCost_error_global hs V U
  | succ j ih=>
    intro V h
    have hi:=ih V h.2
    have ht:=jointCost_error_global hs (SU2WilsonAveragedLaplace.finestField n j h.2) h.1
    rw [SU2WilsonAveragedLaplace.historyCost_succ,SU2WilsonAveragedLaplace.historyAction_succ]
    constructor
    · nlinarith only [hi.1,ht.1]
    · dsimp only [historyCurvatureSum]
      simp only [scaleIndex] at ht hi ⊢
      nlinarith only [hi.2,ht.2]

/-! ## Curvature budgets through actual histories -/

/-- An explicit depth-dependent budget, independent of volume and all fields. -/
def curvatureAmplification (α : ℝ) : ℕ → ℝ
  | 0=>1
  | j+1=>1+(1+1/localHistoryCoercivity α)*curvatureAmplification α j

attribute [local irreducible] localHistoryCoercivity

lemma curvatureAmplification_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<curvatureAmplification α j := by
  have hk:=localHistoryCoercivity_pos hα
  induction j with
  | zero=>norm_num [curvatureAmplification]
  | succ j ih=>rw [curvatureAmplification];positivity

/-- The already proved extensive comparison pays every intermediate bare action. -/
theorem historyCurvatureSum_le_historyAction {α : ℝ} (hα : 0<α) (n : ℕ) :
    ∀j (p : Field n × History n j),
      historyCurvatureSum n j p.2≤curvatureAmplification α j*historyAction n j α p := by
  have hk:=localHistoryCoercivity_pos hα
  intro j
  induction j with
  | zero=>
    intro p
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) p.2≤
      1*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) p.2+α*historyPenalty n 0 p)
    have hn:=mul_nonneg hα.le (historyPenalty_nonneg n 0 p)
    linarith only [hn]
  | succ j ih=>
    intro p
    let S:=SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1
    let T:=SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2.2)
    let Pn:=softPenalty (finestField n j p.2.2) p.2.1
    let Po:=historyPenalty n j (p.1,p.2.2)
    let H:=historyAction n (j+1) α p
    let Ht:=historyAction n j α (p.1,p.2.2)
    have hnS : 0≤S:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _
    have hnPn : 0≤Pn:=softPenalty_nonneg _ _
    have hnPo : 0≤Po:=historyPenalty_nonneg n j (p.1,p.2.2)
    have he : H=S+α*Pn+α*Po:=by dsimp only [H,historyAction,historyPenalty,ContinuousMap.coe_mk,S,Pn,Po,finestField];ring
    have het : Ht=T+α*Po:=rfl
    have hs : localHistoryCoercivity α*T≤S+α*Pn:=
      historyAction_extensive_lower hα (scaleIndex n (j+1)) 0 (finestField n j p.2.2,p.2.1)
    have hprod:=mul_nonneg hα.le hnPo
    have hSn:=mul_nonneg hα.le hnPn
    have hS : S≤H:=by nlinarith only [he,hprod,hSn]
    have hT0 : localHistoryCoercivity α*T≤H:=by nlinarith only [he,hs,hprod]
    have hT : T≤H/localHistoryCoercivity α:=(le_div_iff₀ hk).mpr (by nlinarith only [hT0])
    rw [div_eq_mul_inv] at hT
    have htail : Ht≤(1+1/localHistoryCoercivity α)*H:=by
      rw [one_div]
      nlinarith only [hT,het,he,hnS,hSn]
    have hcurv:=ih (p.1,p.2.2)
    have hpaid:=mul_le_mul_of_nonneg_left htail (curvatureAmplification_pos hα j).le
    change historyCurvatureSum n j p.2.2≤curvatureAmplification α j*Ht at hcurv
    change S+historyCurvatureSum n j p.2.2≤curvatureAmplification α (j+1)*H
    rw [curvatureAmplification]
    nlinarith only [hcurv,hpaid,hS]

/-! ## A coupling threshold before volume -/

def normalizerThreshold (α ε : ℝ) (j : ℕ) : ℝ:=
  max (32768*curvatureAmplification α j/ε)
    (correctionThreshold α (ε/(4096*curvatureAmplification α j)))

lemma globalNormalizerCoefficient_le_of_threshold {α ε β : ℝ} (hα : 0<α) (hε : 0<ε)
    (j : ℕ) (hβ : normalizerThreshold α ε j≤β) :
    0<β ∧ globalNormalizerCoefficient (α*β)*curvatureAmplification α j≤β*ε := by
  let R:=curvatureAmplification α j
  let δ:=ε/(4096*R)
  have hR : 0<R:=curvatureAmplification_pos hα j
  have hδ : 0<δ:=div_pos hε (by positivity)
  have hth : correctionThreshold α δ≤β:=(le_max_right _ _).trans hβ
  obtain ⟨hb,hc⟩:=kernelCorrection_le_of_threshold hα.le hδ hth
  have hlin : 32768*R≤β*ε:=
    (div_le_iff₀ hε).mp ((le_max_left _ _).trans hβ)
  have hcp:=mul_le_mul_of_nonneg_right hc hR.le
  have he : (β*δ)*R=β*ε/4096:=by dsimp only [δ];field_simp
  rw [he] at hcp
  refine ⟨hb,?_⟩
  change globalNormalizerCoefficient (α*β)*R≤β*ε
  unfold globalNormalizerCoefficient
  nlinarith only [hlin,hcp]

/-- At every fixed depth, the threshold precedes every volume and all actual histories. -/
theorem historyCost_multiplicative {α ε β : ℝ} (hα : 0<α) (hε : 0<ε)
    (j : ℕ) (hβ : normalizerThreshold α ε j≤β) :
    0<β ∧ ∀ (n : ℕ) (V : Field n) (h : History n j),
      β*historyAction n j α (V,h)≤historyCost n j β α (V,h) ∧
      historyCost n j β α (V,h)≤β*(1+ε)*historyAction n j α (V,h) := by
  obtain ⟨hb,hcoef⟩:=globalNormalizerCoefficient_le_of_threshold hα hε j hβ
  refine ⟨hb,?_⟩
  intro n V h
  have hs : 0≤α*β:=mul_nonneg hα.le hb.le
  have he:=historyCost_error_global n hs j V h
  have hcurv:=historyCurvatureSum_le_historyAction hα n j (V,h)
  have hH:=historyAction_nonneg n j hα.le (V,h)
  have hpaid : historyCost n j β α (V,h)-β*historyAction n j α (V,h)≤
      β*ε*historyAction n j α (V,h) := by
    calc
      _≤globalNormalizerCoefficient (α*β)*historyCurvatureSum n j h:=he.2
      _≤globalNormalizerCoefficient (α*β)*(curvatureAmplification α j*historyAction n j α (V,h)):=
        mul_le_mul_of_nonneg_left hcurv (globalNormalizerCoefficient_nonneg hs)
      _=(globalNormalizerCoefficient (α*β)*curvatureAmplification α j)*historyAction n j α (V,h):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hcoef hH
  exact ⟨by linarith only [he.1],by nlinarith only [hpaid]⟩

/-- The exact normalized-kernel integral lies between two classical Haar-history integrals.
This does not cancel the identity-reference vacuum entropy. -/
theorem relativeDensity_classical_sandwich {α ε β : ℝ} (hα : 0<α) (hε : 0<ε)
    (j : ℕ) (hβ : normalizerThreshold α ε j≤β) (n : ℕ) (V : Field n) :
    (∫h : History n j,Real.exp (-(β*(1+ε))*historyAction n j α (V,h)) ∂historyMeasure n j)≤
        relativeDensity n j β α V ∧
      relativeDensity n j β α V≤
        ∫h : History n j,Real.exp (-β*historyAction n j α (V,h)) ∂historyMeasure n j := by
  have hcost:=(historyCost_multiplicative hα hε j hβ).2 n V
  rw [←integral_exp_neg_historyCost]
  constructor
  · apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    intro h
    apply Real.exp_le_exp.mpr
    nlinarith only [(hcost h).2]
  · apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    intro h
    apply Real.exp_le_exp.mpr
    nlinarith only [(hcost h).1]

/-! ## Exact zero-cost states -/

lemma potential_zero_iff (q : SU2) : potential q=0 ↔ q=1 := by
  constructor
  · intro hq
    have h:=norm_quaternion_sub_one_sq q
    rw [hq,mul_zero] at h
    have hn : quaternion q-1=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    apply quaternion_injective
    simpa only [quaternion_one] using sub_eq_zero.mp hn
  · rintro rfl
    have h:=norm_quaternion_sub_one_sq (1:SU2)
    simp only [quaternion_one,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h
    linarith only [h]

/-- Flat fine fields have one rooted representative for each actual coarse ordered product. -/
theorem zero_action_gaugeFix {n : ℕ} (U : Field (doubleIndex n))
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0) :
    gaugeFix U=referenceLift (blockField U) := by
  have hp (p : Plaquette 4 (doubleIndex n)) : potential (holonomy (fun i=>U (linkAt p i)))≤0:=by
    have h:=SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction (doubleIndex n) U p
    rwa [hS] at h
  have hr:=relativeLink_le U (ε:=0) (by norm_num) hp
  funext l
  have he : potential (gaugeFix U l*(referenceLift (blockField U) l)⁻¹)=0:=
    le_antisymm (by simpa only [mul_zero,relativeLink] using hr l) (potential_bounds _).1
  exact mul_inv_eq_one.mp ((potential_zero_iff _).mp he)

/-- Actual path averaging introduces no additional flat center modulus. -/
theorem zero_action_mean {n : ℕ} (U : Field (doubleIndex n))
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0) (l : Link 4 n) :
    mean U l=quaternion (blockField U l) := by
  have hrow:=sum_meanDefect_le U
  rw [hS,mul_zero] at hrow
  have hsingle:=single_le_sum (s:=(univ : Finset (Link 4 n))) (f:=meanDefect U)
    (a:=l) (fun k _=>meanDefect_nonneg U k) (mem_univ l)
  have hd : meanDefect U l=0:=le_antisymm (hsingle.trans hrow) (meanDefect_nonneg U l)
  have hpair : pairing (blockField U l) (mean U l)=1:=by unfold meanDefect at hd;linarith only [hd]
  have hM : ‖mean U l‖^2≤1:=by nlinarith only [norm_mean_le U l,norm_nonneg (mean U l)]
  have hchord : ‖mean U l-quaternion (blockField U l)‖^2≤0 := by
    rw [norm_sub_sq_real,norm_quaternion,one_pow,real_inner_comm]
    change ‖mean U l‖^2-2*pairing (blockField U l) (mean U l)+1≤0
    rw [hpair]
    linarith only [hM]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hchord (sq_nonneg _))))

/-- A zero-cost actual soft step fixes the whole rooted fine field, not only its average. -/
theorem classicalAction_zero_rigidity {α : ℝ} (hα : 0<α) {n : ℕ}
    (V : Field n) (U : Field (doubleIndex n)) (hH : classicalAction α V U=0) :
    gaugeFix U=referenceLift V ∧ ∀l : Link 4 n,mean U l=quaternion (V l) := by
  have hS0:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  have hP0:=softPenalty_nonneg V U
  unfold classicalAction at hH
  have hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0:=by nlinarith only [hH,hS0,hP0,hα]
  have hP : softPenalty V U=0:=by nlinarith only [hH,hS0,hP0,hα]
  have hmean:=zero_action_mean U hS
  have hb : blockField U=V := by
    funext l
    have hg:=single_le_sum (s:=(univ : Finset (Link 4 n))) (f:=softGap V U)
      (a:=l) (fun k _=>softGap_nonneg V U k) (mem_univ l)
    change softGap V U l≤softPenalty V U at hg
    rw [hP] at hg
    have he : softGap V U l=0:=le_antisymm hg (softGap_nonneg V U l)
    unfold softGap at he
    rw [hmean l,norm_quaternion,pairing_quaternion] at he
    have hp : potential (blockField U l*(V l)⁻¹)=0:=by linarith only [he]
    exact mul_inv_eq_one.mp ((potential_zero_iff _).mp hp)
  exact ⟨by rw [←hb];exact zero_action_gaugeFix U hS,by simpa only [hb] using hmean⟩

/-- Exact finite-parameter zero loci agree; kernel normalizers add no zero-cost states. -/
theorem historyCost_zero_iff {α β : ℝ} (hα : 0<α) (hβ : 0<β)
    (n j : ℕ) (p : Field n × History n j) :
    historyCost n j β α p=0 ↔ historyAction n j α p=0 := by
  have he:=historyCost_error_global n (mul_nonneg hα.le hβ.le) j p.1 p.2
  have hcurv:=historyCurvatureSum_le_historyAction hα n j p
  have hH:=historyAction_nonneg n j hα.le p
  constructor
  · intro hc
    rw [hc] at he
    nlinarith only [he.1,hH,hβ]
  · intro hH0
    rw [hH0,mul_zero] at he
    rw [hH0,mul_zero] at hcurv
    have hC0:=globalNormalizerCoefficient_nonneg (mul_nonneg hα.le hβ.le)
    have hp:=mul_nonneg hC0 (neg_nonneg.mpr hcurv)
    nlinarith only [he.1,he.2,hp]

/-! ## Global rooted fluctuation distance -/

lemma coarsePotential_le_defect_softGap {n : ℕ} (U : Field (doubleIndex n)) (V : Field n) (l : Link 4 n) :
    potential (blockField U l*(V l)⁻¹)≤3*meanDefect U l+2*softGap V U l := by
  let B:=quaternion (blockField U l)
  let M:=mean U l
  let v:=quaternion (V l)
  have hM0 : 0≤‖M‖:=norm_nonneg _
  have hM1 : ‖M‖≤1:=norm_mean_le U l
  have hM2 : ‖M‖^2≤1:=by nlinarith only [hM0,hM1]
  have hBM : ‖B-M‖^2≤2*meanDefect U l := by
    rw [norm_sub_sq_real,norm_quaternion,one_pow]
    change 1-2*pairing (blockField U l) M+‖M‖^2≤2*meanDefect U l
    unfold meanDefect
    dsimp only [M]
    nlinarith only [hM2]
  have hMV : ‖M-v‖^2≤meanDefect U l+2*softGap V U l := by
    rw [norm_sub_sq_real,norm_quaternion,one_pow,real_inner_comm]
    change ‖M‖^2-2*pairing (V l) M+1≤meanDefect U l+2*softGap V U l
    have hn:=norm_defect_le_meanDefect U l
    have hsq : (1-‖M‖)^2≤1-‖M‖:=by nlinarith only [hM0,hM1]
    unfold softGap
    dsimp only [M] at *
    nlinarith only [hn,hsq]
  have ht : ‖B-v‖≤‖B-M‖+‖M-v‖:=dist_triangle B M v |> (by simpa only [dist_eq_norm] using ·)
  have hsq:= (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
  have hc : ‖B-v‖^2≤2*‖B-M‖^2+2*‖M-v‖^2:=by
    nlinarith only [hsq,sq_nonneg (‖B-M‖-‖M-v‖)]
  have he:=norm_quaternion_sub_one_sq (blockField U l*(V l)⁻¹)
  rw [norm_relative_chord] at he
  change ‖B-v‖^2=2*potential (blockField U l*(V l)⁻¹) at he
  nlinarith only [hBM,hMV,hc,he]

lemma sum_coarsePotential_le {n : ℕ} (U : Field (doubleIndex n)) (V : Field n) :
    (∑l : Link 4 n,potential (blockField U l*(V l)⁻¹))≤
      3072*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+2*softPenalty V U := by
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>coarsePotential_le_defect_softGap U V l)
  simp only [sum_add_distrib,←mul_sum] at h
  have hm:=sum_meanDefect_le U
  change _≤3072*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+2*(∑l : Link 4 n,softGap V U l)
  nlinarith only [h,hm]

/-- Rooted distance is a comparison quantity for the unchanged full-cell averaged kernel. -/
def rootedDistance {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) : ℝ:=
  ∑e : Link 4 (doubleIndex n),potential (gaugeFix U e*(referenceLift V e)⁻¹)

/-- A global nonlinear conditional distance estimate, including every path mean. -/
theorem rootedDistance_le_classical {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    rootedDistance V U≤65536*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+32*softPenalty V U := by
  have hp (e : Link 4 (doubleIndex n)) :
      potential (gaugeFix U e*(referenceLift V e)⁻¹)≤
        2*(relativeLink U e+potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)) := by
    have h:=seminorm_triangle length (gaugeFix U e) (referenceLift (blockField U) e) (referenceLift V e)
    have hsq:=(sq_le_sq₀ (apply_nonneg length _) (add_nonneg (apply_nonneg length _) (apply_nonneg length _))).mpr h
    have hcross:=sq_nonneg (length (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)-
      length (referenceLift (blockField U) e*(referenceLift V e)⁻¹))
    simp only [length_sq_potential] at hsq hcross
    change _≤2*(potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)+_)
    have hab:=length_sq_potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)
    have hbc:=length_sq_potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)
    nlinarith only [hsq,hcross,hab,hbc]
  have hs:=sum_le_sum (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>hp e)
  simp only [sum_add_distrib,←mul_sum] at hs
  have hl : (∑e : Link 4 (doubleIndex n),potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹))=
      8*∑l : Link 4 n,potential (blockField U l*(V l)⁻¹) := by
    have he : (fun e : Link 4 (doubleIndex n)=>referenceLift (blockField U) e*(referenceLift V e)⁻¹)=
        referenceLift (blockField U*V⁻¹) := by
      rw [referenceLift_mul,referenceLift_inv]
      rfl
    rw [show (fun e : Link 4 (doubleIndex n)=>potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹))=
        (fun e=>potential ((referenceLift (blockField U*V⁻¹)) e)) by rw [←he],sum_referenceLift]
    · rfl
    · exact (potential_zero_iff (1:SU2)).mpr rfl
  rw [hl] at hs
  have hr:=sum_relativeLink_le U
  have hc:=sum_coarsePotential_le U V
  have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  change rootedDistance V U≤_ at hs
  nlinarith only [hs,hr,hc,hS]

/-- The distance coefficient is chosen before volume, retained field and fine field. -/
theorem rootedDistance_le_action {α : ℝ} (hα : 0<α) {n : ℕ}
    (V : Field n) (U : Field (doubleIndex n)) :
    rootedDistance V U≤(65536+32/α)*classicalAction α V U := by
  have h:=rootedDistance_le_classical V U
  have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  have hP:=softPenalty_nonneg V U
  have h1:=mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤32) hα.le) hS
  have h2:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤65536) hα.le) hP
  unfold classicalAction
  have he : (65536+32/α)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+α*softPenalty V U)=
      65536*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+32*softPenalty V U+
        (32/α)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+65536*α*softPenalty V U := by
    field_simp
    ring
  rw [he]
  linarith only [h,h1,h2]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropy
