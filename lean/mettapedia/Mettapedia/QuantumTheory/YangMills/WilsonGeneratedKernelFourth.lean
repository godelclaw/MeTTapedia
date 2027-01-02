import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedInputFisher
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreRemainder

/-!
# Fourth center response under the generated Wilson law

The fourth derivative of the actual normalized SU(2) kernel cost along a
linear quaternion center is its fourth cumulant, including all three
pairings. The existing annulus derivative estimate and source-marked
physical curvature moments give complete-group bounds under the full first
generated Wilson marginal, including zero path means.

Write H for the fixed source entropy, r for `curvatureRate`, and K for
`kernelFourthBudget`. The explicit constants are
M4=((512 H)^4+384)/r^4 and C4=9 K+14*512^4*8^4*M4.
For beta >= 1, first width s >= 4 beta, and next width 0 <= u <= 8 beta,
the source-marked absolute fourth center response is at most
C4*beta*b*exp(H*card T) when norm(D)^4 <= b. Finite products have the
linear sum of these row budgets. At the frozen next width u=4 beta the
averaged conditional fourth cumulant is at most
C4*b*exp(H*card T)/(256*beta^3).

All constants precede volume, source sets, reference index, directions and
retained output fields. The reference index is not nonlinear history depth.
The first generated prior and its normalization are unchanged. A conditional
cumulant average is not the cumulant of the joint law: even for conditionally
centered marks the latter includes three times the variance of the
conditional variance. Nonlinear center paths have additional derivative
contacts. Prior-score correlations, fixed-retained-background reserves,
collar/completed-reference normalization and iteration remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion ContDiff Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedKernelFourth
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonBlockElimination WilsonBoundaryResponse WilsonKernelGlobalJets
open SU2WilsonAveragedClassical WilsonCurrentScoreRemainder

def rowFourth (s : ℝ) (q d : ℍ) : ℝ :=
  s^4*fourthCumulant volume (weight s q) (pairingMark d) (pairingMark d) (pairingMark d) (pairingMark d)

lemma covariance_line_derivative (s : ℝ) (q d : ℍ) (t : ℝ) :
    HasDerivAt (fun r=>covariance volume (weight s (q+r • d)) (pairingMark d) (pairingMark d))
      (s*thirdCumulant volume (weight s (q+t • d)) (pairingMark d) (pairingMark d) (pairingMark d)) t :=by
  have hc : Continuous (fun z : ℝ×SU2=>pairingMark d z.2):=by unfold pairingMark pairing;fun_prop
  have h:=hasDerivAt_covariance volume (-s) (fun r=>weight s (q+r • d))
    (fun _=>pairingMark d) (fun _=>pairingMark d) (fun _=>pairingMark d)
    (fun _=>0) (fun _=>0) (continuous_weight_line s q d) hc hc hc continuous_const continuous_const
    (hasDerivAt_weight_line s q d) (fun _ _=>hasDerivAt_const _ _) (fun _ _=>hasDerivAt_const _ _) t (weight_pos _ _)
  simpa [covariance,expectation] using h

lemma third_line_derivative (s : ℝ) (q d : ℍ) (t : ℝ) :
    HasDerivAt (fun r=>thirdCumulant volume (weight s (q+r • d)) (pairingMark d) (pairingMark d) (pairingMark d))
      (s*fourthCumulant volume (weight s (q+t • d)) (pairingMark d) (pairingMark d) (pairingMark d) (pairingMark d)) t :=by
  have hc : Continuous (fun z : ℝ×SU2=>pairingMark d z.2):=by unfold pairingMark pairing;fun_prop
  have h:=hasDerivAt_thirdCumulant volume (-s) (fun r=>weight s (q+r • d))
    (fun _=>pairingMark d) (fun _=>pairingMark d) (fun _=>pairingMark d) (fun _=>pairingMark d)
    (fun _=>0) (fun _=>0) (fun _=>0) (continuous_weight_line s q d) hc hc hc hc
    continuous_const continuous_const continuous_const (hasDerivAt_weight_line s q d)
    (fun _ _=>hasDerivAt_const _ _) (fun _ _=>hasDerivAt_const _ _)
    (fun _ _=>hasDerivAt_const _ _) t (weight_pos _ _)
  have hz (W F G : C(SU2,ℝ)) : thirdCumulant volume W 0 F G=0:=by
    simp [thirdCumulant,thirdMoment,expectation]
  have hz' (W F G : C(SU2,ℝ)) : thirdCumulant volume W F 0 G=0:=by
    simp [thirdCumulant,thirdMoment,expectation]
  have hz'' (W F G : C(SU2,ℝ)) : thirdCumulant volume W F G 0=0:=by
    simp [thirdCumulant,thirdMoment,expectation]
  simpa only [hz,hz',hz'',zero_add,add_zero,neg_mul,sub_neg_eq_add] using h

lemma contDiff_cost (s : ℝ) (v : SU2) :
    ContDiff ℝ ω (fun a : ℍ=>relativeKernelCost s a v) :=by
  have he : (fun a : ℍ=>relativeKernelCost s a v)=fun a=>Real.log (Z s a)-s*pairing v a+Real.log (rho s 1 1) :=by
    funext a
    dsimp only [relativeKernelCost,rho]
    rw [Real.log_div (weight_pos s a v).ne' (Z_pos s a).ne']
    simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
    ring
  rw [he]
  exact ((SU2WilsonAveragedStein.contDiff_Z s).log (fun a=>(Z_pos s a).ne')).sub
    (contDiff_const.mul (innerSL ℝ (quaternion v)).contDiff) |>.add contDiff_const

lemma cost_fourth_cumulant (s : ℝ) (q d : ℍ) (v : SU2) :
    iteratedFDeriv ℝ 4 (fun a : ℍ=>relativeKernelCost s a v) q (fun _ : Fin 4=>d)=rowFourth s q d :=by
  let F : ℍ→ℝ:=fun a=>relativeKernelCost s a v
  have hF : ContDiff ℝ ω F :=contDiff_cost s v
  let f : ℝ→ℝ:=fun t=>F (q+t • d)
  have h2 : deriv (deriv f)=fun t=>s^2*covariance volume (weight s (q+t • d)) (pairingMark d) (pairingMark d) :=by
    funext t
    have he:=Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq F hF q d t 2
    simpa only [F,f,iteratedDeriv_succ,iteratedDeriv_zero,iteratedFDeriv_two_apply,
      relativeKernelCost_hessian,logZ_hessian] using he
  have h3 : deriv (deriv (deriv f))=fun t=>s^3*thirdCumulant volume (weight s (q+t • d))
      (pairingMark d) (pairingMark d) (pairingMark d) :=by
    rw [h2]
    funext t
    convert! ((covariance_line_derivative s q d t).const_mul (s^2)).deriv using 1; ring
  have he:=Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq F hF q d 0 4
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,zero_smul,add_zero] at he
  rw [←he,h3]
  change deriv (fun t=>s^3*thirdCumulant volume (weight s (q+t • d))
    (pairingMark d) (pairingMark d) (pairingMark d)) 0=rowFourth s q d
  convert! ((third_line_derivative s q d 0).const_mul (s^3)).deriv using 1
  simp only [zero_smul,add_zero,rowFourth]
  ring

theorem rowFourth_global (s : ℝ) (q d : ℍ) :
    |rowFourth s q d|≤14*s^4*‖d‖^4 :=by
  have hc:=WilsonCumulantVariance.abs_fourthCumulant_self_le volume (weight s q) (pairingMark d)
    (weight_pos _ _) (norm_nonneg d) (fun v=>abs_pairing_le v d)
  have hv:=abs_covariance_le (volume : Measure SU2) (weight s q) (pairingMark d) (pairingMark d)
    (weight_pos _ _) (norm_nonneg d) (norm_nonneg d) (fun v=>abs_pairing_le v d) (fun v=>abs_pairing_le v d)
  have hm:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) (by positivity : (0:ℝ)≤7*‖d‖^2)
  have hfin : |fourthCumulant volume (weight s q) (pairingMark d) (pairingMark d) (pairingMark d) (pairingMark d)|≤14*‖d‖^4:=by
    nlinarith only [hc,hm]
  unfold rowFourth
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤s^4)]
  exact (mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ)≤s^4)).trans_eq (by ring)

theorem rowFourth_regular {s : ℝ} (hs : 0≤s) (q d : ℍ)
    (hr : (1/2:ℝ)≤‖q‖) (hq : ‖q‖≤1) :
    |rowFourth s q d|≤(s+1)*kernelFourthBudget*‖d‖^4 :=by
  rw [←cost_fourth_cumulant s q d 1,←Real.norm_eq_abs]
  have hm:=(iteratedFDeriv ℝ 4 (fun a : ℍ=>relativeKernelCost s a 1) q).le_opNorm (fun _ : Fin 4=>d)
  have hn:=kernel_fourth_budget hs 1 q hr hq 4 (by norm_num)
  exact hm.trans ((mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg (fun _ _=>norm_nonneg d))).trans_eq (by simp))

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedFiniteEnergy WilsonFiniteKernelExtraction
open WilsonKineticReference WilsonKineticResponse WilsonGeneratedNormalizerMoments
open SU2WilsonAveragedCurvature SU2WilsonAveragedNormalizerExtraction

@[fun_prop] lemma continuous_rowFourth (s : ℝ) :
    Continuous (fun p : ℍ×ℍ=>rowFourth s p.1 p.2) :=by
  have hc := (contDiff_cost s 1).continuous_iteratedFDeriv (show (4:ℕ∞ω)≤ω by simp)
  simp_rw [←cost_fourth_cumulant s _ _ 1]
  fun_prop

theorem rowFourth_curvature {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : Field (doubleIndex n)) (l : Link 4 n) (d : ℍ) :
    |rowFourth s (mean U l) d|≤
      ((s+1)*kernelFourthBudget+14*512^4*s^4*(neighborhoodAction U l)^4)*‖d‖^4 :=by
  by_cases hr : (1/2:ℝ)≤‖mean U l‖
  · exact (rowFourth_regular hs _ _ hr (norm_mean_le U l)).trans
      (by nlinarith only [mul_nonneg (by positivity : (0:ℝ)≤14*512^4*s^4*(neighborhoodAction U l)^4) (by positivity : (0:ℝ)≤‖d‖^4)])
  have hw:=WilsonKernelGlobalBudget.short_mean_witness U l (by linarith only [hr])
  have hA:=neighborhoodAction_nonneg U l
  have h1 : (1:ℝ)≤512*neighborhoodAction U l:=by linarith only [hw]
  have hp:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h1 4
  simp only [one_pow,mul_pow] at hp
  have hm:=mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤14*s^4*‖d‖^4)
  have hpos:=mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤s+1) kernelFourthBudget_pos.le)
    (by positivity : (0:ℝ)≤‖d‖^4)
  nlinarith only [rowFourth_global s (mean U l) d,hm,hpos]

def curvatureFourthPrice : ℝ :=
  ((512*WilsonGeneratedSourceEntry.entropy)^4+384)/curvatureRate^4

attribute [local irreducible] WilsonKineticResponse.sourceRate

lemma curvatureFourthPrice_pos : 0<curvatureFourthPrice:=by
  unfold curvatureFourthPrice
  positivity [curvatureRate_pos]

def inputFourthPrice : ℝ := 9*kernelFourthBudget+14*512^4*8^4*curvatureFourthPrice

lemma inputFourthPrice_pos : 0 < inputFourthPrice:=by
  unfold inputFourthPrice
  positivity [kernelFourthBudget_pos,curvatureFourthPrice_pos]

private theorem source_curvature_fourth_envelope {β s a b k : ℝ}
    (hβ : 0<β) (hs : 4*β≤s) (ha : 0≤a) (hb : 0≤b) (hk : 0≤k)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (F : C(Field (doubleIndex n),ℝ))
    (hF : ∀U,F U≤k*(a+b*β^4*(neighborhoodAction U l)^4)) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*F U
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      (a+b*curvatureFourthPrice)*k*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let G:=fun U : Field (doubleIndex n)=>Real.exp (sourceRate*β*energy j T U)
  let A:=fun U : Field (doubleIndex n)=>neighborhoodAction U l
  have hG : Continuous G:=by dsimp only [G];fun_prop
  have hA : Continuous A:=by
    dsimp only [A]
    unfold neighborhoodAction SU2WilsonBlockIntegration.potential holonomy
    fun_prop
  have hGP:=CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hG
  have hAP:=CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hG.mul (hA.pow 4))
  have hp (U : Field (doubleIndex n)) : G U*F U≤k*(a*G U+b*β^4*(G U*(A U)^4)) := by
    have h:=mul_le_mul_of_nonneg_left (hF U) (show 0≤G U from (Real.exp_pos _).le)
    change G U*F U≤G U*(k*(a+b*β^4*(A U)^4)) at h
    nlinarith only [h]
  have hi:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hG.mul F.continuous))
    (((hGP.const_mul a).add (hAP.const_mul (b*β^4))).const_mul k) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (hGP.const_mul _) (hAP.const_mul _),
    integral_const_mul,integral_const_mul] at hi
  simp only [Pi.mul_apply,Pi.pow_apply] at hi
  have hsource : (∫U,G U ∂μ)≤Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    have hGP2 : Integrable (fun U : Field (doubleIndex n)=>
        Real.exp ((2*sourceRate)*β*energy j T U)) μ:=
      CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
    have hm : (∫U,G U ∂μ)≤∫U,Real.exp ((2*sourceRate)*β*energy j T U) ∂μ:=by
      apply integral_mono hGP hGP2
      intro U
      apply Real.exp_le_exp.mpr
      have hpos:=mul_nonneg (mul_nonneg sourceRate_pos.le hβ.le) (energy_nonneg j T U)
      linarith only [hpos]
    exact hm.trans (WilsonGeneratedSourceEntry.short_source n j hβ hs T)
  have hmoment : (∫U,G U*(A U)^4 ∂μ)≤
      (curvatureFourthPrice/β^4)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    have h:=WilsonGeneratedNormalizerMoments.source_neighborhood_power 4 n j hβ hs l T
    convert h using 1
    unfold curvatureFourthPrice
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    simp only [mul_pow,div_div]
  have hsum:=add_le_add (mul_le_mul_of_nonneg_left hsource ha)
    (mul_le_mul_of_nonneg_left hmoment (mul_nonneg hb (by positivity : (0:ℝ)≤β^4)))
  have hh:=mul_le_mul_of_nonneg_left hsum hk
  have heq : a*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ))+
      b*β^4*((curvatureFourthPrice/β^4)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)))=
      (a+b*curvatureFourthPrice)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
    field_simp [hβ.ne']
  rw [heq] at hh
  exact hi.trans (by convert hh using 1; ring)


theorem source_rowFourth {β s u b : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hb : 0≤b)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),ℍ)) (hD : ∀U,‖D U‖^4≤b) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*|rowFourth u (mean U l) (D U)|
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputFourthPrice*β*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hu4:=pow_le_pow_left₀ hu huβ 4
  have hp (U : Field (doubleIndex n)) : |rowFourth u (mean U l) (D U)|≤
      b*(9*kernelFourthBudget*β+14*512^4*8^4*β^4*(neighborhoodAction U l)^4) := by
    have h:=rowFourth_curvature hu U l (D U)
    have hz : 0≤(u+1)*kernelFourthBudget+14*512^4*u^4*(neighborhoodAction U l)^4:=by positivity [kernelFourthBudget_pos]
    have hd:=mul_le_mul_of_nonneg_left (hD U) hz
    have hq:=mul_le_mul_of_nonneg_right hu4 (by positivity : (0:ℝ)≤14*512^4*(neighborhoodAction U l)^4)
    have hlin:=mul_le_mul_of_nonneg_right (show u+1≤9*β by linarith only [huβ,hβ]) kernelFourthBudget_pos.le
    have hc : (u+1)*kernelFourthBudget+14*512^4*u^4*(neighborhoodAction U l)^4≤
        9*kernelFourthBudget*β+14*512^4*8^4*β^4*(neighborhoodAction U l)^4 := by nlinarith only [hq,hlin]
    exact (h.trans hd).trans (by convert mul_le_mul_of_nonneg_right hc hb using 1; ring)
  have h:=source_curvature_fourth_envelope hβ0 hs (by positivity [kernelFourthBudget_pos] : 0≤9*kernelFourthBudget*β)
    (by norm_num : (0:ℝ)≤14*512^4*8^4) hb n j l T
    ⟨fun U=>|rowFourth u (mean U l) (D U)|,by fun_prop⟩ hp
  have hc : 9*kernelFourthBudget*β+14*512^4*8^4*curvatureFourthPrice≤ inputFourthPrice*β := by
    unfold inputFourthPrice
    have hh:=mul_le_mul_of_nonneg_left hβ
      (show 0≤14*512^4*8^4*curvatureFourthPrice by positivity [curvatureFourthPrice_pos])
    nlinarith only [hh]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb) (Real.exp_pos _).le)

/-- The complete finite product normalizer, with its actual fourth cumulants. -/
theorem sum_cost_fourth {ι : Type*} (I : Finset ι) (s : ℝ) (q d : ι→ℍ) (v : ι→SU2) :
    iteratedDeriv 4 (fun t : ℝ=>∑i∈I,relativeKernelCost s (q i+t • d i) (v i)) 0=
      ∑i∈I,rowFourth s (q i) (d i) :=by
  have hf (i : ι) (_ : i∈I) : ContDiffAt ℝ 4 (fun t : ℝ=>relativeKernelCost s (q i+t • d i) (v i)) 0 :=by
    exact (((contDiff_cost s (v i)).comp (show ContDiff ℝ ω (fun t : ℝ=>q i+t • d i) by fun_prop)).of_le
      (show (4:ℕ∞ω)≤ω by simp)).contDiffAt
  rw [iteratedDeriv_fun_sum hf]
  apply sum_congr rfl
  intro i hi
  have h:=Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq
    (fun a : ℍ=>relativeKernelCost s a (v i)) (contDiff_cost s (v i)) (q i) (d i) 0 4
  simpa only [zero_smul,add_zero,cost_fourth_cumulant] using h

/-- Linear row budget, without a multiplier from the total volume. -/
theorem source_sum_rowFourth {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β)
    (n j : ℕ) (L : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Link 4 n→C(Field (doubleIndex n),ℍ)) (b : Link 4 n→ℝ)
    (hb : ∀l∈L,0≤b l) (hD : ∀l∈L,∀U,‖D l U‖^4≤b l) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*(∑l∈L,|rowFourth u (mean U l) (D l U)|)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputFourthPrice*β*(∑l∈L,b l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) :=by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum L (fun l _=>CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))]
  have h:=sum_le_sum (fun l hl=>source_rowFourth hβ hs hu huβ (hb l hl) n j l T (D l) (hD l hl))
  exact h.trans_eq (by simp only [←Finset.sum_mul,←Finset.mul_sum])

/-- The fourth center response of the actual finite product of normalized
kernels. Arbitrary retained output values remain explicit. -/
theorem source_sum_cost_fourth {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β)
    (n j : ℕ) (L : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Link 4 n→C(Field (doubleIndex n),ℍ)) (b : Link 4 n→ℝ)
    (v : Link 4 n→SU2) (hb : ∀l∈L,0≤b l) (hD : ∀l∈L,∀U,‖D l U‖^4≤b l) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*
      |iteratedDeriv 4 (fun t : ℝ=>∑l∈L,relativeKernelCost u (mean U l+t • D l U) (v l)) 0|
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputFourthPrice*β*(∑l∈L,b l)*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) :=by
  simp_rw [sum_cost_fourth]
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  apply (integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) _).trans
    (source_sum_rowFourth hβ hs hu huβ n j L T D b hb hD)
  intro U
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le

/-- At the frozen next width 4 beta, the averaged conditional kernel cumulant
has cubic inverse-beta decay. This is not the cumulant of the joint law. -/
theorem source_kernel_fourth {β s b : ℝ} (hβ : 1≤β) (hs : 4*β≤s) (hb : 0≤b)
    (n j : ℕ) (l : Link 4 n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : C(Field (doubleIndex n),ℍ)) (hD : ∀U,‖D U‖^4≤b) :
    (∫U,Real.exp (sourceRate*β*energy j T U)*
      |fourthCumulant volume (weight (4*β) (mean U l))
        (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U))|
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      inputFourthPrice/(256*β^3)*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  have h:=source_rowFourth (u:=4*β) hβ hs (by positivity) (by linarith) hb n j l T D hD
  simp only [rowFourth,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(4*β)^4)] at h
  have he (U : Field (doubleIndex n)) :
      Real.exp (sourceRate*β*energy j T U)*((4*β)^4*
        |fourthCumulant volume (weight (4*β) (mean U l))
          (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U))|)=
      (4*β)^4*(Real.exp (sourceRate*β*energy j T U)*
        |fourthCumulant volume (weight (4*β) (mean U l))
          (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U)) (pairingMark (D U))|):=by ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  have heq : inputFourthPrice*β*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ))/(4*β)^4=
      inputFourthPrice/(256*β^3)*b*Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) :=by
    field_simp [hβ0.ne']
    ring
  rw [←heq]
  exact (le_div_iff₀ (show 0<(4*β)^4 by positivity)).mpr (by simpa only [mul_comm] using h)


end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedKernelFourth
