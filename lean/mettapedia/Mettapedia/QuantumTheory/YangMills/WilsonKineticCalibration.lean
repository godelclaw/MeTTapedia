import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality

/-!
# Explicit bounds for the Wilson kinetic calibration

The fixed analytic radii and classical history coefficient have rational
bounds independent of every lattice volume and elimination depth. These
estimates share the same positive-reference and normalized-kernel calibration.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration
open WilsonKineticReference WilsonKineticResponse SU2WilsonAveragedGaussianAnalytic
open SU2WilsonAveragedStability StrongCouplingCrossing
open Mettapedia.Analysis

private lemma radius_lower {R M q l : ℝ} (hM : 0<M)
    (h0 : l ≤ R/2) (h1 : l*(8*M) ≤ q*R) :
    l ≤ HolomorphicDiskBounds.nonzeroRadius R M q :=
  le_min h0 ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hM)).mpr h1)

theorem referenceRadii_lower :
    (1:ℝ)/(13107200*1056*(65536*(1+663552*4)))≤precisionRadius ∧
      (1:ℝ)/(10:ℝ)^38≤factorDecayRate := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he2 : Real.exp 2 ≤ 9 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 2 using 1 <;> norm_num [←Real.exp_nat_mul]
  have he3 : Real.exp 3 ≤ 27 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 3 using 1 <;> norm_num [←Real.exp_nat_mul]
  have heq : Real.exp (1/4:ℝ) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/4:ℝ) ≤ 1)).trans he1
  have hreg : regularMajorant ≤ 4 := by
    unfold regularMajorant
    have hh := (Real.exp_le_exp.mpr (by norm_num : (5/4:ℝ) ≤ 2)).trans he2
    linarith only [hh,heq]
  have hdiag : diagonalMajorant ≤ 400 := by
    unfold diagonalMajorant
    have hh : (Real.exp (1/4:ℝ))^10 ≤ 27 := by
      rw [←Real.exp_nat_mul]
      exact (Real.exp_le_exp.mpr (by norm_num : (10:ℝ)*(1/4) ≤ 3)).trans he3
    linarith only [hh,hreg]
  have hfilter : (1:ℝ)/13107200 ≤ filterRadius := by
    unfold filterRadius
    apply radius_lower (Real.exp_pos _)
    · norm_num
    · nlinarith only [heq]
  have hdiagonal : (1:ℝ)/13107200 ≤ diagonalRadius := by
    unfold diagonalRadius
    apply radius_lower diagonalMajorant_pos
    · norm_num
    · nlinarith only [hdiag]
  have href : (1:ℝ)/13107200 ≤ referenceRadius := le_min hfilter hdiagonal
  let M : ℝ := 65536*(1+663552*4)
  have hM : gaugeMajorant ≤ M := by unfold gaugeMajorant M;nlinarith only [hreg]
  let P : ℝ := 13107200*1056*M
  have hPpos : 0<P := by norm_num [P,M]
  have hprecision : 1/P ≤ precisionRadius := by
    unfold precisionRadius
    apply radius_lower gaugeMajorant_pos
    · have hh : 1/P ≤ ((1:ℝ)/13107200)/2 := by norm_num [P,M]
      linarith only [href,hh]
    · dsimp only [P,M] at hM ⊢
      nlinarith only [href,hM]
  let F : ℝ := P*557568*8*1107296256
  have hFpos : 0<F := by norm_num [F,P,M]
  have hfactor : 1/F ≤ factorRadius := by
    unfold factorRadius PositiveFourierFactor.radius
    apply radius_lower (by norm_num : (0:ℝ)<1107296256)
    · have hh : 1/F ≤ (1/P)/2 := by norm_num [F,P,M]
      linarith only [hprecision,hh]
    · unfold wilsonReserve
      dsimp only [F,P,M] at hprecision ⊢
      nlinarith only [hprecision]
  constructor
  · simpa only [P,M] using hprecision
  ·
    unfold factorDecayRate
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
    have hh : ((1:ℝ)/(10:ℝ)^38)*8 ≤ 1/F := by norm_num [F,P,M]
    have hp := Real.pi_le_four
    nlinarith only [hfactor,hh,hp]

theorem localHistoryCoercivity_upper : localHistoryCoercivity 4 ≤ (1:ℝ)/(10:ℝ)^130 := by
  have he : (8/3:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he140 : (8/3:ℝ)^140 ≤ Real.exp 140 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) he 140
    simpa [←Real.exp_nat_mul] using hh
  have hx : 0 < 1-Real.exp (-(1/4:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hi : 1 ≤ (1-Real.exp (-(1/4:ℝ)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [Real.exp_pos (-(1/4:ℝ))]
  have hv : 1 ≤ exponentialVolumeBound 4 1 := by
    unfold exponentialVolumeBound
    norm_num only [Nat.cast_ofNat,show (1:ℝ)/4=1/4 by rfl]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hi 4
    nlinarith only [hp,hi]
  have hprod : (8/3:ℝ)^140 ≤ Real.exp 140*exponentialVolumeBound 4 1 :=
    he140.trans (le_mul_of_one_le_right (Real.exp_pos _).le hv)
  unfold localHistoryCoercivity localHistoryRadius localHistoryOverlap localHistorySoft localHistoryYoung
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ)<48*(8/3:ℝ)^140*(4+2^32+48)) ?_) ?_
  · nlinarith only [hprod]
  · norm_num

theorem factorDecayRate_le_one : factorDecayRate ≤ 1 := by
  have hfilter : filterRadius ≤ (1/8:ℝ) := by
    have hh := HolomorphicDiskBounds.nonzeroRadius_le_half (1/4:ℝ) (Real.exp (1/4:ℝ)) (1/2:ℝ)
    norm_num at hh
    exact hh
  have href : referenceRadius ≤ (1/8:ℝ) := (min_le_left _ _).trans hfilter
  have hp : precisionRadius ≤ referenceRadius/2 := min_le_left _ _
  have hf : factorRadius ≤ (1/16:ℝ) := by linarith only [factorRadius_le_precision,hp,href]
  unfold factorDecayRate
  apply (div_le_one (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
  linarith only [Real.two_le_pi,hf]



lemma precisionRadius_lower : (1:ℝ)/(10:ℝ)^22≤precisionRadius := by
  apply le_trans _ referenceRadii_lower.1
  norm_num

lemma factorDecayRate_lower : (1:ℝ)/(10:ℝ)^38≤factorDecayRate := referenceRadii_lower.2


open SU2WilsonAveragedConditionalLocality SU2WilsonAveragedStiffness
open Mettapedia.ProbabilityTheory.LocalizedResolvent

lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0<x) :
    (1-Real.exp (-x))⁻¹≤1+1/x := by
  have hd : 0<1-Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have he : (1+x)*Real.exp (-x)≤1 := by
    have hh:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    simpa only [add_comm] using hh
  rw [←one_div]
  apply (div_le_iff₀ hd).mpr
  have hi : 0<1/x := one_div_pos.mpr hx
  have hh : 1≤(1+1/x)*(1-Real.exp (-x)) := by
    apply (le_of_mul_le_mul_right ?_ hx)
    field_simp
    nlinarith only [he]
  simpa only [mul_comm] using hh

lemma exponentialVolumeBound_upper {a l : ℝ} (hl : 0<l) (hla : l≤a) :
    exponentialVolumeBound 4 a≤4*(2*(1+4/l))^4 := by
  have ha:=hl.trans_le hla
  have hi : (1-Real.exp (-(a/4)))⁻¹≤1+4/l := by
    have hh:=inv_one_sub_exp_neg_le (div_pos ha (by norm_num : (0:ℝ)<4))
    have hd : (4:ℝ)/a≤4/l := div_le_div_of_nonneg_left (by norm_num) hl hla
    have he : 1/(a/4)=4/a := by ring
    rw [he] at hh
    linarith only [hh,hd]
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have hd : 0<1-Real.exp (-(a/4)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ha]))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0≤2*(1-Real.exp (-(a/4)))⁻¹)
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)) 4) (by norm_num)

lemma exponentialVolumeBound_ge_one {a : ℝ} (ha : 0<a) :
    1≤exponentialVolumeBound 4 a := by
  have hd : 0<1-Real.exp (-(a/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ha]))
  have hi : 1≤(1-Real.exp (-(a/4)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hd).mpr
    linarith only [Real.exp_pos (-(a/4))]
  have hp:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hi 4
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hp,hi]

lemma conditionalRate_bounds : (1:ℝ)/(10:ℝ)^8≤uniformConditionalRate 4 ∧
    uniformConditionalRate 4≤1 := by
  rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  have hp0:=Real.two_le_pi
  have hp1:=Real.pi_le_four
  have hden : 0<(4+32)*(65536+32/(4:ℝ))*Real.pi^2 := by positivity
  constructor
  · apply (le_div_iff₀ hden).mpr
    have hh : Real.pi^2≤16 := by nlinarith only [hp0,hp1]
    norm_num only at *
    nlinarith only [hh]
  · apply (div_le_one hden).mpr
    nlinarith only [sq_nonneg (Real.pi-2),hp0]

lemma precisionRowRate_bounds : (1:ℝ)/(10:ℝ)^24≤precisionRowRate ∧ precisionRowRate≤1 := by
  have hp:=precisionRadius_lower
  have hpi:=Real.pi_le_four
  have hpi0:=Real.pi_pos
  have hr : precisionRowRate=precisionRadius/(4*Real.pi) := by
    unfold precisionRowRate precisionDecayRate
    ring
  have hfilter : filterRadius≤(1/8:ℝ) := by
    have hh:=HolomorphicDiskBounds.nonzeroRadius_le_half (1/4:ℝ) (Real.exp (1/4:ℝ)) (1/2:ℝ)
    norm_num at hh
    exact hh
  have href : referenceRadius≤(1/8:ℝ) := (min_le_left _ _).trans hfilter
  have hprec : precisionRadius≤(1/8:ℝ) := precisionRadius_le_reference.trans href
  rw [hr]
  constructor
  · apply (le_div_iff₀ (mul_pos (by norm_num) hpi0)).mpr
    nlinarith only [hp,hpi]
  · apply (div_le_one (mul_pos (by norm_num) hpi0)).mpr
    linarith only [hprec,Real.two_le_pi]

lemma conditionalRowConstant_upper : conditionalRowConstant≤(10:ℝ)^120 := by
  have hv : exponentialVolumeBound 4 precisionRowRate≤(10:ℝ)^105 := by
    apply le_trans (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1/(10:ℝ)^24)
      precisionRowRate_bounds.1)
    norm_num
  have hv1 : exponentialVolumeBound 4 1≤(10:ℝ)^5 := by
    apply le_trans (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1) (le_refl (1:ℝ)))
    norm_num
  have he : Real.exp (4*(precisionRowRate+1))≤(10:ℝ)^4 := by
    have hh : Real.exp 8≤(3:ℝ)^8 := by
      have hh:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 8
      simpa [←Real.exp_nat_mul] using hh
    exact (Real.exp_le_exp.mpr (by linarith only [precisionRowRate_bounds.2])).trans
      (hh.trans (by norm_num))
  have hprod:=mul_le_mul he hv1 ((by norm_num : (0:ℝ)≤1).trans (exponentialVolumeBound_ge_one (by norm_num : (0:ℝ)<1))) (by positivity)
  unfold conditionalRowConstant precisionRowConstant
  nlinarith only [hv,hprod]

lemma conditionalInverseRate_lower : (1:ℝ)/(10:ℝ)^40≤conditionalInverseRate := by
  let γ:=uniformConditionalRate 4
  let q:=1-γ/6
  let A:=1+conditionalRowConstant/6
  have hg0 : 0<γ := uniformConditionalRate_pos (by norm_num)
  have hg : (1:ℝ)/(10:ℝ)^8≤γ := conditionalRate_bounds.1
  have hg1 : γ≤1 := conditionalRate_bounds.2
  have hq : (1/2:ℝ)≤q := by dsimp only [q];linarith only [hg1]
  have hq0 : 0<q := lt_of_lt_of_le (by norm_num) hq
  have hq1 : q<1 := by dsimp only [q];linarith only [hg0]
  have hA : 1≤A := by dsimp only [A];linarith only [conditionalRowConstant_nonneg]
  have hlq : (1:ℝ)/(6*(10:ℝ)^8)≤-Real.log q := by
    have hh:=Real.log_le_sub_one_of_pos hq0
    dsimp only [q] at hh
    linarith only [hh,hg]
  have hlq1 : -Real.log q≤1 := by
    have hh:=Real.one_sub_inv_le_log_of_pos hq0
    have hi : q⁻¹≤2 := by
      rw [←one_div]
      apply (div_le_iff₀ hq0).mpr
      linarith only [hq]
    linarith only [hh,hi]
  have hAup : A≤(10:ℝ)^121 := by
    dsimp only [A]
    linarith only [conditionalRowConstant_upper]
  have hexp : (10:ℝ)^121≤Real.exp 1024 := by
    have hh : (2:ℝ)^1024≤Real.exp 1024 := by
      have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
      have hp:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 1024
      simpa only [←Real.exp_nat_mul,mul_one,Nat.cast_ofNat] using hp
    have hp : (10:ℝ)^121≤(16:ℝ)^121 := pow_le_pow_left₀ (by norm_num) (by norm_num) 121
    have hp' : (16:ℝ)^121=(2:ℝ)^(4*121) := by rw [show (16:ℝ)=2^4 by norm_num,pow_mul]
    rw [hp'] at hp
    exact hp.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 4*121≤1024)).trans hh)
  have hlogA : Real.log A≤1024 :=
    (Real.log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) hA)).mpr (hAup.trans hexp)
  have hd0 : 0<2*(Real.log A-Real.log q) := by
    have hh:=Real.log_nonneg hA
    have hh':=Real.log_neg hq0 hq1
    linarith only [hh,hh']
  have hd : 2*(Real.log A-Real.log q)≤2050 := by linarith only [hlogA,hlq1]
  change (1:ℝ)/(10:ℝ)^40≤decayFraction q A*precisionRowRate
  unfold decayFraction
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd0).mpr
  have hp:=precisionRowRate_bounds.1
  have hprod:=mul_le_mul hlq hp (by norm_num : (0:ℝ)≤1/(10:ℝ)^24) (by linarith only [hlq])
  nlinarith only [hd,hprod]

lemma conditionalInverseRowBudget_upper :
    (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2)≤(10:ℝ)^200 := by
  have hv : exponentialVolumeBound 4 (conditionalInverseRate/2)≤(10:ℝ)^180 := by
    have hl : (1:ℝ)/(10:ℝ)^41≤conditionalInverseRate/2 := by
      linarith only [conditionalInverseRate_lower]
    apply le_trans (exponentialVolumeBound_upper (by norm_num : (0:ℝ)<1/(10:ℝ)^41) hl)
    norm_num
  have hg:=conditionalRate_bounds.1
  have hg0:=uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  have hc : 98/uniformConditionalRate 4≤(10:ℝ)^10 := by
    apply (div_le_iff₀ hg0).mpr
    nlinarith only [hg]
  exact (mul_le_mul hc hv ((by norm_num : (0:ℝ)≤1).trans (exponentialVolumeBound_ge_one (half_pos conditionalInverseRate_pos)))
    (by positivity)).trans (by norm_num)

end Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration
