import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly

/-!
# Nonlinear energy and zero-center estimates for the averaged SU(2) block

All paths and Wilson energies are the actual group-valued ones. These
one-step bounds retain the vanishing-center region explicitly. Their
constants are independent of volume; no uniform iteration is inferred.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedLinearization SU2WilsonAveragedKernel WilsonBlockGauge
variable {n : ℕ}

section Reference
variable {E : Type*} [Group E]
lemma referenceLift_cellPoint (B : Link 4 n → E) (x : Site 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) (μ : Fin 4) :
    referenceLift B (MaxwellAveragedBlock.cellPoint x ε,μ) = if ε μ=1 then B (x,μ) else 1 := by
  rw [← MaxwellAveragedGap.embed_corner_eq_cellPoint,referenceLift_embed]

lemma referenceLift_pair (B : Link 4 n → E) (x : Site 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) (μ : Fin 4) :
    referenceLift B (MaxwellAveragedBlock.cellPoint x ε,μ) *
      referenceLift B (MaxwellAveragedBlock.cellPoint x ε+step μ,μ) = B (x,μ) := by
  have hp : (MaxwellAveragedBlock.cellPoint x ε μ).val % 2 = (ε μ).val := by
    rw [MaxwellAveragedBlock.val_cellPoint]
    have hε := (ε μ).isLt
    omega
  have hnext : ((MaxwellAveragedBlock.cellPoint x ε+step μ : Site 4 (doubleIndex n)) μ).val % 2 =
      ((ε μ).val+1)%2 := by
    simp only [Pi.add_apply,step,ite_true]
    rw [MaxwellAveragedBlock.val_add_one_mod_two,MaxwellAveragedBlock.val_cellPoint]
    omega
  simp only [Pi.add_apply] at hnext
  by_cases he : (ε μ).val=0
  · have hh : halfLink (MaxwellAveragedBlock.cellPoint x ε+step μ,μ)=(x,μ) := by
      apply Prod.ext
      · funext i
        change halfCoordinate n ((MaxwellAveragedBlock.cellPoint x ε+step μ : Site 4 (doubleIndex n)) i)=x i
        by_cases hi : i=μ
        · subst i
          simp only [Pi.add_apply,step,ite_true,halfCoordinate_add_one,hp,he]
          have h := congrArg (fun l : Link 4 n => l.1 μ) (MaxwellAveragedBlock.halfLink_cellPoint x ε μ)
          simpa only [halfLink,add_zero,ite_false,zero_ne_one] using h
        · simp only [Pi.add_apply,step,hi,ite_false,add_zero]
          exact congrArg (fun l : Link 4 n => l.1 i) (MaxwellAveragedBlock.halfLink_cellPoint x ε μ)
      · rfl
    have hh' : (lowerSite (MaxwellAveragedBlock.cellPoint x ε+step μ),μ)=(x,μ) := hh
    simp [referenceLift,parity,he,hp,hnext,hh']
  · have he1 : (ε μ).val=1 := by have hε := (ε μ).isLt; omega
    have hh : (lowerSite (MaxwellAveragedBlock.cellPoint x ε),μ)=(x,μ) :=
      MaxwellAveragedBlock.halfLink_cellPoint x ε μ
    simp [referenceLift,parity,hp,hnext,he1,hh]

lemma path_eq_gaugeFix_pair (U : Link 4 (doubleIndex n) → E) (l : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    path U l ε = gaugeFix U (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)*
      gaugeFix U (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2) := by
  simp only [path,connector_eq_coordinateGauge,gaugeFix,WilsonDyadicGeometry.gaugeAct,
    MaxwellAveragedBlock.cellPoint_step]
  group
end Reference

lemma potential_product_pair_le (a b c d : SU2) :
    SU2WilsonBlockIntegration.potential ((a*b)*(c*d)⁻¹) ≤
      2*(SU2WilsonBlockIntegration.potential (a*c⁻¹)+SU2WilsonBlockIntegration.potential (b*d⁻¹)) := by
  have h := seminorm_mul_sq_le (pairDifference length length_conjugate) (a,c) (b,d)
  change length ((a*b)*(c*d)⁻¹)^2 ≤ 2*(length (a*c⁻¹)^2+length (b*d⁻¹)^2) at h
  simp only [length_sq_potential] at h
  linarith

def relativeLink (U : Link 4 (doubleIndex n) → SU2) (e : Link 4 (doubleIndex n)) : ℝ :=
  SU2WilsonBlockIntegration.potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)

lemma relativeLink_nonneg (U : Link 4 (doubleIndex n) → SU2) (e : Link 4 (doubleIndex n)) :
    0≤relativeLink U e := (SU2WilsonBlockIntegration.potential_bounds _).1

lemma path_potential_le (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    SU2WilsonBlockIntegration.potential (path U l ε*(blockField U l)⁻¹) ≤
      2*(relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
        relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) := by
  rw [path_eq_gaugeFix_pair,← referenceLift_pair (blockField U) l.1 ε l.2]
  exact potential_product_pair_le _ _ _ _

theorem sum_relativeLink_le (U : Link 4 (doubleIndex n) → SU2) :
    ∑ e, relativeLink U e ≤ 4096*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have h := gaugeFix_relative_energy_le length length_conjugate U
  simp only [curvatureEnergy,length_sq_potential,← mul_sum] at h
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  change (∑ e, SU2WilsonBlockIntegration.potential
    (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)) ≤ _
  linarith

lemma sum_paths_potential_le (U : Link 4 (doubleIndex n) → SU2) :
    (∑ l : Link 4 n, ∑ ε : MaxwellAveragedBlock.Cell 4,
      SU2WilsonBlockIntegration.potential (path U l ε*(blockField U l)⁻¹)) ≤
        16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  calc
    _ ≤ ∑ l : Link 4 n, ∑ ε : MaxwellAveragedBlock.Cell 4,
        2*(relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
          relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) := by
      gcongr with l _ ε _
      exact path_potential_le U l ε
    _ = 4*∑ e, relativeLink U e := by
      have hfirst : (∑ l : Link 4 n, ∑ ε : MaxwellAveragedBlock.Cell 4,
          relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)) = ∑ e,relativeLink U e := by
        simp only [Fintype.sum_prod_type]
        rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
        apply sum_congr rfl
        intro μ _
        exact MaxwellAveragedBlock.sum_cells (fun z => relativeLink U (z,μ))
      have hsecond : (∑ l : Link 4 n, ∑ ε : MaxwellAveragedBlock.Cell 4,
          relativeLink U (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) = ∑ e,relativeLink U e := by
        simp only [Fintype.sum_prod_type]
        rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
        apply sum_congr rfl
        intro μ _
        exact MaxwellAveragedBlock.sum_cells_shift (fun z => relativeLink U (z,μ)) (step μ)
      simp only [← mul_sum,sum_add_distrib]
      rw [hfirst,hsecond]
      ring
    _ ≤ _ := by linarith [sum_relativeLink_le U]

lemma pairing_quaternion (v u : SU2) :
    pairing v (quaternion u) = 1-SU2WilsonBlockIntegration.potential (u*v⁻¹) := by
  rw [pairing,real_inner_comm,Quaternion.inner_def,← quaternion_inv_star,← quaternion_mul,
    SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  ring

def meanDefect (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) : ℝ :=
  1-pairing (blockField U l) (mean U l)

lemma meanDefect_eq (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    meanDefect U l = (1/16:ℝ)*∑ ε : MaxwellAveragedBlock.Cell 4,
      SU2WilsonBlockIntegration.potential (path U l ε*(blockField U l)⁻¹) := by
  simp only [meanDefect,mean,pairing,inner_smul_right,inner_sum]
  have hp (ε : MaxwellAveragedBlock.Cell 4) :
      ⟪quaternion (blockField U l),quaternion (path U l ε)⟫_ℝ =
        1-SU2WilsonBlockIntegration.potential (path U l ε*(blockField U l)⁻¹) :=
    pairing_quaternion (blockField U l) (path U l ε)
  simp_rw [hp]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

lemma meanDefect_nonneg (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    0≤meanDefect U l := by
  rw [meanDefect_eq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun ε _ => (SU2WilsonBlockIntegration.potential_bounds _).1)

/-- The complete one-step defect row is paid by the actual nonlinear action. -/
theorem sum_meanDefect_le (U : Link 4 (doubleIndex n) → SU2) :
    ∑ l, meanDefect U l ≤ 1024*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  simp_rw [meanDefect_eq]
  rw [← mul_sum]
  linarith [sum_paths_potential_le U]

lemma one_sub_norm_mean_sq_le (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    1-‖mean U l‖^2 ≤ 2*meanDefect U l := by
  have h := sq_nonneg ‖mean U l-quaternion (blockField U l)‖
  rw [norm_sub_sq_real,norm_quaternion,one_pow,real_inner_comm] at h
  change 0≤‖mean U l‖^2-2*pairing (blockField U l) (mean U l)+1 at h
  unfold meanDefect
  linarith

/-- Loss of mean length is an actual nonlinear action cost. -/
theorem sum_meanVariance_le (U : Link 4 (doubleIndex n) → SU2) :
    (∑ l : Link 4 n, (1-‖mean U l‖^2)) ≤
      2048*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) => one_sub_norm_mean_sq_le U l)
  rw [← mul_sum] at h
  linarith [sum_meanDefect_le U]

/-- A near-zero center has an explicit volume-independent one-step cost. -/
theorem action_ge_of_norm_mean_le (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n)
    {r : ℝ} (hM : ‖mean U l‖≤r) :
    (1-r)/1024 ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have hp := (abs_le.mp (abs_pairing_le (blockField U l) (mean U l))).2.trans hM
  have hs := single_le_sum (fun e _ => meanDefect_nonneg U e) (mem_univ l)
  have ha := sum_meanDefect_le U
  unfold meanDefect at hs ha
  linarith

/-- A single vanishing path mean has a volume-independent action cost. -/
theorem action_ge_of_mean_zero (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n)
    (hM : mean U l=0) :
    (1/1024:ℝ) ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have hl : meanDefect U l=1 := by simp [meanDefect,hM,pairing]
  have hs := single_le_sum (fun e _ => meanDefect_nonneg U e) (mem_univ l)
  have ha := sum_meanDefect_le U
  linarith

/-- Haar covariance identifies the radial normalizer, also at zero. -/
theorem Z_eq_radial (s : ℝ) (q : ℍ) : Z s q=Z s (‖q‖ • (1:ℍ)) := by
  by_cases hq : q=0
  · simp [hq]
  have hn : ‖q‖≠0 := norm_ne_zero_iff.mpr hq
  let w : Metric.sphere (0:ℍ) 1 := ⟨‖q‖⁻¹ • q, by
    simp only [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg q),inv_mul_cancel₀ hn]⟩
  let v : SU2 := sphereHomeomorph.symm w
  have hv : quaternion v=‖q‖⁻¹ • q := congrArg Subtype.val (sphereHomeomorph.apply_symm_apply w)
  have hf : frame v 1 (‖q‖ • (1:ℍ))=q := by
    simp only [frame_apply,quaternion_one,inv_one,mul_one,mul_smul_comm,hv,smul_smul]
    rw [mul_inv_cancel₀ hn,one_smul]
  calc
    Z s q=Z s (frame v 1 (‖q‖ • (1:ℍ))) := congrArg (Z s) hf.symm
    _ = Z s (‖q‖ • (1:ℍ)) := Z_frame s v 1 _

lemma pairing_one (v : SU2) : pairing v (1:ℍ)=(quaternion v).re := by
  simp only [pairing,Quaternion.inner_def,star_one,mul_one]

/-- A direct comparison retains the field-dependent normalizer. -/
theorem log_Z_radial_lower {s r : ℝ} (hs : 0≤s) (hr : r≤1) :
    s*(r-1)+Real.log (Z s (1:ℍ)) ≤ Real.log (Z s (r • (1:ℍ))) := by
  have hc : s*(r-1)≤0 := mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
  have hp (v : SU2) : s*(r-1)+s*pairing v (1:ℍ) ≤ s*pairing v (r • (1:ℍ)) := by
    have hb := (abs_le.mp (abs_pairing_le v (1:ℍ))).2
    rw [norm_one] at hb
    have hm := mul_le_mul_of_nonpos_left hb hc
    simp only [pairing,inner_smul_right]
    change s*(r-1)+s*pairing v (1:ℍ) ≤ s*(r*pairing v (1:ℍ))
    nlinarith
  have hw (v : SU2) : Real.exp (s*(r-1))*weight s (1:ℍ) v ≤ weight s (r • (1:ℍ)) v := by
    change Real.exp (s*(r-1))*Real.exp (s*pairing v (1:ℍ)) ≤ _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hp v)
  have hi := MeasureTheory.integral_mono
    ((CompactTransferGap.IntegralKernel.integrable_continuous_fun MeasureTheory.volume (weight s (1:ℍ)).continuous).const_mul (Real.exp (s*(r-1))))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun MeasureTheory.volume (weight s (r • (1:ℍ))).continuous) hw
  rw [MeasureTheory.integral_const_mul] at hi
  change Real.exp (s*(r-1))*Z s (1:ℍ) ≤ Z s (r • (1:ℍ)) at hi
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (Z_pos _ _)) hi
  rwa [Real.log_mul (Real.exp_ne_zero _) (Z_pos _ _).ne',Real.log_exp] at hlog

/-- Relative to the aligned unit-center kernel, with its actual normalizer. -/
def relativeKernelCost (s : ℝ) (q : ℍ) (v : SU2) : ℝ :=
  -Real.log (rho s q v)+Real.log (rho s (1:ℍ) 1)

/-- The leading soft cost is a lower bound for the exact normalized cost. -/
theorem relativeKernelCost_ge {s : ℝ} (hs : 0≤s) {q : ℍ} (hq : ‖q‖≤1) (v : SU2) :
    s*(‖q‖-pairing v q) ≤ relativeKernelCost s q v := by
  have hz := log_Z_radial_lower hs hq
  rw [← Z_eq_radial] at hz
  unfold relativeKernelCost rho
  rw [Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne',
    Real.log_div (weight_pos s (1:ℍ) 1).ne' (Z_pos s (1:ℍ)).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp,pairing_one,quaternion_one,QuaternionAlgebra.re_one]
  linarith

/-- The aligned-kernel correction is independent of the field center. -/
def kernelCorrection (s : ℝ) : ℝ := s-Real.log (Z s (1:ℍ))

lemma log_Z_le {s : ℝ} (hs : 0≤s) (q : ℍ) : Real.log (Z s q)≤s*‖q‖ := by
  have hw (v : SU2) : weight s q v≤Real.exp (s*‖q‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (abs_pairing_le v q)).2 hs)
  have hi := MeasureTheory.integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun MeasureTheory.volume (weight s q).continuous)
    (MeasureTheory.integrable_const (Real.exp (s*‖q‖))) hw
  simp only [MeasureTheory.integral_const,MeasureTheory.probReal_univ,smul_eq_mul,one_mul] at hi
  simpa only [Real.log_exp] using Real.log_le_log (Z_pos s q) hi

lemma kernelCorrection_nonneg {s : ℝ} (hs : 0≤s) : 0≤kernelCorrection s := by
  have h := log_Z_le hs (1:ℍ)
  simp only [norm_one,mul_one] at h
  exact sub_nonneg.mpr h

/-- A field-uniform upper bound, complementary to the lower bound above. -/
theorem relativeKernelCost_le {s : ℝ} (hs : 0≤s) (q : ℍ) (v : SU2) :
    relativeKernelCost s q v≤s*(‖q‖-pairing v q)+kernelCorrection s := by
  have hz := log_Z_le hs q
  unfold relativeKernelCost kernelCorrection rho
  rw [Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne',
    Real.log_div (weight_pos s (1:ℍ) 1).ne' (Z_pos s (1:ℍ)).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp,pairing_one,quaternion_one,QuaternionAlgebra.re_one]
  linarith

lemma kernelCorrection_eq_neg_log_laplace (s : ℝ) :
    kernelCorrection s = -Real.log (SU2WilsonBlockIntegration.Thermal.laplace s) := by
  have he : SU2WilsonBlockIntegration.Thermal.laplace s=Real.exp (-s)*Z s (1:ℍ) := by
    unfold SU2WilsonBlockIntegration.Thermal.laplace Z
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with v
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
      ← pairing_one,weight,ContinuousMap.coe_mk,← Real.exp_add]
    congr 1
    ring
  rw [he,Real.log_mul (Real.exp_ne_zero _) (Z_pos _ _).ne',Real.log_exp,kernelCorrection]
  ring

lemma laplace_lower (s : ℝ) (hs : 0≤s) :
    Real.exp (-2*s)≤SU2WilsonBlockIntegration.Thermal.laplace s := by
  have hi := MeasureTheory.integral_mono (MeasureTheory.integrable_const (Real.exp (-2*s)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun MeasureTheory.volume
      (by fun_prop : Continuous (fun v : SU2 => Real.exp (-s*SU2WilsonBlockIntegration.potential v))))
    (fun v : SU2 => Real.exp_le_exp.mpr (by nlinarith [(SU2WilsonBlockIntegration.potential_bounds v).2]))
  simpa only [MeasureTheory.integral_const,MeasureTheory.probReal_univ,smul_eq_mul,one_mul,
    SU2WilsonBlockIntegration.Thermal.laplace] using hi

/-- An explicit logarithmic correction from the proved one-link thermal bound. -/
theorem kernelCorrection_le_log {s : ℝ} (hs : 1≤s) :
    kernelCorrection s≤2+8*Real.log s := by
  have hp : 0<s := lt_of_lt_of_le (by norm_num) hs
  have ht := SU2WilsonBlockIntegration.Thermal.laplace_le_ratio_pow_mul (a := 1) (b := s) (by norm_num) hs
  simp only [div_one] at ht
  have hl := (laplace_lower 1 (by norm_num)).trans ht
  have hlog := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp,Real.log_mul (pow_ne_zero _ hp.ne')
    (SU2WilsonBlockIntegration.Thermal.laplace_pos s).ne',Real.log_pow] at hlog
  rw [kernelCorrection_eq_neg_log_laplace]
  norm_num only [Nat.cast_ofNat,mul_one] at hlog
  linarith

/-- A sublinear bound uniform over the entire closed ball of centers. -/
theorem kernelCorrection_le_sqrt {s : ℝ} (hs : 0≤s) :
    kernelCorrection s≤2+16*Real.sqrt s := by
  by_cases hsmall : s≤1
  · have hl := Real.log_le_log (Real.exp_pos _) (laplace_lower s hs)
    rw [Real.log_exp] at hl
    rw [kernelCorrection_eq_neg_log_laplace]
    nlinarith [Real.sqrt_nonneg s]
  · have hp : 0<s := lt_of_lt_of_le (by norm_num) (le_of_not_ge hsmall)
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hs] at hlog
    have hc := kernelCorrection_le_log (le_of_not_ge hsmall)
    linarith

def correctionThreshold (α δ : ℝ) : ℝ := max 1 (((2+16*Real.sqrt α)/δ)^2)

/-- The field-uniform normalizer correction is negligible compared with beta
at an explicit threshold, with no lattice-volume dependence. -/
theorem kernelCorrection_le_of_threshold {α δ β : ℝ} (hα : 0≤α) (hδ : 0<δ)
    (hβ : correctionThreshold α δ≤β) : 0<β ∧ kernelCorrection (α*β)≤β*δ := by
  have hb1 : 1≤β := (le_max_left _ _).trans hβ
  have hb : 0<β := lt_of_lt_of_le (by norm_num) hb1
  have hc : 0≤2+16*Real.sqrt α := by positivity
  have hs : 1≤Real.sqrt β := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb1
  have hquad : ((2+16*Real.sqrt α)/δ)^2≤β := (le_max_right _ _).trans hβ
  have hroot : (2+16*Real.sqrt α)/δ≤Real.sqrt β :=
    (sq_le_sq₀ (div_nonneg hc hδ.le) (Real.sqrt_nonneg β)).mp (by rwa [Real.sq_sqrt hb.le])
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hroot) (Real.sqrt_nonneg β)
  have he : Real.sqrt β*δ*Real.sqrt β=δ*β := by
    calc
      _ = δ*(Real.sqrt β)^2 := by ring
      _ = δ*β := by rw [Real.sq_sqrt hb.le]
  rw [he] at hm
  refine ⟨hb,?_⟩
  calc
    kernelCorrection (α*β)≤2+16*Real.sqrt (α*β) := kernelCorrection_le_sqrt (mul_nonneg hα hb.le)
    _ ≤ (2+16*Real.sqrt α)*Real.sqrt β := by rw [Real.sqrt_mul hα]; nlinarith
    _ ≤ β*δ := by linarith

/-- The leading soft penalty retains the full unnormalized quaternion mean. -/
def softPenalty (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) : ℝ :=
  ∑ l : Link 4 n, (‖mean U l‖-pairing (V l) (mean U l))

lemma softPenalty_nonneg (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) : 0≤softPenalty V U := by
  apply sum_nonneg
  intro l _
  exact sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2

/-- The one-step leading classical functional at s=alpha*beta. -/
def classicalAction (α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) : ℝ :=
  SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+α*softPenalty V U

lemma action_le_classicalAction {α : ℝ} (hα : 0≤α) (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤classicalAction α V U := by
  exact le_add_of_nonneg_right (mul_nonneg hα (softPenalty_nonneg V U))

/-- The coarse variable becoming unconstrained at a zero center does not
remove the original fine-action cost at that step. -/
theorem classicalAction_ge_of_mean_zero {α : ℝ} (hα : 0≤α)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (l : Link 4 n) (hM : mean U l=0) : (1/1024:ℝ)≤classicalAction α V U :=
  (action_ge_of_mean_zero U l hM).trans (action_le_classicalAction hα V U)

lemma sum_relativeKernelCost_eq_log_density (s : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    (∑ l : Link 4 n, relativeKernelCost s (mean U l) (V l)) =
      -Real.log (SU2WilsonAveragedBlock.density n s (V,U))+
        (Fintype.card (Link 4 n):ℝ)*Real.log (rho s (1:ℍ) 1) := by
  unfold relativeKernelCost
  change (∑ l : Link 4 n, (-Real.log (rho s (mean U l) (V l))+Real.log (rho s (1:ℍ) 1))) =
    -Real.log (∏ l : Link 4 n, rho s (mean U l) (V l))+_
  rw [Real.log_prod (fun l _ => (rho_pos s (mean U l) (V l)).ne')]
  simp only [sum_add_distrib,sum_neg_distrib,sum_const,card_univ,nsmul_eq_mul]

@[fun_prop] lemma continuous_softPenalty :
    Continuous (fun p : SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedBlock.Field (doubleIndex n) =>
      softPenalty p.1 p.2) := by
  unfold softPenalty
  apply continuous_finsetSum
  intro l _
  have hm : Continuous (fun p : SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedBlock.Field (doubleIndex n) =>
      mean p.2 l) := (continuous_mean l).comp continuous_snd
  have hv : Continuous (fun p : SU2WilsonAveragedBlock.Field n × SU2WilsonAveragedBlock.Field (doubleIndex n) =>
      p.1 l) := (continuous_apply l).comp continuous_fst
  convert! hm.norm.sub (continuous_pairing.comp (hv.prodMk hm)) using 1

/-- The exact relative joint Hamiltonian includes every kernel normalizer. -/
def jointCost (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) : ℝ :=
  β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
    ∑ l : Link 4 n, relativeKernelCost (α*β) (mean U l) (V l)

/-- Exact logarithmic identification with the original Wilson density and
actual normalized product kernel, including all Z factors. -/
theorem jointCost_eq_log_density (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    jointCost β α V U =
      -Real.log (SU2WilsonAveragedBlock.wilsonDensity n β U*
        SU2WilsonAveragedBlock.density n (α*β) (V,U))+
      (Fintype.card (Link 4 n):ℝ)*Real.log (rho (α*β) (1:ℍ) 1) := by
  have hw : Real.log (SU2WilsonAveragedBlock.wilsonDensity n β U) =
      -β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U :=
    SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction n β U
  rw [Real.log_mul (SU2WilsonAveragedBlock.wilsonDensity_pos n β U).ne'
    (SU2WilsonAveragedBlock.density_pos n (α*β) (V,U)).ne',hw]
  unfold jointCost
  rw [sum_relativeKernelCost_eq_log_density]
  ring

theorem jointCost_ge_classicalAction {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    β*classicalAction α V U≤jointCost β α V U := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) =>
    relativeKernelCost_ge (mul_nonneg hα hβ) (norm_mean_le U l) (V l))
  rw [← mul_sum] at h
  unfold classicalAction jointCost softPenalty
  nlinarith

theorem jointCost_le_classicalAction_add {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
    jointCost β α V U≤β*classicalAction α V U+
      (Fintype.card (Link 4 n):ℝ)*kernelCorrection (α*β) := by
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) =>
    relativeKernelCost_le (mul_nonneg hα hβ) (mean U l) (V l))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  unfold classicalAction jointCost softPenalty
  nlinarith

theorem jointCost_ge_of_mean_zero {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (V : SU2WilsonAveragedBlock.Field n) (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (l : Link 4 n) (hM : mean U l=0) : β/1024≤jointCost β α V U := by
  have h := mul_le_mul_of_nonneg_left (classicalAction_ge_of_mean_zero hα V U l hM) hβ
  have h' : β/1024≤β*classicalAction α V U := by simpa only [mul_one_div] using h
  exact h'.trans (jointCost_ge_classicalAction hβ hα V U)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical
