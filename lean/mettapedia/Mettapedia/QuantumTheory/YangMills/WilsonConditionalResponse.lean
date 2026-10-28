import Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird

/-!
# Local response of the actual Wilson conditional Hessian

Exponentially growing tests in the nonlinear mixed-Hessian inequality
give a counting-sum bound for a localized inverse column. The Hessian is
that of the actual primitive conditional Hamiltonian, including the
normalized kernel and Haar Jacobian. This is a regular-chart estimate;
no generated-law or chart-complement estimate is assumed to follow.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalResponse
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional
open WilsonConditionalKinetic WilsonConditionalCenter
open Mettapedia.ProbabilityTheory.LocalConvexity

def growingWeight (n : ℕ) (o i : RootIndex n) : ℝ :=
  Real.exp (centerRate*dist (SU2WilsonAveragedResolvent.origin n 0 o)
    (SU2WilsonAveragedResolvent.origin n 0 i))

lemma growingWeight_pos (n : ℕ) (o i : RootIndex n) : 0 < growingWeight n o i := Real.exp_pos _

@[simp] lemma growingWeight_self (n : ℕ) (o : RootIndex n) : growingWeight n o o=1 := by
  simp only [growingWeight,dist_self,mul_zero,Real.exp_zero]

lemma growingWeight_trace (n : ℕ) (o : RootIndex n) :
    (∑ i : RootIndex n,(growingWeight n o i)⁻¹^2) ≤ centerWeightMass := by
  have he (i : RootIndex n) : (growingWeight n o i)⁻¹=weight n o i := by
    rw [growingWeight,←Real.exp_neg]
    rw [weight,neg_mul]
  simp_rw [he]
  exact centerWeight_mass_le n o

lemma growingWeight_oscillation (n : ℕ) (o i k : RootIndex n)
    (hd : dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k) ≤ 4) :
    |growingWeight n o i-growingWeight n o k| ≤ (8*centerRate)*growingWeight n o k := by
  have hh := exp_distance_oscillation (a := centerRate) (R := 4)
    (by rw [abs_of_pos centerRate_pos];linarith only [centerRate_le])
    (SU2WilsonAveragedResolvent.origin n 0 o) (SU2WilsonAveragedResolvent.origin n 0 i)
    (SU2WilsonAveragedResolvent.origin n 0 k) hd
  rw [abs_of_pos centerRate_pos] at hh
  dsimp only [growingWeight]
  convert! hh using 1
  ring


def inverseColumnBudget : ℝ := (2/centerGap)*Real.sqrt centerWeightMass

lemma inverseColumnBudget_pos : 0 < inverseColumnBudget :=
  mul_pos (div_pos (by norm_num) centerGap_pos) (Real.sqrt_pos.mpr centerWeightMass_pos)

/-- A beta-scaled one-root force has an actual Hessian inverse with a
counting-sum norm bounded before the coupling, volume and retained field. -/
theorem exists_local_inverse (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy
        (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
    ∃ v : Tangent n,
      (∀ w : Tangent n,fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B v w=β*⟪u,w o⟫_ℝ) ∧
      (∑ i : RootIndex n,‖v i‖) ≤ inverseColumnBudget := by
  let H := hamiltonian n β α V
  let D := fderiv ℝ (fderiv ℝ H) B
  let f : Tangent n →L[ℝ] ℝ := (β • innerSL ℝ u).comp (ContinuousLinearMap.proj o)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hpos (v : Tangent n) (hv : v ≠ 0) : 0 < D v v :=
    lt_of_lt_of_le (mul_pos (mul_pos hβ0 centerGap_pos) ((mass_pos_iff v).mpr hv))
      (hamiltonian_hessian_lower n hα4 hα8 hp hβ0 hlarge V B v hB hV)
  obtain ⟨v,hv⟩ := exists_bilinear_solve D hpos f
  have hsolve (w : Tangent n) : D v w=β*⟪u,w o⟫_ℝ := hv w
  refine ⟨v,hsolve,?_⟩
  have hgap := hamiltonian_mixed_hessian n hα4 hα8 hp hβ hlarge V B v hB hV
    (growingWeight n o) (fun i => (growingWeight_pos n o i).le) (growingWeight_oscillation n o)
  change (β*centerGap/2)*mass (scale (growingWeight n o) v) ≤
    D v (scale (fun i => (growingWeight n o i)^2) v) at hgap
  rw [hsolve] at hgap
  have hforce : (β*centerGap/2)*mass (scale (growingWeight n o) v) ≤ β*‖v o‖ := by
    apply hgap.trans
    simp only [scale,growingWeight_self,one_pow,one_smul]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm u (v o)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)) hβ0.le
  have hh := l1_le_of_weighted_coercivity (growingWeight n o) (growingWeight_pos n o) v o
    (growingWeight_self n o) (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) hβ0.le
    centerWeightMass_pos.le (growingWeight_trace n o) hforce
  have he : β/(β*centerGap/2)=2/centerGap := by field_simp
  simpa only [he,inverseColumnBudget] using hh

def meanBiasBudget : ℝ := WilsonConditionalThird.meanScoreBiasBudget*inverseColumnBudget

lemma meanBiasBudget_pos : 0 < meanBiasBudget :=
  mul_pos WilsonConditionalThird.meanScoreBiasBudget_pos inverseColumnBudget_pos

/-- The actual normalized chart mean differs from its stationary minimum
by order `1 / beta` at each root. The same center retains all selected
second moments; both assertions are uniform in the volume. -/
theorem exists_centered_mean_bias (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ centerConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      (∀ T : Finset (RootIndex n),
        (∫ X in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ T,‖X i-b i‖^2)*Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            WilsonConditionalFluctuations.fluctuationEntropy*(T.card : ℝ)/β) ∧
      ∀ (o : RootIndex n) (u : Vector),‖u‖ ≤ 1 →
        |∫ X in Metric.closedBall 0 calibratedRadius,
          ⟪u,X o-b o⟫_ℝ*Real.exp (-hamiltonian n β α V X)| /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            meanBiasBudget/β := by
  obtain ⟨b,hb,hb2,hstat,hmin,hM,_hR,hL⟩ :=
    WilsonConditionalThird.exists_centered_linear_response_bias p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,hM,?_⟩
  intro o u hu
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hbn (i : RootIndex n) : ‖b i‖ ≤ calibratedRadius :=
    (hb2 i).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨v,hv,hvbound⟩ := exists_local_inverse n hα4 hα8 hp hβ1 hlarge V b hbn hV o u hu
  have hc := (contDiffAt_hamiltonian n β α V b calibratedRadius_pos.le
    (min_le_left _ _) hbn).isSymmSndFDerivAt (by norm_num)
  have hpoint (X : Tangent n) : fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) b (X-b) v=
      β*⟪u,X o-b o⟫_ℝ := by
    rw [hc.eq,hv]
    rfl
  have hh := (hL v).trans (mul_le_mul_of_nonneg_left hvbound
    WilsonConditionalThird.meanScoreBiasBudget_pos.le)
  simp only [hpoint,mul_assoc,integral_const_mul,abs_mul,abs_of_pos hβ0,mul_div_assoc] at hh
  apply (le_div_iff₀ hβ0).mpr
  change _ ≤ WilsonConditionalThird.meanScoreBiasBudget*inverseColumnBudget
  nlinarith only [hh]

/-- The entire conditional mean displacement is small in the root sup
norm, with no color or volume multiplicity. Its defining measure is the
actual normalized regular-chart law. -/
theorem exists_centered_mean_norm (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ centerConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      (∀ T : Finset (RootIndex n),
        (∫ X in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ T,‖X i-b i‖^2)*Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            WilsonConditionalFluctuations.fluctuationEntropy*(T.card : ℝ)/β) ∧
      ‖∫ X : Tangent n,X-b
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -hamiltonian n β α V X))‖ ≤ meanBiasBudget/β := by
  obtain ⟨b,hb,hb2,hstat,hmin,hM,hmean⟩ := exists_centered_mean_bias p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,hM,?_⟩
  let H := hamiltonian n β α V
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let m : Tangent n := ∫ X,X-b ∂μ
  have hi : Integrable (fun X : Tangent n => X-b) μ :=
    WilsonConditionalFluctuations.chart_displacement_integrable n β α V b
  have hZ := WilsonConditionalFluctuations.chart_partition_pos n β α V
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hβ)
  have hc : 0 ≤ meanBiasBudget/β := div_nonneg meanBiasBudget_pos.le hβ0.le
  have hroot (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
      |⟪u,m o⟫_ℝ| ≤ meanBiasBudget/β := by
    let L : Tangent n →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.proj o)
    have he : (∫ X,⟪u,X o-b o⟫_ℝ ∂μ)=⟪u,m o⟫_ℝ := L.integral_comp_comm hi
    rw [←he,Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,
      abs_div,abs_of_pos hZ]
    exact hmean o u hu
  change ‖m‖ ≤ meanBiasBudget/β
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro o
  by_cases hz : m o=0
  · simpa only [hz,norm_zero] using hc
  · let u : Vector := ‖m o‖⁻¹ • m o
    have hu : ‖u‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℝ) hz).le
    have hh := hroot o u hu
    have he : ⟪u,m o⟫_ℝ=‖m o‖ := by
      dsimp only [u]
      rw [real_inner_smul_left,real_inner_self_eq_norm_mul_norm,←mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
    rwa [he,abs_norm] at hh

def markMeanBudget (cMean cMoment : ℝ) : ℝ := 12*cMean+4752*cMoment

/-- The signed mean displacement and selected second moments bound the
actual Wilson marks under one probability law. Integrability and the
chart support of that law are retained explicitly. -/
theorem selected_wilson_mean_le (n : ℕ) (V : Field n) (μ : Measure (Tangent n))
    [IsProbabilityMeasure μ] (b : Tangent n) {β cMean cMoment : ℝ} (hβ0 : 0 < β)
    (hcMoment : 0 ≤ cMoment)
    (hb66 : ∀ i,‖b i‖ ≤ (1/66:ℝ))
    (hmem : ∀ᵐ X ∂μ,∀ i,‖X i‖ ≤ 1)
    (hiδ : Integrable (fun X : Tangent n => X-b) μ)
    (himark : ∀ q : Plaquette 4 (doubleIndex n),
      Integrable (fun X : Tangent n => finePlaquetteMark n 0 V q X) μ)
    (hiSquares : ∀ S : Finset (RootIndex n),Integrable (fun X => ∑ i ∈ S,‖X i-b i‖^2) μ)
    (hM : ∀ S : Finset (RootIndex n),(∫ X,∑ i ∈ S,‖X i-b i‖^2 ∂μ) ≤ cMoment*(S.card : ℝ)/β)
    (hmean : ‖∫ X : Tangent n,X-b ∂μ‖ ≤ cMean/β) :
    ∀ T : Finset (Plaquette 4 (doubleIndex n)),
      β*|(∫ X : Tangent n,(∑ q ∈ T,finePlaquetteMark n 0 V q X) ∂μ)-
        ∑ q ∈ T,finePlaquetteMark n 0 V q b| ≤ markMeanBudget cMean cMoment*(T.card : ℝ) := by
  let m : Tangent n := ∫ X,X-b ∂μ
  have hsingle (q : Plaquette 4 (doubleIndex n)) :
      |(∫ X : Tangent n,finePlaquetteMark n 0 V q X ∂μ)-finePlaquetteMark n 0 V q b| ≤
        markMeanBudget cMean cMoment/β := by
    let F : Tangent n → ℝ := finePlaquetteMark n 0 V q
    let L : Tangent n →L[ℝ] ℝ := fderiv ℝ F b
    let R (X : Tangent n) := F X-F b-L (X-b)
    let S : Finset (RootIndex n) := factorSupport n 0 (.inl q)
    let D (X : Tangent n) := ∑ i ∈ S,‖X i-b i‖^2
    have hiR : Integrable R μ := ((himark q).sub (integrable_const (F b))).sub (L.integrable_comp hiδ)
    have hiRa : Integrable (fun X => |R X|) μ := by
      simpa only [Real.norm_eq_abs] using hiR.norm
    have hiD : Integrable D μ := hiSquares S
    have hMD : (∫ X,D X ∂μ) ≤ (33*cMoment)/β := by
      have hc : (S.card : ℝ) ≤ 33 := by exact_mod_cast card_factorSupport_le n 0 (.inl q)
      exact (hM S).trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc hcMoment)
          hβ0.le).trans_eq (by ring))
    have hrem : (∫ X,|R X| ∂μ) ≤
        (4752*cMoment)/β := by
      have hh : (∫ X,|R X| ∂μ) ≤ ∫ X,144*D X ∂μ := by
        apply integral_mono_ae hiRa (hiD.const_mul 144)
        filter_upwards [hmem] with X hX
        have he := WilsonConditionalThird.finePlaquetteMark_remainder_local n V b X
          (fun i => (hb66 i).trans (by norm_num)) hX q
        exact he
      rw [integral_const_mul] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left hMD (by norm_num : (0:ℝ) ≤ 144)).trans_eq (by ring))
    have hlinear : |∫ X,L (X-b) ∂μ| ≤ 12*(cMean/β) := by
      rw [L.integral_comp_comm hiδ]
      have hL : ‖L‖ ≤ 12 := finePlaquetteMark_fderiv_bound n 0 V q b hb66
      exact (L.le_opNorm m).trans (mul_le_mul hL hmean (norm_nonneg _) (by norm_num))
    have he : ((∫ X,F X ∂μ)-F b)=(∫ X,L (X-b) ∂μ)+∫ X,R X ∂μ := by
      have hh : (∫ X,R X ∂μ)=((∫ X,F X ∂μ)-F b)-(∫ X,L (X-b) ∂μ) := by
        dsimp only [R]
        rw [integral_sub (f := fun X => F X-F b) (g := fun X => L (X-b))
          ((himark q).sub (integrable_const (F b))) (L.integrable_comp hiδ),
          integral_sub (f := F) (g := fun _ => F b) (himark q) (integrable_const (F b)),integral_const]
        simp only [probReal_univ,one_smul]
      linarith only [hh]
    have hn : |∫ X,R X ∂μ| ≤ ∫ X,|R X| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) R
    calc
      _ = |(∫ X,L (X-b) ∂μ)+∫ X,R X ∂μ| := congrArg abs he
      _ ≤ |∫ X,L (X-b) ∂μ|+|∫ X,R X ∂μ| := abs_add_le _ _
      _ ≤ 12*(cMean/β)+(4752*cMoment)/β :=
        add_le_add hlinear (hn.trans hrem)
      _ = _ := by unfold markMeanBudget;ring
  intro T
  rw [integral_finsetSum T (fun q _ => himark q),←Finset.sum_sub_distrib]
  calc
    _ ≤ β*(∑ q ∈ T,|(∫ X,finePlaquetteMark n 0 V q X ∂μ)-finePlaquetteMark n 0 V q b|) :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hβ0.le
    _ ≤ β*(∑ _q ∈ T,markMeanBudget cMean cMoment/β) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hsingle q)) hβ0.le
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      field_simp [hβ0.ne']


def plaquetteMeanBudget : ℝ :=
  markMeanBudget meanBiasBudget WilsonConditionalFluctuations.fluctuationEntropy

lemma plaquetteMeanBudget_pos : 0 < plaquetteMeanBudget := by
  unfold plaquetteMeanBudget markMeanBudget
  positivity [meanBiasBudget_pos,WilsonConditionalFluctuations.fluctuationEntropy_pos]

/-- The actual Wilson plaquette energy has a beta-scaled mean response
bounded by the number of selected plaquettes. All expectations use the
same normalized conditional law and the same actual stationary center. -/
theorem exists_wilson_mark_mean_bias (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ centerConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      (∀ S : Finset (RootIndex n),
        (∫ X in Metric.closedBall 0 calibratedRadius,
          (∑ i ∈ S,‖X i-b i‖^2)*Real.exp (-hamiltonian n β α V X)) /
          (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-hamiltonian n β α V X)) ≤
            WilsonConditionalFluctuations.fluctuationEntropy*(S.card : ℝ)/β) ∧
      (‖∫ X : Tangent n,X-b
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -hamiltonian n β α V X))‖ ≤ meanBiasBudget/β) ∧
      ∀ T : Finset (Plaquette 4 (doubleIndex n)),
        β*|(∫ X : Tangent n,(∑ q ∈ T,finePlaquetteMark n 0 V q X)
          ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
            (fun X => -hamiltonian n β α V X)))-∑ q ∈ T,finePlaquetteMark n 0 V q b| ≤
              plaquetteMeanBudget*(T.card : ℝ) := by
  obtain ⟨b,hb,hb2,hstat,hmin,hM,hmean⟩ := exists_centered_mean_norm p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,hM,hmean,?_⟩
  let H := hamiltonian n β α V
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  have : IsProbabilityMeasure μ := WilsonConditionalFluctuations.chart_probability n β α V
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hβ)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmem : ∀ᵐ X ∂μ,∀ i,‖X i‖ ≤ 1 := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
    have hn : ‖X‖ ≤ calibratedRadius := by
      simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    intro i
    exact ((norm_le_pi_norm X i).trans hn).trans ((min_le_left _ _).trans (by norm_num))
  have hb66 (i : RootIndex n) : ‖b i‖ ≤ (1/66:ℝ) :=
    (hb2 i).trans ((div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2)).trans (min_le_left _ _))
  have himark (q : Plaquette 4 (doubleIndex n)) :
      Integrable (fun X : Tangent n => finePlaquetteMark n 0 V q X) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (contDiff_finePlaquetteMark n 0 V q).continuous hK 1).integrable le_rfl
  have hiD (S : Finset (RootIndex n)) : Integrable (fun X => ∑ i ∈ S,‖X i-b i‖^2) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (by fun_prop) hK 1).integrable le_rfl
  have hMD (S : Finset (RootIndex n)) : (∫ X,∑ i ∈ S,‖X i-b i‖^2 ∂μ) ≤
      WilsonConditionalFluctuations.fluctuationEntropy*(S.card : ℝ)/β := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact hM S
  exact selected_wilson_mean_le n V μ b hβ0 WilsonConditionalFluctuations.fluctuationEntropy_pos.le
    hb66 hmem (WilsonConditionalFluctuations.chart_displacement_integrable n β α V b)
    himark hiD hMD hmean

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalResponse
