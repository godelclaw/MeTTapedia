import Mettapedia.QuantumTheory.YangMills.WilsonConditionalResponse

/-!
# Physical Wilson sources in the conditional chart

A source is a selected sum of the actual fine plaquette energies. Its
Hessian has a volume-independent counting bound and the same finite
interaction range as the primitive conditional Hamiltonian. A fixed
positive source interval preserves weighted conditional coercivity.
The source-dependent minimum stays inside the fixed chart and is
Lipschitz in the source parameter. Normalized physical-source entropy is
proved in `WilsonConditionalSourceEntropy`; the chart complement remains
a separate obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional
open SU2WilsonBlockIntegration SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedClassical SU2WilsonAveragedCurvature
open WilsonConditionalKinetic WilsonConditionalCenter
open Mettapedia.ProbabilityTheory.LocalConvexity

def selectedEnergy (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (X : Tangent n) : ℝ := ∑ q ∈ T,finePlaquetteMark n 0 V q X

lemma contDiff_selectedEnergy (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : ContDiff ℝ ω (selectedEnergy n V T) :=
  ContDiff.sum (fun q _ => contDiff_finePlaquetteMark n 0 V q)

lemma selected_support_sum_le (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i) :
    (∑ q ∈ T,∑ i ∈ factorSupport n 0 (.inl q),a i) ≤ 67*∑ i,a i := by
  have hh : (∑ q ∈ T,∑ i ∈ factorSupport n 0 (.inl q),a i) ≤
      ∑ f : FactorIndex n 0,∑ i ∈ factorSupport n 0 f,a i := by
    have ht : (∑ q ∈ T,∑ i ∈ factorSupport n 0 (.inl q),a i) ≤
        ∑ q : Plaquette 4 (doubleIndex n),∑ i ∈ factorSupport n 0 (.inl q),a i :=
      Finset.sum_le_univ_sum_of_nonneg (fun q => Finset.sum_nonneg (fun i _ => ha i))
    apply ht.trans
    rw [Fintype.sum_sum_type]
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun i _ => ha i))
  exact hh.trans (WilsonConditionalThird.factor_support_sum_le n a ha)

/-- The source force vanishes linearly with the retained plaquette chords.
This retains the physical reference lift, including its nonflat backgrounds. -/
lemma selectedEnergy_force_bound (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    |fderiv ℝ (selectedEnergy n V T) 0 A| ≤ 18*θ*∑ i,‖A i‖ := by
  let U (t : ℝ) := rootedChart n V (t • A)
  let a := rootedAmplitude n (fun i => 3*‖A i‖)
  have hj (q : Plaquette 4 (doubleIndex n)) :=
    relativeUnitCurveJet_holonomy U U a (rootedRay_jet n V A) q
  have hb (q : Plaquette 4 (doubleIndex n)) :
      |fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 A| ≤
        θ*∑ i : Fin 4,a (linkAt q i) := by
    have hh := potential_first_bound (hj q).left
      (by simpa only [U,zero_smul,rootedChart_zero] using fine_reference_chord V hθ hV q)
    have hF : DifferentiableAt ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 :=
      ((contDiff_finePlaquetteMark n 0 V q).differentiable (by simp)).differentiableAt
    have hr : HasDerivAt (fun t : ℝ => t • A) A 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const A
    have heq : (fun t : ℝ => finePlaquetteMark n 0 V q (t • A)) =
        (fun t => potential (holonomy (fun i => U t (linkAt q i)))) := rfl
    have hF' : HasFDerivAt (fun X : Tangent n => finePlaquetteMark n 0 V q X)
        (fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0)
        ((fun t : ℝ => t • A) 0) := by simpa only [zero_smul] using hF.hasFDerivAt
    have hd := hF'.comp_hasDerivAt (0:ℝ) hr
    change HasDerivAt (fun t : ℝ => finePlaquetteMark n 0 V q (t • A))
      (fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 A) 0 at hd
    rw [heq] at hd
    rwa [hd.deriv] at hh
  have hc (q : Plaquette 4 (doubleIndex n)) :
      DifferentiableAt ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 :=
    ((contDiff_finePlaquetteMark n 0 V q).differentiable (by simp)).differentiableAt
  have he : fderiv ℝ (selectedEnergy n V T) 0 A =
      ∑ q ∈ T,fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 A := by
    unfold selectedEnergy
    rw [fderiv_fun_sum (fun q hq => hc q)]
    simp only [_root_.sum_apply]
  rw [he]
  calc
    _ ≤ ∑ q ∈ T,|fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) 0 A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ T,θ*∑ i : Fin 4,a (linkAt q i) := Finset.sum_le_sum (fun q _ => hb q)
    _ ≤ ∑ q : Plaquette 4 (doubleIndex n),θ*∑ i : Fin 4,a (linkAt q i) := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro q
      exact mul_nonneg hθ (hj q).left.nonneg
    _ = _ := by
      rw [←Finset.mul_sum,sum_linkAt_total,rootedAmplitude_sum]
      simp only [←Finset.mul_sum]
      ring

lemma hessian_selectedEnergy (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n) :
    fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A C =
      ∑ q ∈ T,fderiv ℝ (fderiv ℝ
        (fun X : Tangent n => finePlaquetteMark n 0 V q X)) B A C := by
  unfold selectedEnergy
  have hc (q : Plaquette 4 (doubleIndex n)) :
      ContDiffAt ℝ 2 (fun X : Tangent n => finePlaquetteMark n 0 V q X) B :=
    ((contDiff_finePlaquetteMark n 0 V q).of_le (by simp)).contDiffAt
  have hh := iteratedFDeriv_fun_sum_apply (n := 2) (x := B) (fun q (_ : q ∈ T) => hc q)
  have he := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ => L ![A,C]) hh
  simpa only [selectedEnergy,_root_.sum_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,WilsonDyadicGeometry.scaleIndex,
    SU2WilsonAveragedRootedHistory.NoiseIndex,
    SU2WilsonAveragedRootedHistory.noiseIndexFintype] using he

lemma selectedEnergy_hessian_bound (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A A| ≤ 9648*mass A := by
  rw [hessian_selectedEnergy]
  calc
    _ ≤ ∑ q ∈ T,|fderiv ℝ (fderiv ℝ
        (fun X : Tangent n => finePlaquetteMark n 0 V q X)) B A A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ T,144*(∑ i ∈ factorSupport n 0 (.inl q),‖A i‖^2) := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using
        WilsonConditionalThird.finePlaquetteMark_hessian_local n V B A hB q
    _ = 144*(∑ q ∈ T,∑ i ∈ factorSupport n 0 (.inl q),‖A i‖^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 144*(67*∑ i : RootIndex n,‖A i‖^2) :=
      mul_le_mul_of_nonneg_left (selected_support_sum_le n T _ (fun i => sq_nonneg _)) (by norm_num)
    _ = _ := by unfold mass;ring

lemma selectedEnergy_hessian_range (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (i k : RootIndex n)
    (hd : 4 < dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B (Pi.single i u) (Pi.single k v)=0 := by
  rw [hessian_selectedEnergy]
  apply Finset.sum_eq_zero
  intro q hq
  let F : Tangent n → ℝ := finePlaquetteMark n 0 V q
  have hdep : _root_.DependsOn F {j : RootIndex n | j ∈ factorSupport n 0 (.inl q)} := by
    have hh := logFactor_depends n 1 0 V (.inl q)
    rw [logFactor_finePlaquetteMark] at hh
    exact hh
  have hc : ContDiffAt ℝ 2 F B := ((contDiff_finePlaquetteMark n 0 V q).of_le (by simp)).contDiffAt
  change fderiv ℝ (fderiv ℝ F) B (Pi.single i u) (Pi.single k v)=0
  rcases factor_separates n i k hd (.inl q) with hi | hk
  · rw [(hc.isSymmSndFDerivAt (by norm_num)).eq]
    exact hessian_single_eq_zero_of_dependsOn hdep hi u B (Pi.single k v) hc
  · exact hessian_single_eq_zero_of_dependsOn hdep hk v B (Pi.single i u) hc

lemma selectedEnergy_hessian_entry (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (i k : RootIndex n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B (Pi.single i u) (Pi.single k v)| ≤
      hessianMajorant n 1 i k*‖u‖*‖v‖ := by
  by_cases hd : dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k) ≤ 4
  · have hc : ContDiffAt ℝ ω (selectedEnergy n V T) B := (contDiff_selectedEnergy n V T).contDiffAt
    have hu : (9648:ℝ) ≤ hessianUpper := by
      unfold hessianUpper
      have hp := Real.exp_pos (2:ℝ)
      linarith only [hp]
    have h := bilinear_single_bound (fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B)
      hessianUpper_pos.le (fun A C => (hc.isSymmSndFDerivAt (by norm_num)).eq A C)
      (fun A => (selectedEnergy_hessian_bound n V T B A hB).trans
        (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) i k u v
    simpa only [hessianMajorant,ite_eq_left hd,mul_one] using h
  · rw [hessianMajorant,ite_eq_right hd,zero_mul,zero_mul,
      selectedEnergy_hessian_range n V T B i k (lt_of_not_ge hd) u v,abs_zero]

def sourceCurvatureBudget : ℝ := 9648+(8*centerRate)*rowBudget
lemma sourceCurvatureBudget_pos : 0 < sourceCurvatureBudget := by
  unfold sourceCurvatureBudget
  positivity [centerRate_pos,rowBudget_pos]

def sourceRate : ℝ := min (1/2) (centerGap/(4*sourceCurvatureBudget))
lemma sourceRate_pos : 0 < sourceRate := lt_min (by norm_num)
  (div_pos centerGap_pos (mul_pos (by norm_num) sourceCurvatureBudget_pos))
lemma sourceRate_le_half : sourceRate ≤ 1/2 := min_le_left _ _
lemma sourceRate_budget : sourceRate*sourceCurvatureBudget ≤ centerGap/4 := by
  have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2) (centerGap/(4*sourceCurvatureBudget)))
    sourceCurvatureBudget_pos.le
  exact hh.trans_eq (by field_simp [sourceCurvatureBudget_pos.ne'])

lemma selectedEnergy_weighted_hessian_bound (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (s : RootIndex n → ℝ) (hs : ∀ i,0 ≤ s i)
    (hosc : ∀ i k,dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k) ≤ 4 → |s i-s k| ≤ (8*centerRate)*s k) :
    |fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A (scale (fun i => (s i)^2) A)| ≤
      sourceCurvatureBudget*mass (scale s A) := by
  let D := fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B
  have hh := bilinear_localization_error D (hessianMajorant n 1) s A
    (hessianMajorant_nonneg n zero_le_one) hs (mul_nonneg (by norm_num) centerRate_pos.le)
    (by simpa only [one_mul] using hessianMajorant_row n zero_le_one)
    (by simpa only [one_mul] using hessianMajorant_column n zero_le_one)
    (fun i k => selectedEnergy_hessian_entry n V T B hB i k (A i) (A k))
    (fun i k h => hosc i k (by by_contra hn;exact h (ite_eq_right hn)))
  have hc := (((contDiff_selectedEnergy n V T).contDiffAt (x := B)).isSymmSndFDerivAt (by norm_num)).eq A
    (scale (fun i => (s i)^2) A)
  rw [hc]
  have ht := abs_le.mp hh
  have hd := abs_le.mp (selectedEnergy_hessian_bound n V T B (scale s A) hB)
  apply abs_le.mpr
  dsimp only [sourceCurvatureBudget,D] at *
  constructor <;> nlinarith only [ht.1,ht.2,hd.1,hd.2]

def sourceHamiltonian (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  hamiltonian n β α V X-t*β*selectedEnergy n V T X

lemma sourceHamiltonian_fderiv (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius) :
    fderiv ℝ (sourceHamiltonian n β α V T t) B C =
      fderiv ℝ (hamiltonian n β α V) B C-t*β*fderiv ℝ (selectedEnergy n V T) B C := by
  have hH : DifferentiableAt ℝ (hamiltonian n β α V) B :=
    (contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (selectedEnergy n V T) B :=
    ((contDiff_selectedEnergy n V T).differentiable (by simp)).differentiableAt
  exact congrArg (fun L : Tangent n →L[ℝ] ℝ => L C)
    (hH.hasFDerivAt.sub (hF.hasFDerivAt.const_mul (t*β))).fderiv

lemma sourceHamiltonian_hessian (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius) :
    fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B A C =
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A C-
      t*β*fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A C := by
  have hH := contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB
  have hF : ContDiffAt ℝ 2 (selectedEnergy n V T) B :=
    ((contDiff_selectedEnergy n V T).of_le (by simp : (2:ℕ∞ω) ≤ ω)).contDiffAt
  have heq : sourceHamiltonian n β α V T t =
      (hamiltonian n β α V)-(fun X : Tangent n => (t*β) • selectedEnergy n V T X) := rfl
  rw [heq]
  have hscale : ContDiffAt ℝ 2 (fun X : Tangent n => (t*β) • selectedEnergy n V T X) B :=
    hF.const_smul (t*β)
  have hh := iteratedFDeriv_sub_apply hH hscale
  have ht := iteratedFDeriv_const_smul_apply' (a := t*β) hF
  rw [ht] at hh
  have he := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ => L ![A,C]) hh
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

lemma contDiffAt_sourceHamiltonian (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    {r : ℝ} (hr : 0 ≤ r) (hrsmall : r ≤ 1/66) (hB : ∀ i,‖B i‖ ≤ r) :
    ContDiffAt ℝ 2 (sourceHamiltonian n β α V T t) B :=
  (contDiffAt_hamiltonian n β α V B hr hrsmall hB).sub
    (contDiffAt_const.mul (((contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt))

lemma sourceHamiltonian_force_bound (n : ℕ) {β α t θ : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) (V : Field n)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    |fderiv ℝ (sourceHamiltonian n β α V T t) 0 A| ≤ 36*β*θ*∑ i,‖A i‖ := by
  have hH : DifferentiableAt ℝ (hamiltonian n β α V) 0 :=
    (contDiffAt_hamiltonian n β α V 0 calibratedRadius_pos.le (min_le_left _ _)
      (by simpa only [Pi.zero_apply,norm_zero] using fun _ : RootIndex n => calibratedRadius_pos.le)).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (selectedEnergy n V T) 0 :=
    ((contDiff_selectedEnergy n V T).differentiable (by simp)).differentiableAt
  have he : fderiv ℝ (sourceHamiltonian n β α V T t) 0 A =
      fderiv ℝ (hamiltonian n β α V) 0 A-t*β*fderiv ℝ (selectedEnergy n V T) 0 A := by
    have hh := hH.hasFDerivAt.sub (hF.hasFDerivAt.const_mul (t*β))
    exact congrArg (fun L : Tangent n →L[ℝ] ℝ => L A) hh.fderiv

  rw [he]
  have hs := Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset (RootIndex n))) => norm_nonneg (A i))
  have hterm : |t*β*fderiv ℝ (selectedEnergy n V T) 0 A| ≤
      t*β*(18*θ*∑ i,‖A i‖) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (selectedEnergy_force_bound n V hθ hV T A) (mul_nonneg ht0 hβ)
  have hh := (abs_sub _ _).trans
    (add_le_add (logHamiltonian_force_bound n hβ hα hθ V hV A) hterm)
  have ht := mul_le_of_le_one_left (mul_nonneg hβ (mul_nonneg hθ hs)) ht1
  nlinarith only [hh,ht]

/-- A fixed physical source interval preserves actual conditional
coercivity, uniformly in the selected plaquettes and the volume. -/
theorem sourceHamiltonian_weighted_hessian (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (s : RootIndex n → ℝ) (hs : ∀ i,0 ≤ s i)
    (hosc : ∀ i k,dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k) ≤ 4 → |s i-s k| ≤ (8*centerRate)*s k) :
    (β*centerGap/4)*mass (scale s A) ≤
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B A (scale (fun i => (s i)^2) A) := by
  rw [sourceHamiltonian_hessian n β α V T t B A _ hB]
  have hg := hamiltonian_mixed_hessian n hα4 hα8 hp hβ hlarge V B A hB hV s hs hosc
  have hf := (abs_le.mp (selectedEnergy_weighted_hessian_bound n V T B A
    (fun i => (hB i).trans ((min_le_left _ _).trans (by norm_num))) s hs hosc)).2
  have htB := (mul_le_mul_of_nonneg_right ht sourceCurvatureBudget_pos.le).trans sourceRate_budget
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hh := mul_le_mul_of_nonneg_left hf (mul_nonneg ht0 hβ0)
  have hm : 0 ≤ mass (scale s A) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc' := mul_le_mul_of_nonneg_right htB (mul_nonneg hβ0 hm)
  nlinarith only [hg,hh,hc']

lemma sourceHamiltonian_hessian_lower (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (β*centerGap/4)*mass A ≤ fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B A A := by
  have hh := sourceHamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge ht0 ht V B A hB hV T
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => by
      simpa only [sub_self,abs_zero,mul_one] using mul_nonneg (by norm_num : (0:ℝ) ≤ 8) centerRate_pos.le)
  have he (v : Tangent n) : scale (fun _ : RootIndex n => (1:ℝ)) v=v := by
    funext i
    change (1:ℝ) • v i=v i
    exact one_smul ℝ (v i)
  simpa only [one_pow,he] using hh

lemma selectedEnergy_fderiv_bound (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) :
    ‖fderiv ℝ (selectedEnergy n V T) B‖ ≤ 12*(T.card : ℝ) := by
  have hc (q : Plaquette 4 (doubleIndex n)) :
      DifferentiableAt ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) B :=
    ((contDiff_finePlaquetteMark n 0 V q).differentiable (by simp)).differentiableAt
  unfold selectedEnergy
  rw [fderiv_fun_sum (fun q (_ : q ∈ T) => hc q)]
  calc
    _ ≤ ∑ q ∈ T,‖fderiv ℝ (fun X : Tangent n => finePlaquetteMark n 0 V q X) B‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ T,(12:ℝ) := Finset.sum_le_sum (fun q _ => finePlaquetteMark_fderiv_bound n 0 V q B hB)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];ring

/-- The actual minimizing fields vary continuously with the physical
source. The finite selected-set factor here is used for continuity;
it is not an entropy constant propagated through scales. -/
theorem source_centers_lipschitz (n : ℕ) {α β p t u : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b c : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hc : ‖c‖ ≤ calibratedRadius)
    (hbstat : fderiv ℝ (sourceHamiltonian n β α V T t) b=0)
    (hcstat : fderiv ℝ (sourceHamiltonian n β α V T u) c=0) :
    ‖c-b‖ ≤ (48*(T.card : ℝ)/centerGap)*|u-t| := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  let A := c-b
  have hseg (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+v • A) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm c i).trans hc) hv
  have heScale (v : Tangent n) : scale (fun _ : RootIndex n => (1:ℝ)) v=v := by
    funext i
    change (1:ℝ) • v i=v i
    exact one_smul ℝ (v i)
  have hg := weighted_gradient_lower_from (sourceHamiltonian n β α V T t) (fun _ => 1) b A
    (fun v hv => contDiffAt_sourceHamiltonian n β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg v hv))
    (fun v hv => by
      simpa only [one_pow,heScale] using
        sourceHamiltonian_hessian_lower n hα4 hα8 hp hβ hlarge ht0 ht V _ A (hseg v hv) hV T)
  have hec : b+A=c := by dsimp only [A];abel
  rw [hec,hbstat] at hg
  simp only [heScale,one_pow,_root_.zero_apply,sub_zero] at hg
  have hcc (i : RootIndex n) : ‖c i‖ ≤ calibratedRadius := (norm_le_pi_norm c i).trans hc
  have he : fderiv ℝ (sourceHamiltonian n β α V T t) c A =
      (u-t)*β*fderiv ℝ (selectedEnergy n V T) c A := by
    have h1 := sourceHamiltonian_fderiv n β α V T t c A hcc
    have h2 := sourceHamiltonian_fderiv n β α V T u c A hcc
    rw [hcstat] at h2
    simp only [_root_.zero_apply] at h2
    nlinarith only [h1,h2]
  rw [he] at hg
  have hf : (u-t)*β*fderiv ℝ (selectedEnergy n V T) c A ≤
      |u-t| *β*((12*(T.card : ℝ))*‖A‖) :=
    (le_abs_self ((u-t)*β*fderiv ℝ (selectedEnergy n V T) c A)).trans
    (by
      rw [abs_mul,abs_mul,abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ (selectedEnergy n V T) c).le_opNorm A).trans
          (mul_le_mul_of_nonneg_right (selectedEnergy_fderiv_bound n V T c
            (fun i => (hcc i).trans (min_le_left _ _))) (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) hβ0.le))
  have hn := mul_le_mul_of_nonneg_left (norm_sq_le_mass A)
    (div_nonneg (mul_nonneg hβ0.le centerGap_pos.le) (by norm_num : (0:ℝ) ≤ 4))
  have hineq := hn.trans (hg.trans hf)
  have hcancel : (centerGap/4)*‖A‖^2 ≤ |u-t| *(12*(T.card : ℝ))*‖A‖ := by
    apply (mul_le_mul_iff_right₀ hβ0).mp
    nlinarith only [hineq]
  by_cases hz : A=0
  · rw [show c-b=A from rfl,hz,norm_zero]
    positivity [centerGap_pos]
  · have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hz
    have hl : (centerGap/4)*‖A‖ ≤ |u-t| *(12*(T.card : ℝ)) := by
      apply (mul_le_mul_iff_right₀ hnorm).mp
      nlinarith only [hcancel]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ centerGap_pos).mpr
    change ‖A‖*centerGap ≤ _
    nlinarith only [hl]

def sourceCenterConstant : ℝ := 4*centerConstant
lemma sourceCenterConstant_pos : 0 < sourceCenterConstant :=
  mul_pos (by norm_num) centerConstant_pos

def sourceCenterThreshold (p : ℝ) : ℝ := max (centerThreshold p) (centerThreshold (4*p))

lemma sourceCenterThreshold_margin {p β : ℝ} (hp : 0 ≤ p) (hβ : sourceCenterThreshold p ≤ β) :
    sourceCenterConstant*(p/Real.sqrt β) ≤ calibratedRadius/2 := by
  have hh := centerThreshold_margin (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hp)
    ((le_max_right _ _).trans hβ)
  have he : sourceCenterConstant*(p/Real.sqrt β)=centerConstant*((4*p)/Real.sqrt β) := by
    unfold sourceCenterConstant
    ring
  rw [he]
  exact hh

/-- Every source-dependent minimum stays in the same fixed chart, with a
volume-independent displacement bound. The minimizing field is allowed
to move with the selected physical source. -/
theorem source_chart_minimum_bound (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : B ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (sourceHamiltonian n β α V T t) (Metric.closedBall 0 calibratedRadius) B)
    (o : RootIndex n) : ‖B o‖ ≤ sourceCenterConstant*(p/Real.sqrt β) := by
  let H := sourceHamiltonian n β α V T t
  have hβ0 : 0 < β := by linarith only [hβ]
  have hθ : 0 ≤ p/Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hBB (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius :=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have htB (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(u • B) i‖ ≤ calibratedRadius := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hBB i)
  have hw (i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hw1 (i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hgrad := weighted_gradient_lower H (weight n o) B
    (fun u hu => contDiffAt_sourceHamiltonian n β α V T t (u • B) calibratedRadius_pos.le
      (min_le_left _ _) (htB u hu))
    (fun u hu => sourceHamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge ht0 ht V (u • B) B
      (htB u hu) hV T (weight n o) hw (weight_oscillation n o))
  have hforce : |fderiv ℝ H 0 (scale (fun i => (weight n o i)^2) B)| ≤
      (36*β*(p/Real.sqrt β))*∑ i,(weight n o i)^2*‖B i‖ := by
    have hh := sourceHamiltonian_force_bound n hβ0.le (by linarith only [hα4]) ht0
      (ht.trans (sourceRate_le_half.trans (by norm_num))) hθ V hV T
      (scale (fun i => (weight n o i)^2) B)
    simpa only [Mettapedia.ProbabilityTheory.LocalConvexity.scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weight n o _))] using hh
  have hstat := weighted_stationary_of_isMinOn_closedBall H (weight n o) B
    calibratedRadius_pos.le hw hw1 hB hmin
    ((contDiffAt_sourceHamiltonian n β α V T t B calibratedRadius_pos.le
      (min_le_left _ _) hBB).differentiableAt (by norm_num))
  have hm := mass_le_of_weighted_stationary H (weight n o) B
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num : (0:ℝ)<4)) hw hgrad hforce hstat
  have hsingle : ‖B o‖^2 ≤ mass (scale (weight n o) B) := by
    have hh := single_le_sum (fun i (_ : i ∈ (univ : Finset (RootIndex n))) =>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass,scale,weight,dist_self,mul_zero,Real.exp_zero,one_smul] using hh
  have hlo := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (β*centerGap/4))
  have hhi := mul_le_mul_of_nonneg_left (centerWeight_mass_le n o)
    (sq_nonneg (36*β*(p/Real.sqrt β)))
  have hb : (β*centerGap/4)^2*‖B o‖^2 ≤ (36*β*(p/Real.sqrt β))^2*centerWeightMass :=
    hlo.trans (hm.trans hhi)
  have hcancel : centerGap^2*‖B o‖^2 ≤ (144*(p/Real.sqrt β))^2*centerWeightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hb]
  have hC : (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 =
      (144*(p/Real.sqrt β))^2*centerWeightMass := by
    unfold sourceCenterConstant centerConstant
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt centerWeightMass_pos.le]
    ring
  have hh : (centerGap*‖B o‖)^2 ≤ (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 := by
    rw [hC,mul_pow]
    exact hcancel
  have hh' := (sq_le_sq₀ (mul_nonneg centerGap_pos.le (norm_nonneg _))
    (mul_nonneg centerGap_pos.le (mul_nonneg sourceCenterConstant_pos.le hθ))).mp hh
  exact (mul_le_mul_iff_right₀ centerGap_pos).mp hh'

/-- A genuine minimizing stationary field for every source in the fixed
interval. No equality of the sourced and unsourced minima is asserted. -/
theorem exists_source_center (p : ℝ) (hp : 0 ≤ p) {β α t : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (ht0 : 0 ≤ t) (ht : t ≤ sourceRate) (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ sourceCenterConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (sourceHamiltonian n β α V T t) b=0 ∧
      IsMinOn (sourceHamiltonian n β α V T t) (Metric.closedBall 0 calibratedRadius) b := by
  have hβbase : centerThreshold p ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβbase
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβbase)
  have hc : ContinuousOn (sourceHamiltonian n β α V T t) (Metric.closedBall 0 calibratedRadius) := by
    intro B hB
    apply (contDiffAt_sourceHamiltonian n β α V T t B calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
    intro i
    exact (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  obtain ⟨B,hB,hmin⟩ := (isCompact_closedBall (0 : Tangent n) calibratedRadius).exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using calibratedRadius_pos.le⟩ hc
  have hb (i : RootIndex n) := source_chart_minimum_bound n hα4 hα8 hp hβ1 hlarge ht0 ht V hV T B hB hmin i
  have hb2 (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius/2 :=
    (hb i).trans (sourceCenterThreshold_margin hp hβ)
  have hn : ‖B‖ < calibratedRadius :=
    ((pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2).trans_lt
      (by linarith only [calibratedRadius_pos])
  have hnhds : Metric.closedBall (0 : Tangent n) calibratedRadius ∈ 𝓝 B :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hn))
      Metric.ball_subset_closedBall
  exact ⟨B,hb,hb2,(hmin.isLocalMin hnhds).fderiv_eq_zero,hmin⟩

lemma source_chart_probability (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
      (fun X => -sourceHamiltonian n β α V T t X)) := by
  rw [Mettapedia.ProbabilityTheory.LogConcave.volume_restrict_closedBall_eq_ball _ calibratedRadius_pos.ne']
  apply Mettapedia.ProbabilityTheory.LogConcave.ball_tilted_probability _ calibratedRadius_pos
  intro X hX
  apply (contDiffAt_sourceHamiltonian n β α V T t X calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
  intro i
  exact (norm_le_pi_norm X i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX)

lemma source_chart_partition_pos (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    0 < ∫ X in Metric.closedBall (0 : Tangent n) calibratedRadius,
      Real.exp (-sourceHamiltonian n β α V T t X) := by
  have := source_chart_probability n β α V T t
  exact Mettapedia.ProbabilityTheory.LogConcave.integral_exp_pos_of_tilted_probability _
    (fun X => -sourceHamiltonian n β α V T t X)

lemma source_centered_radial_nonneg (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b A : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hA : ‖A‖ ≤ calibratedRadius)
    (hstation : fderiv ℝ (sourceHamiltonian n β α V T t) b=0) (o : RootIndex n) :
    0 ≤ fderiv ℝ (sourceHamiltonian n β α V T t) A
      (scale (fun i => (weight n o i)^2) (A-b)) := by
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+u • (A-b)) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm A i).trans hA) hu
  have hh := weighted_gradient_lower_from (sourceHamiltonian n β α V T t) (weight n o) b (A-b)
    (fun u hu => contDiffAt_sourceHamiltonian n β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg u hu))
    (fun u hu => sourceHamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge ht0 ht V _ (A-b)
      (hseg u hu) hV T (weight n o) (fun i => (Real.exp_pos _).le) (weight_oscillation n o))
  rw [add_sub_cancel,hstation] at hh
  simp only [_root_.zero_apply,sub_zero] at hh
  exact (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hβ]) centerGap_pos.le) (by norm_num))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hh

/-- Selected second moments under the actual sourced normalization. The
same constants work for every selected physical source and every test set. -/
theorem source_second_moment_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hstation : fderiv ℝ (sourceHamiltonian n β α V T t) b=0)
    (S : Finset (RootIndex n)) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      (∑ i ∈ S,‖X i-b i‖^2)*Real.exp (-sourceHamiltonian n β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n β α V T t X)) ≤
        (2*WilsonConditionalFluctuations.fluctuationEntropy)*(S.card : ℝ)/β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 2 (sourceHamiltonian n β α V T t) A :=
    contDiffAt_sourceHamiltonian n β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_second_moment_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (sourceHamiltonian n β α V T t) hH b hb hstation (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero])
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (centerWeight_mass_le n)
    (fun o A hA v => sourceHamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge ht0 ht V A v
      (fun i => (norm_le_pi_norm A i).trans hA) hV T (weight n o) (hs o) (weight_oscillation n o)) S
  norm_num only [Fintype.card_fin] at hh
  convert! hh using 1
  unfold WilsonConditionalFluctuations.fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

/-- The source does not change the finite-boundary score budget. -/
theorem source_normalized_score_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstation : fderiv ℝ (sourceHamiltonian n β α V T t) b=0)
    (C : Tangent n) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (sourceHamiltonian n β α V T t) X C*Real.exp (-sourceHamiltonian n β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n β α V T t X)) ≤
        WilsonConditionalFluctuations.boundaryScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (sourceHamiltonian n β α V T t) A :=
    (contDiffAt_sourceHamiltonian n β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)).of_le (by norm_num)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_normalized_score_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (sourceHamiltonian n β α V T t) hH b hb (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero]) (centerWeight_mass_le n)
    (fun o A hA => source_centered_radial_nonneg n hα4 hα8 hp hβ hlarge ht0 ht V hV T b A
      (hb.trans (by linarith only [calibratedRadius_pos])) hA hstation o)
    (source_chart_partition_pos n β α V T t) C
  norm_num only [Fintype.card_fin] at hh
  simpa only [WilsonConditionalFluctuations.boundaryScoreBudget] using hh

lemma contDiffAt_sourceHamiltonian_three (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    (hB : ∀ i,‖B i‖ < Real.pi) : ContDiffAt ℝ 3 (sourceHamiltonian n β α V T t) B :=
  (WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B hB).sub
    ((((contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt).const_smul (t*β))

lemma selectedEnergy_third_local (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (selectedEnergy n V T) B ![A,A,C]| ≤
      WilsonConditionalThird.factorThirdBudget*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖)) := by
  let l (f : FactorIndex n 0) :=
    (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖)
  have hl (f : FactorIndex n 0) : 0 ≤ l f :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hc (q : Plaquette 4 (doubleIndex n)) :
      ContDiffAt ℝ 3 (fun X : Tangent n => finePlaquetteMark n 0 V q X) B :=
    ((contDiff_finePlaquetteMark n 0 V q).of_le (by simp)).contDiffAt
  unfold selectedEnergy
  rw [iteratedFDeriv_fun_sum_apply (fun q (_ : q ∈ T) => hc q)]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ q ∈ T,|iteratedFDeriv ℝ 3 (fun X : Tangent n => finePlaquetteMark n 0 V q X) B ![A,A,C]| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ T,WilsonConditionalThird.factorThirdBudget*l (.inl q) := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := WilsonConditionalThird.factor_third_local n (α := 0) (β := 1)
        (by norm_num) (by norm_num) le_rfl V B A C hB (.inl q)
      rw [logFactor_finePlaquetteMark] at hh
      simpa only [one_mul,mul_assoc,l] using hh
    _ = WilsonConditionalThird.factorThirdBudget*(∑ q ∈ T,l (.inl q)) := (Finset.mul_sum _ _ _).symm
    _ ≤ WilsonConditionalThird.factorThirdBudget*(∑ f : FactorIndex n 0,l f) := by
      apply mul_le_mul_of_nonneg_left _ WilsonConditionalThird.factorThirdBudget_pos.le
      apply (Finset.sum_le_univ_sum_of_nonneg (fun q => hl (.inl q))).trans
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => hl (.inr q)))
    _ = _ := rfl

/-- True third derivatives under a selected physical tilt retain all
kernel, Haar and coincident-link contact terms. -/
theorem sourceHamiltonian_third_local (n : ℕ) {α β t : ℝ}
    (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ (1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (sourceHamiltonian n β α V T t) B ![A,A,C]| ≤
      (2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖A i‖^2*‖C i‖) := by
  have hH := WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B
    (fun i => (hB i).trans_lt (by linarith [Real.two_le_pi]))
  have hF : ContDiffAt ℝ 3 (selectedEnergy n V T) B :=
    ((contDiff_selectedEnergy n V T).of_le (by simp)).contDiffAt
  have heq : sourceHamiltonian n β α V T t =
      (hamiltonian n β α V)-(fun X : Tangent n => (t*β) • selectedEnergy n V T X) := rfl
  rw [heq,iteratedFDeriv_sub_apply hH (hF.const_smul (t*β)),iteratedFDeriv_const_smul_apply' hF]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  have hb := WilsonConditionalThird.hamiltonian_third_local n hα0 hα8 hβ V B A C hB
  have hf := selectedEnergy_third_local n V T B A C hB
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hmul : |t*β*iteratedFDeriv ℝ 3 (selectedEnergy n V T) B ![A,A,C]| ≤
      t*β*(WilsonConditionalThird.factorThirdBudget*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left hf (mul_nonneg ht0 hβ0)
  have hh := (abs_sub _ _).trans (add_le_add hb hmul)
  have hn : 0 ≤ WilsonConditionalThird.factorThirdBudget*(∑ f : FactorIndex n 0,
      (∑ i ∈ factorSupport n 0 f,‖A i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖)) := by
    positivity [WilsonConditionalThird.factorThirdBudget_pos]
  have ht := mul_le_of_le_one_left (mul_nonneg hβ0 hn) ht1
  nlinarith only [hh,ht]

lemma source_score_remainder_local (n : ℕ) {α β t : ℝ}
    (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (b X C : Tangent n)
    (hb : ∀ i,‖b i‖ ≤ (1/66:ℝ)) (hX : ∀ i,‖X i‖ ≤ (1/66:ℝ)) :
    |fderiv ℝ (sourceHamiltonian n β α V T t) X C-fderiv ℝ (sourceHamiltonian n β α V T t) b C-
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) b (X-b) C| ≤
      (2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖) := by
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+u • (X-b)) i‖ ≤ (1/66:ℝ) :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) hu
  let K := (2*β*WilsonConditionalThird.factorThirdBudget)*(∑ f : FactorIndex n 0,
      (∑ i ∈ factorSupport n 0 f,‖X i-b i‖^2)*(∑ i ∈ factorSupport n 0 f,‖C i‖))+
    (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)
  have hK : 0 ≤ K := by
    have hβ0 : 0 ≤ β := by linarith only [hβ]
    dsimp only [K]
    positivity [WilsonConditionalThird.factorThirdBudget_pos]
  have hh := score_taylor_remainder_le (sourceHamiltonian n β α V T t) b (X-b) C (K := K) hK
    (fun u hu => contDiffAt_sourceHamiltonian_three n β α V T t _
      (fun i => (hseg u hu i).trans_lt (by linarith [Real.two_le_pi])))
    (fun u hu => sourceHamiltonian_third_local n hα0 hα8 hβ ht0 ht1 V T _ (X-b) C (hseg u hu))
  simpa only [add_sub_cancel,Pi.sub_apply] using hh


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalSources
