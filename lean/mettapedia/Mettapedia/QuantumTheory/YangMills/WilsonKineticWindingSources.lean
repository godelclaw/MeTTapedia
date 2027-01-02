/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonKineticSources
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization

/-!
# Selected sources with all winding connectors retained

The complete integer-path reference is bounded by fractional Wilson plaquette
sources. One summable envelope works before volume, reference depth and fields.
Its mass B is at most one quarter of the existing short-reference kernel budget;
therefore the complete energy bound lambda+2 B^2 is no larger than energyUpper.
The unchanged frozen sourceRate pays both references.

For any current probability law whose selected Wilson sources at rate
u >= sourceRate*energyUpper have entropy H per plaquette, the complete reference
source has the same entropy H per selected anchor. The exact normalized
partition-function version retains the density and both integrals.

Under the original unconditioned Wilson law on every even side 2(n+3), beta>0,
for every reference index j and selected plaquette set T, the proved bound is

  E_Wilson exp(sourceRate*beta*integerEnergy j T) <= exp(partitionCost*card T).

The law here is the original Wilson law, not its j-fold generated marginal.
The same bound holds for the short reference, and the complete energy has
mean at most partitionCost*card T/(sourceRate*beta).

The frozen short source is at most half the completed energy. Thus the existing
regional full-Haar estimate also applies to this source under the completed
reference and actual normalized averaged kernel. That regional estimate still
assumes flat retained fields and reference exterior coordinates, and counts all
integrated coordinates. No generated-law induction, regular-boundary source
entropy, connected activity estimate or signed curvature reserve is concluded.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse WilsonKineticWinding WilsonKineticCompletion
open Mettapedia.Analysis.ExponentialLattice
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)

/-- One envelope for every reference depth and plaquette plane. -/
def envelope (k : Fin 4→ℤ) : ℝ := 80000*Real.exp (-(factorDecayRate/8)*(length k:ℝ))
lemma envelope_nonneg (k : Fin 4→ℤ) : 0≤envelope k := by unfold envelope;positivity
lemma summable_envelope : Summable envelope :=
  (summable_length_kernel (by linarith [factorDecayRate_pos] : 0<factorDecayRate/8) 4).mul_left _
lemma tsum_envelope : (∑'k,envelope k)=coefficientBudget := by
  unfold envelope
  rw [tsum_mul_left,tsum_length_kernel (by linarith [factorDecayRate_pos] : 0<factorDecayRate/8)]
  rfl
lemma coefficient_le_envelope (j : ℕ) (μ ν : Fin 4) (k : Fin 4→ℤ) :
    ‖factorCoefficient j μ ν k‖≤envelope k := by
  apply (factorCoefficient_length_decay j μ ν k).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤80000)
  apply Real.exp_le_exp.mpr
  have h : 0≤(length k:ℝ) := Nat.cast_nonneg _
  nlinarith only [mul_nonneg factorDecayRate_pos.le h]

lemma coefficientBudget_le_quarter : coefficientBudget≤kernelBudget/4 := by
  have hr : Real.exp (-(factorDecayRate/8))≤1 := Real.exp_le_one_iff.mpr (by linarith [factorDecayRate_pos])
  have hd : 0<1-Real.exp (-(factorDecayRate/8)) := by
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (by linarith [factorDecayRate_pos])
  have h := div_le_div_of_nonneg_right (show 1+Real.exp (-(factorDecayRate/8))≤2 by linarith) hd.le
  have hp:=pow_le_pow_left₀ (by positivity : 0≤(1+Real.exp (-(factorDecayRate/8)))/(1-Real.exp (-(factorDecayRate/8)))) h 4
  unfold coefficientBudget budget kernelBudget exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  rw [show factorDecayRate/2/4=factorDecayRate/8 by ring]
  convert mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤80000) using 1 <;> first | rfl | ring

lemma integerEnergyUpper_le : integerEnergyUpper≤energyUpper := by
  have h:=coefficientBudget_le_quarter
  have hp:=coefficientBudget_pos
  have hk:=kernelBudget_nonneg
  unfold integerEnergyUpper energyUpper
  nlinarith only [h,hp,hk,sq_nonneg (kernelBudget-4*coefficientBudget),
    mul_nonneg (sub_nonneg.mpr (show 4*coefficientBudget≤kernelBudget by linarith))
      (show 0≤kernelBudget+4*coefficientBudget by positivity)]

private lemma norm_sum_sq_weighted {ι : Type*} (S : Finset ι) (w : ι→ℝ)
    (v : ι→ℍ) (c : ι→ℝ) (hw : ∀i,0≤w i) (hc : ∀i,|c i|≤w i) :
    ‖∑i∈S,c i • v i‖^2≤(∑i∈S,w i)*(∑i∈S,w i*‖v i‖^2) := by
  have hn : ‖∑i∈S,c i • v i‖≤∑i∈S,w i*‖v i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  have hcs:=sum_mul_sq_le_sq_mul_sq S (fun i=>Real.sqrt (w i))
    (fun i=>Real.sqrt (w i)*‖v i‖)
  simp only [mul_pow,Real.sq_sqrt (hw _),←mul_assoc,Real.mul_self_sqrt (hw _)] at hcs
  exact (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun i _=>mul_nonneg (hw i) (norm_nonneg _)))).mpr hn |>.trans hcs

lemma integerRow_sq_envelope {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ‖integerRow j U p b‖^2≤2*coefficientBudget*
      (∑'k,envelope k*plaquetteAction (p.1+residue n k,p.2) U) := by
  let v:=fun k=>chord (integerBased U p k)
  let c:=realCoefficient j p.2.1.1 p.2.1.2 b
  have hv (k) : ‖v k‖^2≤4 := by
    have h:=norm_chord_le_two (integerBased U p k)
    have hn : 0≤‖v k‖:=norm_nonneg _
    dsimp only [v] at *
    nlinarith only [h,hn]
  have hs : Summable (fun k=>envelope k*‖v k‖^2) :=
    Summable.of_nonneg_of_le (fun k=>mul_nonneg (envelope_nonneg k) (sq_nonneg _))
      (fun k=>mul_le_mul_of_nonneg_left (hv k) (envelope_nonneg k)) (summable_envelope.mul_right 4)
  have h:=le_of_tendsto_of_tendsto'
    ((summable_integerRow j U p b).hasSum.norm.pow 2)
    (Tendsto.mul summable_envelope.hasSum hs.hasSum)
    (fun S=>norm_sum_sq_weighted S envelope v c envelope_nonneg
      (fun k=>(abs_realCoefficient_le _ _ _ _ _).trans (coefficient_le_envelope _ _ _ _)))
  change ‖integerRow j U p b‖^2≤_ at h
  rw [tsum_envelope] at h
  have he : (∑'k,envelope k*‖v k‖^2)=
      2*(∑'k,envelope k*plaquetteAction (p.1+residue n k,p.2) U) := by
    calc
      _=∑'k,2*(envelope k*plaquetteAction (p.1+residue n k,p.2) U) := by
        apply tsum_congr
        intro k
        dsimp only [v]
        rw [norm_chord_integerBased_sq,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
        ring
      _=_:=tsum_mul_left
  rw [he] at h
  convert h using 1
  ring

lemma integerEnergyTerm_upper {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    integerEnergyTerm j U p≤wilsonReserve*plaquetteAction p U+
      2*coefficientBudget*(∑'k,envelope k*plaquetteAction (p.1+residue n k,p.2) U) := by
  have h0:=integerRow_sq_envelope j U p false
  have h1:=integerRow_sq_envelope j U p true
  unfold integerEnergyTerm
  simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] at *
  linarith only [h0,h1]

def kernelLoad {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  ∑'k,if (q.1-residue n k,q.2)∈T then envelope k else 0
lemma summable_mask {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    Summable (fun k=>if (q.1-residue n k,q.2)∈T then envelope k else 0) := by
  apply Summable.of_nonneg_of_le (fun k=>by split_ifs <;> first | exact le_rfl | exact envelope_nonneg k)
    (fun k=>by split_ifs <;> first | exact le_rfl | exact envelope_nonneg k) summable_envelope
lemma kernelLoad_nonneg {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤kernelLoad T q := tsum_nonneg (fun k=>by split_ifs <;> first | exact le_rfl | exact envelope_nonneg k)
lemma kernelLoad_le {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    kernelLoad T q≤coefficientBudget := by
  rw [←tsum_envelope]
  exact Summable.tsum_le_tsum (fun k=>by split_ifs <;> first | exact le_rfl | exact envelope_nonneg k)
    (summable_mask T q) summable_envelope

lemma sum_mask_shift {n : ℕ} (T : Finset (Plaquette 4 n)) (a : Plaquette 4 n→ℝ)
    (k : Fin 4→ℤ) :
    (∑q : Plaquette 4 n,(if (q.1-residue n k,q.2)∈T then envelope k else 0)*a q)=
      envelope k*∑p∈T,a (p.1+residue n k,p.2) := by
  let e : Plaquette 4 n≃Plaquette 4 n :=
    (Equiv.addRight (residue n k)).prodCongr (Equiv.refl _)
  rw [←e.sum_comp (fun q : Plaquette 4 n=>(if (q.1-residue n k,q.2)∈T then envelope k else 0)*a q)]
  change (∑p : Plaquette 4 n,(if (p.1+residue n k-residue n k,p.2)∈T then envelope k else 0)*
    a (p.1+residue n k,p.2))=_
  simp [ite_mul,Finset.mul_sum]


lemma kernelLoad_sum_mul {n : ℕ} (T : Finset (Plaquette 4 n)) (a : Plaquette 4 n→ℝ) :
    (∑q : Plaquette 4 n,kernelLoad T q*a q)=
      ∑'k,envelope k*∑p∈T,a (p.1+residue n k,p.2) := by
  unfold kernelLoad
  simp_rw [←tsum_mul_right]
  rw [←Summable.tsum_finsetSum (fun q (_ : q∈(univ : Finset (Plaquette 4 n)))=> (summable_mask T q).mul_right (a q))]
  exact tsum_congr (fun k=>sum_mask_shift T a k)

lemma kernelLoad_sum {n : ℕ} (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,kernelLoad T q)=coefficientBudget*T.card := by
  have h:=kernelLoad_sum_mul T (fun _=>1)
  simpa only [mul_one,sum_const,nsmul_eq_mul,tsum_mul_right,tsum_envelope] using h

def sourceLoad {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  (if q∈T then wilsonReserve else 0)+2*coefficientBudget*kernelLoad T q
lemma sourceLoad_nonneg {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤sourceLoad T q := by
  unfold sourceLoad
  split_ifs <;> positivity [wilsonReserve_pos,coefficientBudget_pos,kernelLoad_nonneg T q]
lemma sourceLoad_le {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    sourceLoad T q≤energyUpper := by
  apply le_trans _ integerEnergyUpper_le
  have h0 : (if q∈T then wilsonReserve else 0)≤wilsonReserve := by
    split_ifs
    · exact le_rfl
    · exact wilsonReserve_pos.le
  have h:=mul_le_mul_of_nonneg_left (kernelLoad_le T q) (show 0≤2*coefficientBudget by positivity [coefficientBudget_pos])
  unfold sourceLoad integerEnergyUpper
  nlinarith only [h0,h]
lemma sourceLoad_sum {n : ℕ} (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,sourceLoad T q)=integerEnergyUpper*T.card := by
  unfold sourceLoad
  simp only [sum_add_distrib,←mul_sum,kernelLoad_sum]
  have h : (∑q : Plaquette 4 n,if q∈T then wilsonReserve else 0)=wilsonReserve*T.card := by simp [mul_comm]
  rw [h]
  unfold integerEnergyUpper
  ring

lemma energy_le_sourceLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    integerEnergy j T U≤∑q : Plaquette 4 n,sourceLoad T q*plaquetteAction q U := by
  have hp (p : Plaquette 4 n) : Summable (fun k=>envelope k*plaquetteAction (p.1+residue n k,p.2) U) := by
    simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    apply Summable.of_nonneg_of_le
      (fun k=>mul_nonneg (envelope_nonneg k) (potential_bounds _).1)
      (fun k=>mul_le_mul_of_nonneg_left (potential_bounds _).2 (envelope_nonneg k))
      (summable_envelope.mul_right 2)
  have h:=sum_le_sum (s:=T) (fun p _=>integerEnergyTerm_upper j U p)
  unfold integerEnergy
  apply h.trans_eq
  unfold sourceLoad
  simp only [sum_add_distrib,add_mul,sum_add_distrib,←mul_sum,mul_assoc]
  rw [kernelLoad_sum_mul]
  have hfirst : (∑q : Plaquette 4 n,(if q∈T then wilsonReserve else 0)*plaquetteAction q U)=
      wilsonReserve*∑p∈T,plaquetteAction p U := by simp [Finset.mul_sum]
  rw [hfirst]
  congr 1
  rw [←Summable.tsum_finsetSum (fun p (_ : p∈T)=>hp p)]
  congr 2
  apply tsum_congr
  intro k
  exact (mul_sum T _ _).symm

def fractionalLoad {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  sourceLoad T q/energyUpper
lemma fractionalLoad_bounds {n : ℕ} (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤fractionalLoad T q ∧ fractionalLoad T q≤1 :=
  ⟨div_nonneg (sourceLoad_nonneg T q) energyUpper_pos.le,
    (div_le_one energyUpper_pos).mpr (sourceLoad_le T q)⟩
lemma fractionalLoad_sum_le {n : ℕ} (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,fractionalLoad T q)≤(T.card:ℝ) := by
  unfold fractionalLoad
  rw [←sum_div,sourceLoad_sum]
  apply (div_le_iff₀ energyUpper_pos).mpr
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right integerEnergyUpper_le (Nat.cast_nonneg T.card)

attribute [local irreducible] sourceRate in
/-- Complete integer-path sources retain selected-set entropy under the same current law. -/
theorem reference_source_of_wilson_sources (n j : ℕ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] {β u H : ℝ} (hβ : 0≤β) (hH : 0≤H)
    (hu : sourceRate*energyUpper≤u)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (u*β*(∑p∈T,plaquetteAction p U)) ∂μ)≤Real.exp (H*(T.card:ℝ)))
    (T : Finset (Plaquette 4 n)) :
    (∫U,Real.exp (sourceRate*β*integerEnergy j T U) ∂μ)≤Real.exp (H*(T.card:ℝ)) := by
  let w := fractionalLoad T
  have hf := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    (univ : Finset (Plaquette 4 n)) (fun p U=>u*β*plaquetteAction p U)
    (fun _=>H) w (fun p => by fun_prop)
    (fun p=>(fractionalLoad_bounds T p).1) (fun p=>(fractionalLoad_bounds T p).2)
    (fun A _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun A _ => by simpa only [←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_comm] using hsource A)
  have hpoint (U : Field n) : sourceRate*β*integerEnergy j T U≤
      ∑p : Plaquette 4 n,w p*(u*β*plaquetteAction p U) := by
    have hp : 0≤∑p : Plaquette 4 n,w p*plaquetteAction p U := by
      apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg (fractionalLoad_bounds T p).1 (by
        simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using (potential_bounds _).1)
    have he : (∑p : Plaquette 4 n,sourceLoad T p*plaquetteAction p U)=
        energyUpper*(∑p : Plaquette 4 n,w p*plaquetteAction p U) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only [w,fractionalLoad]
      field_simp [energyUpper_pos.ne']
    have hE := mul_le_mul_of_nonneg_left (energy_le_sourceLoad j T U)
      (mul_nonneg sourceRate_pos.le hβ)
    rw [he] at hE
    apply hE.trans
    have h := mul_le_mul_of_nonneg_right hu (mul_nonneg hβ hp)
    convert! h using 1
    · ring
    · simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
  calc
    _ ≤ ∫U,Real.exp (∑p : Plaquette 4 n,w p*(u*β*plaquetteAction p U)) ∂μ :=
      integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
        hf.1 (fun U=>Real.exp_le_exp.mpr (hpoint U))
    _ ≤ Real.exp (∑p : Plaquette 4 n,w p*H) := hf.2
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [←Finset.sum_mul]
      simpa only [w,mul_comm] using mul_le_mul_of_nonneg_right (fractionalLoad_sum_le T) hH

open SU2WilsonAveragedStability
attribute [local irreducible] localHistoryRadius localHistorySoft localHistoryCoercivity in
lemma localHistoryCoercivity_four_le_radius : localHistoryCoercivity 4≤localHistoryRadius := by
  have hv : 1≤exponentialVolumeBound 4 1 := by
    have hd : 0<1-Real.exp (-(1:ℝ)/4) := by
      apply sub_pos.mpr
      apply Real.exp_lt_one_iff.mpr
      norm_num
    have hi : 1≤(1-Real.exp (-(1:ℝ)/4))⁻¹ :=
      (one_le_inv₀ hd).mpr (by linarith only [Real.exp_pos (-(1:ℝ)/4)])
    have hp:=one_le_pow₀ (show 1≤2*(1-Real.exp (-(1:ℝ)/4))⁻¹ by linarith) (n:=4)
    unfold exponentialVolumeBound
    norm_num only [Nat.cast_ofNat,neg_div] at *
    linarith only [hp]
  have hN : 1≤localHistoryOverlap := by
    unfold localHistoryOverlap
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hv
  have hC : 0<localHistorySoft := by norm_num [localHistorySoft,localHistoryYoung]
  have hδ : 0<localHistoryRadius := by norm_num [localHistoryRadius]
  unfold localHistoryCoercivity
  apply (div_le_iff₀ (by positivity [localHistoryOverlap_pos] : 0<48*localHistoryOverlap*(4+localHistorySoft))).mpr
  have hm:=mul_le_mul_of_nonneg_right hN (show 0≤4+localHistorySoft by linarith)
  have hm':=mul_le_mul_of_nonneg_left hm hδ.le
  nlinarith only [hm',mul_nonneg hδ.le hC.le,hδ]

lemma sourceRate_mul_upper_le_wilson : sourceRate*energyUpper≤SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale := by
  apply sourceRate_mul_upper.trans
  apply le_trans (div_le_div_of_nonneg_right localHistoryCoercivity_four_le_radius (by norm_num : (0:ℝ)≤16))
  norm_num [localHistoryRadius,SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

/-- The original unconditioned Wilson law pays every completed reference depth
at the unchanged frozen source rate. The law itself has not been integrated to depth j. -/
theorem initial_source (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (sourceRate*β*integerEnergy j T U)
      ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β)≤
        Real.exp (SU2WilsonAssembly.Periodic.partitionCost*T.card) := by
  apply reference_source_of_wilson_sources (doubleIndex n) j _ hβ.le
    SU2WilsonAssembly.Periodic.partitionCost_pos.le sourceRate_mul_upper_le_wilson
  intro A
  simpa only [mul_comm] using SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ A

/-- The shortened-connector reference also has this initial selected-set bound. -/
theorem initial_short_source (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (sourceRate*β*WilsonKineticReference.energy j T U)
      ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β)≤
        Real.exp (SU2WilsonAssembly.Periodic.partitionCost*T.card) := by
  apply WilsonKineticSources.reference_source_of_wilson_sources (doubleIndex n) j _ hβ.le
    SU2WilsonAssembly.Periodic.partitionCost_pos.le sourceRate_mul_upper_le_wilson
  intro A
  simpa only [mul_comm] using SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ A

attribute [local irreducible] sourceRate in
/-- A thermal first moment with selected-anchor entropy and every winding connector retained. -/
theorem initial_mean (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,integerEnergy j T U ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β)≤
      SU2WilsonAssembly.Periodic.partitionCost*T.card/(sourceRate*β) := by
  let μ:=SU2WilsonAssembly.ScaleTwo.fineLaw n β
  have hi : Integrable (fun U=>sourceRate*β*integerEnergy j T U) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have he : Integrable (fun U=>Real.exp (sourceRate*β*integerEnergy j T U)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hj:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ (fun _=>Set.mem_univ _)) hi he
  rw [integral_const_mul] at hj
  have h:=Real.exp_le_exp.mp (hj.trans (initial_source n j hβ T))
  apply (le_div_iff₀ (mul_pos sourceRate_pos hβ)).mpr
  linarith only [h]

/-- Actual normalized partition functions, with the same-law source premise explicit. -/
theorem partition_source_of_wilson_sources (n j : ℕ) (W : C(Field n,ℝ))
    (hW : ∀U,0<W U) {β H : ℝ} (hβ : 0≤β) (hH : 0≤H)
    (hsource : ∀A : Finset (Plaquette 4 n),
      (∫U,Real.exp ((localHistoryCoercivity 4/16)*β*(∑p∈A,plaquetteAction p U))
        ∂WilsonBlockElimination.normalizedLaw volume W)≤Real.exp (H*(A.card:ℝ)))
    (T : Finset (Plaquette 4 n)) :
    Real.log (∫U,W U*Real.exp (sourceRate*β*integerEnergy j T U))-
      Real.log (∫U,W U)≤H*(T.card:ℝ) := by
  let _ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  have hm := reference_source_of_wilson_sources n j
    (WilsonBlockElimination.normalizedLaw volume W) hβ hH sourceRate_mul_upper hsource T
  let F : C(Field n,ℝ) := ⟨fun U=>Real.exp (sourceRate*β*integerEnergy j T U),by fun_prop⟩
  have he := WilsonBlockElimination.integral_normalizedLaw volume W hW F
  change (∫U,Real.exp (sourceRate*β*integerEnergy j T U)
    ∂WilsonBlockElimination.normalizedLaw volume W)=_ at he
  rw [he] at hm
  change (∫U,W U*Real.exp (sourceRate*β*integerEnergy j T U))/(∫U,W U)≤_ at hm
  have hD := WilsonBlockElimination.partition_pos volume W hW
  have hN : 0<∫U,W U*Real.exp (sourceRate*β*integerEnergy j T U) :=
    WilsonBlockElimination.partition_pos volume (W*F) (fun U=>mul_pos (hW U) (Real.exp_pos _))
  have hl := (Real.log_le_iff_le_exp (div_pos hN hD)).mpr hm
  rwa [Real.log_div hN.ne' hD.ne'] at hl

attribute [local irreducible] sourceRate in
lemma frozen_source_le_completed {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    2*sourceRate*WilsonKineticReference.energy j T U≤ integerEnergy j univ U := by
  have hσ : 2*sourceRate*energyUpper≤wilsonReserve := by
    have h:=sourceRate_mul_upper
    have hδ : localHistoryRadius/8≤wilsonReserve := by norm_num [localHistoryRadius,wilsonReserve]
    linarith only [h,localHistoryCoercivity_four_le_radius,hδ]
  have hE := (selected_energy_le n j T U).trans (energy_upper n j U)
  have hs:=mul_le_mul_of_nonneg_left hE (show 0≤2*sourceRate by positivity [sourceRate_pos])
  have hc:=mul_le_mul_of_nonneg_right hσ (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U)
  have h : 2*sourceRate*WilsonKineticReference.energy j T U≤
      wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U := by nlinarith only [hs,hc]
  exact h.trans (integerEnergy_lower j U)

open SU2WilsonAveragedRooted WilsonRegionalNormalization
attribute [local irreducible] sourceRate in
/-- The frozen short-connector source is paid by the full winding reference
at a flat retained field. Entropy still counts every integrated coordinate. -/
theorem completed_regional_frozen_source {n : ℕ} (j : ℕ) {β s δ : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) (B : C(S→SU2,ℝ))
    (hB : ∀u,0≤B u ∧ B u≤1) (hzero : ∀u,mass u<δ→B u=0) :
    (∫u,Real.exp (sourceRate*β*WilsonKineticReference.energy j T (rootedSection n V (patch S u)))*
      B u*regionWeight β s (completedReference j) V S u)/regionPartition β s (completedReference j) V S≤
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4) := by
  let F : C(S→SU2,ℝ):=⟨fun u=>2*sourceRate*WilsonKineticReference.energy j T (rootedSection n V (patch S u)),by fun_prop⟩
  have h:=regional_bad_source (t:=1/2) hβ hs hs8 le_rfl (completedReference j)
    (fun U=>(completedReference_bounds j U).1) (fun U=>(completedReference_bounds j U).2) V hV S F B
    (fun u=>⟨mul_nonneg (by positivity [sourceRate_pos]) (WilsonKineticReference.energy_nonneg j T _),
      frozen_source_le_completed j T _⟩) hB hzero
  convert h using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with u
  congr 2
  dsimp only [F,ContinuousMap.coe_mk]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources
