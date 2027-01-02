import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.ProbabilityTheory.FiniteExponentialSources

/-!
# Normalized selected sources for the Wilson kinetic reference

The positive reference has decaying, nonlocal rows. Their selected sum
is bounded by fractional Wilson sources whose total weight is at most
the number of selected rows. Normalized selected-plaquette exponential
moments therefore pay the reference source with unchanged entropy.

The current-law Wilson source premise is explicit. Neither that premise
nor its preservation through nonlinear integration is inferred from the
classical history barrier. This is a reduction of the normalized source
problem, not a completed generated-law induction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticSources
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)

def kernelLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  ∑x : Site 4 n, if (x,q.2)∈T then
    ‖factorKernel n j q.2.1.1 q.2.1.2 x q.1‖ else 0

def sourceLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  (if q∈T then wilsonReserve else 0)+kernelBudget*kernelLoad j T q

lemma kernelLoad_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤kernelLoad j T q := by
  unfold kernelLoad
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

lemma kernelLoad_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    kernelLoad j T q≤kernelBudget := by
  apply le_trans _ (factorKernel_column_le n j q.2.1.1 q.2.1.2 q.1)
  apply Finset.sum_le_sum
  intro x hx
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _

lemma sourceLoad_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤sourceLoad j T q := by
  unfold sourceLoad
  apply add_nonneg
  · split_ifs
    · exact wilsonReserve_pos.le
    · exact le_rfl
  · exact mul_nonneg kernelBudget_nonneg (kernelLoad_nonneg j T q)

lemma sourceLoad_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    sourceLoad j T q≤energyUpper := by
  have hfirst : (if q∈T then wilsonReserve else 0)≤wilsonReserve := by
    split_ifs
    · exact le_rfl
    · exact wilsonReserve_pos.le
  have h := add_le_add hfirst (mul_le_mul_of_nonneg_left (kernelLoad_le j T q) kernelBudget_nonneg)
  simpa only [sourceLoad,energyUpper,pow_two] using h

lemma kernelLoad_sum_mul {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (a : Plaquette 4 n → ℝ) :
    (∑q : Plaquette 4 n,kernelLoad j T q*a q)=
      ∑p∈T,∑y : Site 4 n,‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*a (y,p.2) := by
  unfold kernelLoad
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑pl : Plane 4,∑x : Site 4 n,∑y : Site 4 n,
        (if (x,pl)∈T then ‖factorKernel n j pl.1.1 pl.1.2 x y‖ else 0)*a (y,pl) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro pl hpl
      exact Finset.sum_comm
    _ = ∑pl : Plane 4,∑x : Site 4 n,if (x,pl)∈T then
        ∑y : Site 4 n,‖factorKernel n j pl.1.1 pl.1.2 x y‖*a (y,pl) else 0 := by
      apply Finset.sum_congr rfl
      intro pl hpl
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm,←Fintype.sum_prod_type']
      simp

lemma kernelLoad_sum_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,kernelLoad j T q)≤kernelBudget*(T.card:ℝ) := by
  have he := kernelLoad_sum_mul j T (fun _=>1)
  simp only [mul_one] at he
  rw [he]
  calc
    _ ≤ ∑p∈T,kernelBudget := Finset.sum_le_sum (fun p _ => factorKernel_row_le _ _ _ _ _)
    _ = _ := by simp [mul_comm]

lemma sourceLoad_sum_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,sourceLoad j T q)≤energyUpper*(T.card:ℝ) := by
  have he : (∑q : Plaquette 4 n,if q∈T then wilsonReserve else 0)=wilsonReserve*(T.card:ℝ) := by
    simp [mul_comm]
  unfold sourceLoad
  rw [Finset.sum_add_distrib,he,←Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (kernelLoad_sum_le j T) kernelBudget_nonneg
  apply (add_le_add le_rfl h).trans_eq
  unfold energyUpper
  ring

lemma energy_le_sourceLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    energy j T U≤∑q : Plaquette 4 n,sourceLoad j T q*plaquetteAction q U := by
  have h := Finset.sum_le_sum (s:=T) (fun p _ => energyTerm_upper j p U)
  have he := kernelLoad_sum_mul j T (fun q=>plaquetteAction q U)
  unfold sourceLoad
  simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc]
  rw [←Finset.mul_sum,he]
  have hfirst : (∑q : Plaquette 4 n,(if q∈T then wilsonReserve else 0)*plaquetteAction q U)=
      wilsonReserve*∑p∈T,plaquetteAction p U := by
    simp [Finset.mul_sum]
  rw [hfirst]
  simpa only [energy,Finset.sum_add_distrib,←Finset.mul_sum,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using h

def fractionalLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) : ℝ :=
  sourceLoad j T q/energyUpper

lemma fractionalLoad_bounds {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (q : Plaquette 4 n) :
    0≤fractionalLoad j T q ∧ fractionalLoad j T q≤1 := by
  exact ⟨div_nonneg (sourceLoad_nonneg j T q) energyUpper_pos.le,
    (div_le_one energyUpper_pos).mpr (sourceLoad_le j T q)⟩

lemma fractionalLoad_sum_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    (∑q : Plaquette 4 n,fractionalLoad j T q)≤(T.card:ℝ) := by
  unfold fractionalLoad
  rw [←Finset.sum_div]
  exact (div_le_iff₀ energyUpper_pos).mpr (by
    simpa only [mul_comm] using sourceLoad_sum_le j T)

attribute [local irreducible] sourceRate in
/-- The decaying reference tails are paid without amplifying source entropy.
The selected Wilson source premise is under this same current probability law. -/
theorem reference_source_of_wilson_sources (n j : ℕ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] {β u H : ℝ} (hβ : 0≤β) (hH : 0≤H)
    (hu : sourceRate*energyUpper≤u)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (u*β*(∑p∈T,plaquetteAction p U)) ∂μ)≤Real.exp (H*(T.card:ℝ)))
    (T : Finset (Plaquette 4 n)) :
    (∫U,Real.exp (sourceRate*β*energy j T U) ∂μ)≤Real.exp (H*(T.card:ℝ)) := by
  let w := fractionalLoad j T
  have hf := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    (univ : Finset (Plaquette 4 n)) (fun p U=>u*β*plaquetteAction p U)
    (fun _=>H) w (fun p => by fun_prop)
    (fun p=>(fractionalLoad_bounds j T p).1) (fun p=>(fractionalLoad_bounds j T p).2)
    (fun A _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun A _ => by simpa only [←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_comm] using hsource A)
  have hpoint (U : Field n) : sourceRate*β*energy j T U≤
      ∑p : Plaquette 4 n,w p*(u*β*plaquetteAction p U) := by
    have hp : 0≤∑p : Plaquette 4 n,w p*plaquetteAction p U := by
      apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg (fractionalLoad_bounds j T p).1 (by
        simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using (potential_bounds _).1)
    have he : (∑p : Plaquette 4 n,sourceLoad j T p*plaquetteAction p U)=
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
      simpa only [w,mul_comm] using mul_le_mul_of_nonneg_right (fractionalLoad_sum_le j T) hH

/-- The actual physical partition functions remain explicit. The only
unpaid source premise is now a selected local Wilson insertion under the
same current density, at the fixed rate `kappa/16`. -/
theorem partition_source_of_wilson_sources (n j : ℕ) (W : C(Field n,ℝ))
    (hW : ∀U,0<W U) {β H : ℝ} (hβ : 0≤β) (hH : 0≤H)
    (hsource : ∀A : Finset (Plaquette 4 n),
      (∫U,Real.exp ((SU2WilsonAveragedStability.localHistoryCoercivity 4/16)*β*
        (∑p∈A,plaquetteAction p U)) ∂WilsonBlockElimination.normalizedLaw volume W)≤
          Real.exp (H*(A.card:ℝ))) (T : Finset (Plaquette 4 n)) :
    Real.log (∫U,W U*Real.exp (sourceRate*β*energy j T U))-
      Real.log (∫U,W U)≤H*(T.card:ℝ) := by
  let _ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  have hm := reference_source_of_wilson_sources n j
    (WilsonBlockElimination.normalizedLaw volume W) hβ hH sourceRate_mul_upper hsource T
  let F : C(Field n,ℝ) := ⟨fun U=>Real.exp (sourceRate*β*energy j T U),by fun_prop⟩
  have he := WilsonBlockElimination.integral_normalizedLaw volume W hW F
  change (∫U,Real.exp (sourceRate*β*energy j T U)
    ∂WilsonBlockElimination.normalizedLaw volume W)=_ at he
  rw [he] at hm
  change (∫U,W U*Real.exp (sourceRate*β*energy j T U))/(∫U,W U)≤_ at hm
  have hD := WilsonBlockElimination.partition_pos volume W hW
  have hN : 0<∫U,W U*Real.exp (sourceRate*β*energy j T U) := by
    exact WilsonBlockElimination.partition_pos volume (W*F)
      (fun U=>mul_pos (hW U) (Real.exp_pos _))
  have hl := (Real.log_le_iff_le_exp (div_pos hN hD)).mpr hm
  rwa [Real.log_div hN.ne' hD.ne'] at hl

#print axioms reference_source_of_wilson_sources
#print axioms partition_source_of_wilson_sources

end Mettapedia.QuantumTheory.YangMills.WilsonKineticSources
