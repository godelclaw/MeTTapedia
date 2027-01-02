import Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegulator
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Coherent curvature sources of the actual averaged Wilson mean

The polar direction is an observable of the implementing sixteen-path
mean; it does not replace the normalized stochastic kernel. Its coarse
plaquette chords have a volume-independent square-sum Lipschitz bound.
Only the backward supports of the specified plaquettes must have regular
centers. The comparison field can be arbitrary, including zero centers.

The finite-difference and second-response constants include both ordered
connectors and plaquette incidence. A local energy comparison pays thermal
centering and exponential pattern sources under the unrestricted initial
Wilson law. Their transport through one actual generated prior retains
the exact normalizers but loses rate and entropy. Exact positive tilts
also give a pattern-tail theorem conditional on a mean and tilted-variance
bound under the same law. The metric estimates use fine-link counting
mass; conversion to the physical kinetic metric, depth-uniform sources
and local chart/activity reconstruction remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedCurvature
open WilsonAveragedSmallLarge

private lemma polar_recover (q : ℍ) :
    q=‖q‖ • quaternion (SU2WilsonAveragedJets.polar q) := by
  by_cases hq : q=0
  · simp [hq]
  · rw [SU2WilsonAveragedJets.quaternion_polar hq,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq),one_smul]

/-- One regular center suffices; the comparison center may be zero. -/
lemma polar_difference_le {q r : ℍ} (hq : (1/2:ℝ)≤‖q‖) :
    ‖quaternion (SU2WilsonAveragedJets.polar q)-
        quaternion (SU2WilsonAveragedJets.polar r)‖≤4*‖q-r‖ := by
  let u:=quaternion (SU2WilsonAveragedJets.polar q)
  let v:=quaternion (SU2WilsonAveragedJets.polar r)
  have he : ‖q‖ • (u-v)=(q-r)+(‖r‖-‖q‖) • v := by
    dsimp [u,v]
    rw [smul_sub,sub_smul,←polar_recover,←polar_recover]
    abel
  have h := norm_add_le (q-r) ((‖r‖-‖q‖) • v)
  rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_norm,show ‖v‖=1 from norm_quaternion _,mul_one] at h
  have hd : |‖r‖-‖q‖|≤‖q-r‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le r q
  have hp : 0≤‖u-v‖ := norm_nonneg _
  change ‖u-v‖≤4*‖q-r‖
  nlinarith only [h,hd,mul_le_mul_of_nonneg_right hq hp]

private def differenceBudget {n : ℕ} (U V : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑ε : PathIndex,(pathBudget (fieldChord U V) l ε)^2

private lemma differenceBudget_nonneg {n : ℕ} (U V : Field (doubleIndex n)) (l : Link 4 n) :
    0≤differenceBudget U V l := by unfold differenceBudget; positivity

private lemma mean_difference_sq_le {n : ℕ} (U V : Field (doubleIndex n)) (l : Link 4 n) :
    ‖mean U l-mean V l‖^2≤differenceBudget U V l := by
  let a : PathIndex → ℝ := fun ε=>‖quaternion (path U l ε)-quaternion (path V l ε)‖
  have he : mean U l-mean V l=(1/16:ℝ) •
      ∑ε : PathIndex,(quaternion (path U l ε)-quaternion (path V l ε)) := by
    simp only [mean,smul_sub,Finset.sum_sub_distrib]
  have hn : ‖mean U l-mean V l‖≤(1/16:ℝ)*∑ε,a ε := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/16)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have hns := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤(1/16:ℝ)*∑ε,a ε)).mpr hn
  have hc := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a)
  norm_num only [card_univ,show Fintype.card PathIndex=16 by decide,Nat.cast_ofNat] at hc
  have hb : (∑ε : PathIndex,a ε^2)≤∑ε : PathIndex,(pathBudget (fieldChord U V) l ε)^2 := by
    apply sum_le_sum
    intro ε _
    have h := norm_path_difference_le U V l ε
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  dsimp [differenceBudget]
  nlinarith only [hns,hc,hb]

private lemma sum_differenceBudget_le {n : ℕ} (U V : Field (doubleIndex n)) :
    (∑l : Link 4 n,differenceBudget U V l)≤129*∑e,fieldChord U V e^2 := by
  unfold differenceBudget
  rw [←mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le (fieldChord U V))
    (by norm_num : (0:ℝ)≤1/16)
  unfold MaxwellAveragedGap.mass at h
  exact h.trans (by nlinarith only [sum_nonneg (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>
    sq_nonneg (fieldChord U V e))])

private lemma mean_link_difference_sq_le {n : ℕ} (U V : Field (doubleIndex n)) (l : Link 4 n)
    (hU : (1/2:ℝ)≤‖mean U l‖) :
    ‖quaternion (SU2WilsonAveragedJets.block U l)-
        quaternion (SU2WilsonAveragedJets.block V l)‖^2≤16*differenceBudget U V l := by
  have h := polar_difference_le (r:=mean V l) hU
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤4*‖mean U l-mean V l‖)).mpr h
  change ‖quaternion (SU2WilsonAveragedJets.block U l)-
    quaternion (SU2WilsonAveragedJets.block V l)‖^2≤16*differenceBudget U V l
  have hm := mean_difference_sq_le U V l
  change ‖quaternion (SU2WilsonAveragedJets.block U l)-
    quaternion (SU2WilsonAveragedJets.block V l)‖^2≤(4*‖mean U l-mean V l‖)^2 at hs
  nlinarith only [hs,hm]

/-- Curvature chord of the polar mean. This is a mark, not a new kernel. -/
def coherentChord {n : ℕ} (U : Field (doubleIndex n)) (p : Plaquette 4 n) : ℝ :=
  WilsonAveragedSmallLarge.plaquetteChord (SU2WilsonAveragedJets.block U) p

lemma coherentChord_nonneg {n : ℕ} (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    0≤coherentChord U p := norm_nonneg _

private lemma measurable_polar_quaternion :
    Measurable (fun q : ℍ=>quaternion (SU2WilsonAveragedJets.polar q)) := by
  have he : (fun q : ℍ=>quaternion (SU2WilsonAveragedJets.polar q))=
      fun q=>if q=0 then 1 else ‖q‖⁻¹ • q := by
    funext q
    split_ifs with h
    · simp [h,SU2WilsonAveragedJets.polar]
    · exact SU2WilsonAveragedJets.quaternion_polar h
  rw [he]
  exact Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
    measurable_const (measurable_id.norm.inv.smul measurable_id)

lemma measurable_coherentChord {n : ℕ} (p : Plaquette 4 n) :
    Measurable (fun U : Field (doubleIndex n)=>coherentChord U p) := by
  have hm (i : Fin 4) : Measurable (fun U : Field (doubleIndex n)=>
      quaternion (SU2WilsonAveragedJets.block U (linkAt p i))) :=
    measurable_polar_quaternion.comp (continuous_mean _).measurable
  have hs (i : Fin 4) : Measurable (fun U : Field (doubleIndex n)=>
      star (quaternion (SU2WilsonAveragedJets.block U (linkAt p i)))) := by
    simpa only [Function.comp_def,starL'_apply] using
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).continuous.measurable.comp (hm i)
  have hh := (((hm 0).mul (hm 1)).mul (hs 2)).mul (hs 3)
  have hhol : Measurable (fun U : Field (doubleIndex n)=>quaternion
      (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))) := by
    convert! hh using 1
    funext U
    simp only [Pi.mul_apply,holonomy,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star]
  exact (hhol.sub measurable_const).norm

private lemma coherentChord_difference_sq_local {n : ℕ} (U V : Field (doubleIndex n))
    (p : Plaquette 4 n) (hU : ∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖) :
    (coherentChord U p-coherentChord V p)^2≤64*∑i : Fin 4,differenceBudget U V (linkAt p i) := by
  let a : Fin 4 → ℝ := fun i=>‖quaternion (SU2WilsonAveragedJets.block U (linkAt p i))-
    quaternion (SU2WilsonAveragedJets.block V (linkAt p i))‖
  have hn : |coherentChord U p-coherentChord V p|≤∑i,a i := by
    have h := norm_holonomy_difference_le
      (fun i=>SU2WilsonAveragedJets.block U (linkAt p i))
      (fun i=>SU2WilsonAveragedJets.block V (linkAt p i))
    have ht := abs_norm_sub_norm_le
      (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-1)
      (quaternion (holonomy (fun i=>SU2WilsonAveragedJets.block V (linkAt p i)))-1)
    rw [sub_sub_sub_cancel_right] at ht
    exact ht.trans h
  have hs := (sq_le_sq₀ (abs_nonneg _) (sum_nonneg (fun i _=>norm_nonneg _))).mpr hn
  rw [sq_abs] at hs
  have hc := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hc
  have hb : (∑i : Fin 4,a i^2)≤16*∑i : Fin 4,differenceBudget U V (linkAt p i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i _=>mean_link_difference_sq_le U V (linkAt p i) (hU i))
  nlinarith only [hs,hc,hb]

/-- Effective one-cell overlap, with constants before every volume and
specified pattern. Regularity is required only at its four-link supports. -/
theorem coherentChord_difference_sum_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U V : Field (doubleIndex n))
    (hU : ∀p∈S,∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖) :
    (∑p∈S,(coherentChord U p-coherentChord V p)^2)≤
      49536*∑e,fieldChord U V e^2 := by
  have h₁ : (∑p∈S,(coherentChord U p-coherentChord V p)^2)≤
      64*∑p∈S,∑i : Fin 4,differenceBudget U V (linkAt p i) := by
    rw [mul_sum]
    exact sum_le_sum (fun p hp=>coherentChord_difference_sq_local U V p (hU p hp))
  have h₂ : (∑p∈S,∑i : Fin 4,differenceBudget U V (linkAt p i))≤
      ∑p : Plaquette 4 n,∑i : Fin 4,differenceBudget U V (linkAt p i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun p _ _=>sum_nonneg (fun i _=>differenceBudget_nonneg U V (linkAt p i)))
  rw [sum_linkAt_total] at h₂
  have h₃ := sum_differenceBudget_le U V
  nlinarith only [h₁,h₂,h₃]

/-- The sum of the specified chords has Lipschitz constant at most
`sqrt(49536 * card S)` in the fine link square-sum chord metric. -/
theorem coherentChord_sum_difference_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U V : Field (doubleIndex n))
    (hU : ∀p∈S,∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖) :
    ((∑p∈S,coherentChord U p)-(∑p∈S,coherentChord V p))^2≤
      49536*(S.card:ℝ)*(∑e,fieldChord U V e^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun p=>coherentChord U p-coherentChord V p)
  rw [sum_sub_distrib] at h
  have ht := mul_le_mul_of_nonneg_left (coherentChord_difference_sum_sq_le S U V hU)
    (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  nlinarith only [h,ht]

/-- Exact squared-curvature source used for positive exponential tilts. -/
def coherentSource {n : ℕ} (S : Finset (Plaquette 4 n)) (U : Field (doubleIndex n)) : ℝ :=
  ∑p∈S,coherentChord U p^2

lemma coherentSource_nonneg {n : ℕ} (S : Finset (Plaquette 4 n)) (U : Field (doubleIndex n)) :
    0≤coherentSource S U := sum_nonneg (fun _ _=>sq_nonneg _)

lemma measurable_coherentSource {n : ℕ} (S : Finset (Plaquette 4 n)) :
    Measurable (coherentSource S) := by
  exact Finset.measurable_sum S (fun p _=>(measurable_coherentChord p).pow_const 2)

lemma coherentChord_le_two {n : ℕ} (U : Field (doubleIndex n)) (p : Plaquette 4 n) :
    coherentChord U p≤2 := by
  exact (norm_sub_le _ _).trans_eq (by rw [norm_quaternion,norm_one]; norm_num)

lemma coherentSource_le_four_card {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) : coherentSource S U≤4*(S.card:ℝ) := by
  have h : (∑p∈S,coherentChord U p^2)≤∑_p∈S,(4:ℝ) := by
    apply sum_le_sum
    intro p _
    have hh := (sq_le_sq₀ (coherentChord_nonneg U p) (by norm_num : (0:ℝ)≤2)).mpr
      (coherentChord_le_two U p)
    norm_num only [show (2:ℝ)^2=4 by norm_num] at hh
    exact hh
  simpa only [sum_const,nsmul_eq_mul,mul_comm,coherentSource] using h

lemma integrable_coherentSource {n : ℕ} (S : Finset (Plaquette 4 n))
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] :
    Integrable (coherentSource S) μ := by
  apply (integrable_const (4*(S.card:ℝ))).mono' (measurable_coherentSource S).aestronglyMeasurable
  apply ae_of_all
  intro U
  rw [Real.norm_eq_abs,abs_of_nonneg (coherentSource_nonneg S U)]
  exact coherentSource_le_four_card S U

/-- The measurable polar fallback is retained. No continuity at a zero
mean is needed for finite exponential sources under a probability law. -/
lemma integrable_exp_coherentSource {n : ℕ} (S : Finset (Plaquette 4 n))
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] (c : ℝ) :
    Integrable (fun U=>Real.exp (c*coherentSource S U)) μ := by
  apply (integrable_const (Real.exp (|c| * (4*(S.card:ℝ))))).mono'
    (((measurable_coherentSource S).const_mul c).exp.aestronglyMeasurable)
  apply ae_of_all
  intro U
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (coherentSource_nonneg S U)).trans
    (mul_le_mul_of_nonneg_left (coherentSource_le_four_card S U) (abs_nonneg c))

/-- At the first scale the actual polar curvature is bounded by a local
physical Wilson energy, even at zero means. This is an observable bound,
not a deterministic replacement for stochastic integration. -/
theorem coherentChord_sq_local_energy_le {n : ℕ} (U : Field (doubleIndex n))
    (p : Plaquette 4 n) :
    coherentChord U p^2≤32832*∑q∈backwardPlaquettes p,
      potential (holonomy (fun i=>U (linkAt q i))) := by
  let A:=∑q∈backwardPlaquettes p,potential (holonomy (fun i=>U (linkAt q i)))
  have ht : (∑j : Fin 2×Fin 2,potential
      (holonomy (fun i=>U (linkAt (blockPlaquetteTile p j) i))))≤4*A := by
    calc
      _ ≤ ∑_j : Fin 2×Fin 2,A := sum_le_sum (fun j _=>single_le_sum
        (fun q _=>(potential_bounds _).1)
        (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
      _ = _ := by norm_num
  have hm : (∑i : Fin 4,∑q∈meanCurvatureNeighborhood (linkAt p i),
      potential (holonomy (fun k=>U (linkAt q k))))≤4*A := by
    calc
      _ ≤ ∑_i : Fin 4,A := sum_le_sum (fun i _=>sum_le_sum_of_subset_of_nonneg
        (fun q hq=>mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩))
        (fun q _ _=>(potential_bounds _).1))
      _ = _ := by norm_num
  have hk : (∑i : Fin 4,softGap (SU2WilsonAveragedJets.block U) U (linkAt p i))≤0 := by
    apply sum_nonpos
    intro i _
    have h := softGap_le_kernelChord_sq_half (SU2WilsonAveragedJets.block U) U (linkAt p i)
    simpa [kernelChord,SU2WilsonAveragedJets.block] using h
  have h := coarse_potential_local_le (SU2WilsonAveragedJets.block U) U p
  change WilsonAveragedSmallLarge.plaquetteChord (SU2WilsonAveragedJets.block U) p^2≤_
  rw [WilsonAveragedSmallLarge.plaquetteChord_sq]
  nlinarith only [h,ht,hm,hk]

/-- Actual coarse source means follow from local physical fine-energy
means under the same probability law. The exterior is unrestricted. -/
theorem coherentSource_mean_le_of_fine_energy {n : ℕ} (S : Finset (Plaquette 4 n))
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    {β C : ℝ} (hβ : 0<β) (hC : 0≤C)
    (henergy : ∀q : Plaquette 4 (doubleIndex n),
      (∫U,β*potential (holonomy (fun i=>U (linkAt q i))) ∂μ)≤C) :
    (∫U,coherentSource S U ∂μ)≤33751296*C*(S.card:ℝ)/β := by
  have hc (q : Plaquette 4 (doubleIndex n)) : Continuous
      (fun U : Field (doubleIndex n)=>β*potential (holonomy (fun i=>U (linkAt q i)))) := by
    simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using
      (SU2WilsonAssembly.ScaleTwo.plaquetteAction q).continuous.const_mul β
  have hi (p : Plaquette 4 n) : Integrable (fun U : Field (doubleIndex n)=>coherentChord U p^2) μ := by
    have h := integrable_coherentSource {p} μ
    change Integrable (fun U=>coherentSource {p} U) μ at h
    simpa only [coherentSource,sum_singleton] using h
  have hlocal (p : Plaquette 4 n) : (∫U,β*coherentChord U p^2 ∂μ)≤33751296*C := by
    have h := integral_mono ((hi p).const_mul β)
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (f:=fun U=>32832*
        ∑q∈backwardPlaquettes p,β*potential (holonomy (fun i=>U (linkAt q i))))
          ((continuous_finsetSum _ (fun q _=>hc q)).const_mul _))
      (fun U=>by
        calc
          _ ≤ β*(32832*∑q∈backwardPlaquettes p,potential (holonomy (fun i=>U (linkAt q i)))) :=
            mul_le_mul_of_nonneg_left (coherentChord_sq_local_energy_le U p) hβ.le
          _ = _ := by rw [←mul_sum]; ring)
    simp only [integral_const_mul] at h
    rw [integral_finsetSum _ (fun q _=>
      CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hc q))] at h
    have hm : (∑q∈backwardPlaquettes p,∫U,β*potential (holonomy (fun i=>U (linkAt q i))) ∂μ)≤1028*C := by
      calc
        _ ≤ ∑_q∈backwardPlaquettes p,C := sum_le_sum (fun q _=>henergy q)
        _ = ((backwardPlaquettes p).card:ℝ)*C := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_backwardPlaquettes_le p) hC
    simpa only [integral_const_mul] using h.trans (by nlinarith only [hm])
  have hsum := sum_le_sum (s:=S) (fun p _=>hlocal p)
  simp only [integral_const_mul] at hsum
  rw [←mul_sum,←integral_finsetSum S (fun p _=>hi p),sum_const,nsmul_eq_mul] at hsum
  apply (le_div_iff₀ hβ).mpr
  change (∫U,(∑p∈S,coherentChord U p^2) ∂μ)*β≤_
  nlinarith only [hsum]

/-- Fine-energy price of the selected coherent-curvature source. -/
def coherentWitnessCost : ℝ := 2*energyWitnessCost
lemma coherentWitnessCost_pos : 0<coherentWitnessCost :=
  mul_pos (by norm_num) energyWitnessCost_pos

/-- A fixed fraction of the original Wilson selected-plaquette source rate. -/
def coherentSourceRate : ℝ :=
  SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale/coherentWitnessCost

lemma coherentSourceRate_pos : 0<coherentSourceRate :=
  div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos coherentWitnessCost_pos

def coherentSourceEntropy : ℝ := 1028*SU2WilsonAssembly.Periodic.partitionCost
lemma coherentSourceEntropy_pos : 0<coherentSourceEntropy :=
  mul_pos (by norm_num) SU2WilsonAssembly.Periodic.partitionCost_pos

/-- Selected coarse curvature is controlled by its actual fine witnesses.
Both the size of the witness union and its overlap are independent of volume. -/
theorem coherentSource_selected_energy_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) :
    coherentSource S U≤coherentWitnessCost*∑q∈S.biUnion backwardPlaquettes,
      potential (holonomy (fun i=>U (linkAt q i))) := by
  have hh := sum_le_sum (s:=S) (fun p _=>coherentChord_sq_local_energy_le U p)
  rw [←mul_sum] at hh
  have hi := sum_backwardPlaquettes_selected_le S
    (fun q=>potential (holonomy (fun i=>U (linkAt q i)))) (fun _=>(potential_bounds _).1)
  change (∑p∈S,coherentChord U p^2)≤_
  dsimp only [coherentWitnessCost,energyWitnessCost]
  nlinarith only [hh,hi]

/-- Any fine selected-energy source bound gives an unrestricted coherent
source bound. No convexity, quiet exterior, or independence is assumed. -/
theorem coherentSource_exp_le_of_fine_source {n : ℕ} (S : Finset (Plaquette 4 n))
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    {β σ H : ℝ} (hβ : 0≤β) (hσ : 0≤σ) (hH : 0≤H)
    (hsource : ∀T : Finset (Plaquette 4 (doubleIndex n)),
      (∫U,Real.exp (σ*β*(∑q∈T,potential (holonomy (fun i=>U (linkAt q i))))) ∂μ)≤
        Real.exp (H*T.card)) :
    (∫U,Real.exp ((σ/coherentWitnessCost)*β*coherentSource S U) ∂μ)≤
      Real.exp ((1028*H)*S.card) := by
  let T := S.biUnion backwardPlaquettes
  have hp (U : Field (doubleIndex n)) :
      (σ/coherentWitnessCost)*β*coherentSource S U≤
        σ*β*(∑q∈T,potential (holonomy (fun i=>U (linkAt q i)))) := by
    have hh := mul_le_mul_of_nonneg_left (coherentSource_selected_energy_le S U)
      (mul_nonneg (div_nonneg hσ coherentWitnessCost_pos.le) hβ)
    apply hh.trans_eq
    dsimp only [T]
    field_simp [coherentWitnessCost_pos.ne']
  have hi := integral_mono
    (integrable_exp_coherentSource S μ ((σ/coherentWitnessCost)*β))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by
      simp only [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      fun_prop))
    (fun U=>Real.exp_le_exp.mpr (hp U))
  apply hi.trans ((hsource T).trans ?_)
  apply Real.exp_le_exp.mpr
  have hc : (T.card:ℝ)≤1028*(S.card:ℝ) := by exact_mod_cast card_backwardUnion_le S
  nlinarith only [mul_le_mul_of_nonneg_left hc hH]

/-- An actual exponential coherent source under the unrestricted original
Wilson law, with constants before positive coupling, volume and pattern. -/
theorem wilson_coherentSource_exp_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 n)) :
    (∫U,Real.exp (coherentSourceRate*β*coherentSource S U)
      ∂fineLaw n (wilsonDensity n β))≤Real.exp (coherentSourceEntropy*S.card) := by
  let μ := fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (wilsonDensity_pos n β)
  apply coherentSource_exp_le_of_fine_source S μ hβ.le
    SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos.le
    SU2WilsonAssembly.Periodic.partitionCost_pos.le
  intro T
  have he : (∫U,Real.exp
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑q∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction q U)) ∂μ)≤
        Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) :=
    SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
  simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,mul_comm] using
    he

/-- Thermal centering from the logarithm of the actual source bound.
The entropy cost is linear in the selected pattern, before every volume. -/
theorem wilson_coherentSource_mean_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 n)) :
    (∫U,coherentSource S U ∂fineLaw n (wilsonDensity n β))≤
      (coherentSourceEntropy/coherentSourceRate)*(S.card:ℝ)/β := by
  let μ := fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (wilsonDensity_pos n β)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ (fun _=>Set.mem_univ _))
    ((integrable_coherentSource S μ).const_mul (coherentSourceRate*β))
    (integrable_exp_coherentSource S μ (coherentSourceRate*β))
  rw [integral_const_mul] at hj
  have hh := Real.exp_le_exp.mp (hj.trans (wilson_coherentSource_exp_moment_le n hβ S))
  have hpos : 0<coherentSourceRate*β := mul_pos coherentSourceRate_pos hβ
  calc
    _≤(coherentSourceEntropy*S.card)/(coherentSourceRate*β) := by
      apply (le_div_iff₀ hpos).2
      nlinarith only [hh]
    _=_ := by ring

/-- A selected coherent source gives a thermal pattern tail under the same
probability law. No convexity or variance premise is needed. -/
theorem coherent_pattern_thermal_le_of_source {n : ℕ}
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    {β p rate H : ℝ} (hβ : 0<β) (hp : 0≤p) (hrate : 0<rate)
    (hbudget : 2*H≤rate*p^2) (S : Finset (Plaquette 4 n))
    (hsource : (∫U,Real.exp (rate*β*coherentSource S U) ∂μ)≤Real.exp (H*S.card)) :
    μ.real {U | ∀q∈S,p/Real.sqrt β≤coherentChord U q}≤
      Real.exp (-(rate*p^2/2)*S.card) := by
  have hc := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ:=μ)
    (X:=coherentSource S) (t:=rate*β) (p^2*S.card/β)
    (mul_pos hrate hβ).le
    (integrable_exp_coherentSource S μ (rate*β))
  have hm : _root_.ProbabilityTheory.mgf (coherentSource S) μ (rate*β)≤
      Real.exp (H*S.card) := hsource
  have hsub : {U : Field (doubleIndex n) | ∀q∈S,p/Real.sqrt β≤coherentChord U q}⊆
      {U | p^2*S.card/β≤coherentSource S U} := by
    intro U hU
    have hh := sum_le_sum (s:=S) (fun q hq=>(sq_le_sq₀
      (div_nonneg hp (Real.sqrt_nonneg β)) (coherentChord_nonneg U q)).mpr (hU q hq))
    simp only [div_pow,Real.sq_sqrt hβ.le,sum_const,nsmul_eq_mul] at hh
    change p^2*(S.card:ℝ)/β≤∑q∈S,coherentChord U q^2
    calc
      _=(S.card:ℝ)*(p^2/β) := by ring
      _≤_ := hh
  apply (measureReal_mono (μ:=μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he : -(rate*β)*(p^2*(S.card:ℝ)/β)+H*S.card=
      (H-rate*p^2)*S.card := by
    field_simp [hβ.ne'];ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  nlinarith only [hh]

/-- Initial coherent patterns have an actual thermal tail without any
pointwise convexity or variance premise. The source includes zero means. -/
theorem wilson_coherent_pattern_thermal_le (n : ℕ) {β p : ℝ} (hβ : 0<β)
    (hp : 0≤p) (hbudget : 2*coherentSourceEntropy≤coherentSourceRate*p^2)
    (S : Finset (Plaquette 4 n)) :
    (fineLaw n (wilsonDensity n β)).real
      {U | ∀q∈S,p/Real.sqrt β≤coherentChord U q}≤
        Real.exp (-(coherentSourceRate*p^2/2)*S.card) := by
  let μ := fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (wilsonDensity_pos n β)
  exact coherent_pattern_thermal_le_of_source μ hβ hp coherentSourceRate_pos hbudget S
    (wilson_coherentSource_exp_moment_le n hβ S)

/-- Source rate after one generated prior and then the next polar mean. -/
def onceGeneratedSourceRate : ℝ :=
  (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale/energyWitnessCost)/coherentWitnessCost

lemma onceGeneratedSourceRate_pos : 0<onceGeneratedSourceRate :=
  div_pos (div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos
    energyWitnessCost_pos) coherentWitnessCost_pos

def onceGeneratedSourceEntropy : ℝ :=
  1028*(1028*SU2WilsonAssembly.Periodic.partitionCost+32)

/-- Coherent sources under the actual once-generated stochastic prior.
All original-Wilson and kernel normalizers are retained. Its constants
are weaker than the initial ones and do not certify arbitrary depth. -/
theorem generated_coherentSource_exp_moment_le (n : ℕ) {β s : ℝ} (hβ : 0<β)
    (hscale : 4*β≤s) (S : Finset (Plaquette 4 n)) :
    (∫U,Real.exp (onceGeneratedSourceRate*β*coherentSource S U)
      ∂coarseLaw (doubleIndex n) s (wilsonDensity (doubleIndex n) β))≤
        Real.exp (onceGeneratedSourceEntropy*S.card) := by
  let μ := coarseLaw (doubleIndex n) s (wilsonDensity (doubleIndex n) β)
  let : IsProbabilityMeasure μ := coarseLaw_probability (doubleIndex n) s _
    (wilsonDensity_pos (doubleIndex n) β)
  apply coherentSource_exp_le_of_fine_source S μ hβ.le
    (div_nonneg SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos.le
      energyWitnessCost_pos.le)
    (by positivity [SU2WilsonAssembly.Periodic.partitionCost_pos])
  intro T
  exact wilson_coarse_energy_source_le (doubleIndex n) hβ hscale T

/-- The next coherent bad pattern has a genuine fixed-depth thermal tail
under that generated law. This is not a uniform-depth concentration theorem. -/
theorem generated_coherent_pattern_thermal_le (n : ℕ) {β s p : ℝ} (hβ : 0<β)
    (hscale : 4*β≤s) (hp : 0≤p)
    (hbudget : 2*onceGeneratedSourceEntropy≤onceGeneratedSourceRate*p^2)
    (S : Finset (Plaquette 4 n)) :
    (coarseLaw (doubleIndex n) s (wilsonDensity (doubleIndex n) β)).real
      {U | ∀q∈S,p/Real.sqrt β≤coherentChord U q}≤
        Real.exp (-(onceGeneratedSourceRate*p^2/2)*S.card) := by
  let μ := coarseLaw (doubleIndex n) s (wilsonDensity (doubleIndex n) β)
  let : IsProbabilityMeasure μ := coarseLaw_probability (doubleIndex n) s _
    (wilsonDensity_pos (doubleIndex n) β)
  exact coherent_pattern_thermal_le_of_source μ hβ hp onceGeneratedSourceRate_pos hbudget S
    (generated_coherentSource_exp_moment_le n hβ hscale S)

/-- A finite-difference self-bound for the actual source. The factor
contains its two actual endpoint values rather than an extensive maximum. -/
theorem coherentSource_difference_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U V : Field (doubleIndex n))
    (hU : ∀p∈S,∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖) :
    (coherentSource S U-coherentSource S V)^2≤
      99072*(coherentSource S U+coherentSource S V)*(∑e,fieldChord U V e^2) := by
  have he : coherentSource S U-coherentSource S V=
      ∑p∈S,(coherentChord U p+coherentChord V p)*(coherentChord U p-coherentChord V p) := by
    rw [coherentSource,coherentSource,←sum_sub_distrib]
    exact sum_congr rfl (fun _ _=>by ring)
  have hc := sum_mul_sq_le_sq_mul_sq S
    (fun p=>coherentChord U p+coherentChord V p)
    (fun p=>coherentChord U p-coherentChord V p)
  have ha : (∑p∈S,(coherentChord U p+coherentChord V p)^2)≤
      2*(coherentSource S U+coherentSource S V) := by
    have h := sum_le_sum (s:=S) (fun p _=>show
      (coherentChord U p+coherentChord V p)^2≤
        2*(coherentChord U p^2+coherentChord V p^2) from by
        nlinarith only [sq_nonneg (coherentChord U p-coherentChord V p)])
    simpa only [mul_sum,sum_add_distrib,coherentSource,mul_add] using h
  have hb := coherentChord_difference_sum_sq_le S U V hU
  have hp := mul_le_mul ha hb (sum_nonneg (fun p (_ : p∈S)=>sq_nonneg _))
    (mul_nonneg (by norm_num) (add_nonneg (coherentSource_nonneg S U) (coherentSource_nonneg S V)))
  rw [he]
  exact hc.trans (by nlinarith only [hp])

/-- The required center domain follows from curvature only on the actual
backward supports of the selected pattern. Exterior plaquettes are free. -/
lemma regular_centers_of_backward_curvature {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) {θ : ℝ} (hθ : θ≤1/512)
    (hU : ∀p∈S,∀q∈backwardPlaquettes p,WilsonAveragedSmallLarge.plaquetteChord U q≤θ) :
    ∀p∈S,∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖ := by
  intro p hp i
  by_contra h
  have hm : ‖mean U (linkAt p i)‖≤1/2 := (lt_of_not_ge h).le
  obtain ⟨q,hq,hbad⟩ := low_mean_has_local_curvature U (linkAt p i) hm
  have hback : q∈backwardPlaquettes p :=
    mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩))
  have hgood := hU p hp q hback
  linarith only [hgood,hbad,hθ]

theorem coherentChord_sum_difference_sq_le_of_curvature {n : ℕ}
    (S : Finset (Plaquette 4 n)) (U V : Field (doubleIndex n)) {θ : ℝ} (hθ : θ≤1/512)
    (hU : ∀p∈S,∀q∈backwardPlaquettes p,WilsonAveragedSmallLarge.plaquetteChord U q≤θ) :
    ((∑p∈S,coherentChord U p)-(∑p∈S,coherentChord V p))^2≤
      49536*(S.card:ℝ)*(∑e,fieldChord U V e^2) :=
  coherentChord_sum_difference_sq_le S U V
    (regular_centers_of_backward_curvature S U hθ hU)

private lemma contDiffAt_polar_quaternion {f : ℝ → ℍ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hne : f x≠0) :
    ContDiffAt ℝ 2 (fun t=>quaternion (SU2WilsonAveragedJets.polar (f t))) x := by
  have h := ((hf.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hf
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne hne] with t ht
  exact SU2WilsonAveragedJets.quaternion_polar ht

/-- The actual squared source is smooth at regular centers, including
vanishing coarse curvature. No differentiability of the chord at zero is used. -/
lemma contDiffAt_coherentSource_curve {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : ℝ → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hM : ∀p∈S,∀i,mean (U 0) (linkAt p i)≠0) :
    ContDiffAt ℝ 2 (fun t=>coherentSource S (U t)) 0 := by
  have hm (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l) := by
    dsimp only [mean]
    exact (ContDiff.sum (fun ε _=>SU2WilsonAveragedHessian.contDiff_path U hU l ε)).const_smul _
  have hp (p : Plaquette 4 n) (hps : p∈S) (i : Fin 4) :
      ContDiffAt ℝ 2 (fun t=>quaternion (SU2WilsonAveragedJets.block (U t) (linkAt p i))) 0 :=
    contDiffAt_polar_quaternion (hm (linkAt p i)).contDiffAt (hM p hps i)
  unfold coherentSource
  apply ContDiffAt.sum
  intro p hps
  have hs (i : Fin 4) : ContDiffAt ℝ 2
      (fun t=>star (quaternion (SU2WilsonAveragedJets.block (U t) (linkAt p i)))) 0 := by
    simpa only [Function.comp_def,starL'_apply] using
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contDiffAt.comp 0 (hp p hps i)
  have hh := (((hp p hps 0).mul (hp p hps 1)).mul (hs 2)).mul (hs 3)
  have hhol : ContDiffAt ℝ 2 (fun t=>quaternion
      (holonomy (fun i=>SU2WilsonAveragedJets.block (U t) (linkAt p i)))) 0 := by
    simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using hh
  exact (hhol.sub contDiffAt_const).norm_sq ℝ

/-- The squared-curvature source bounds its own first response. The
normalization and every ordered connector are those of the actual mean. -/
theorem coherentSource_curve_deriv_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : ℝ → Field (doubleIndex n)) (D : Link 4 (doubleIndex n) → ℍ)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hD : ∀e,HasDerivAt (fun t=>quaternion (U t e)) (D e) 0)
    (hM : ∀p∈S,∀i,(1/2:ℝ)≤‖mean (U 0) (linkAt p i)‖) :
    (deriv (fun t=>coherentSource S (U t)) 0)^2≤
      198144*coherentSource S (U 0)*(∑e,‖D e‖^2) := by
  let f : ℝ → ℝ := fun t=>coherentSource S (U t)
  have hne : ∀p∈S,∀i,mean (U 0) (linkAt p i)≠0 := by
    intro p hp i
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hM p hp i))
  have hf : HasDerivAt f (deriv f 0) 0 :=
    ((contDiffAt_coherentSource_curve S U hU hne).differentiableAt (by norm_num)).hasDerivAt
  have ha := hf.tendsto_slope.norm.pow 2
  have hb := ((tendsto_const_nhds (x:=(99072:ℝ))).mul
    ((tendsto_const_nhds (x:=f 0)).add
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).mul
    (tendsto_finsetSum (univ : Finset (Link 4 (doubleIndex n)))
      (fun e _=>(hD e).tendsto_slope.norm.pow 2))
  have ht : (deriv f 0)^2≤(99072:ℝ)*(f 0+f 0)*(∑e,‖D e‖^2) := by
    apply le_of_tendsto_of_tendsto (by simpa only [Real.norm_eq_abs,sq_abs] using ha) hb
    apply Filter.Eventually.of_forall
    intro t
    have h := mul_le_mul_of_nonneg_left (coherentSource_difference_sq_le S (U 0) (U t) hM)
      (sq_nonneg ‖t⁻¹‖)
    rw [← neg_sub (coherentSource S (U t)) (coherentSource S (U 0)), neg_sq] at h
    simpa only [f,slope,vsub_eq_sub,sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,fieldChord,←mul_sum,mul_left_comm,norm_sub_rev,smul_eq_mul] using! h
  change (deriv f 0)^2≤198144*f 0*(∑e,‖D e‖^2)
  nlinarith only [ht]

/-- Actual left-rotation scores satisfy a volume-independent self-bound,
including coincident sources and zero coarse curvature. -/
theorem coherentSource_geodesic_deriv_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) (A : Link 4 (doubleIndex n) → Vector)
    (hM : ∀p∈S,∀i,(1/2:ℝ)≤‖mean U (linkAt p i)‖) :
    (deriv (fun t=>coherentSource S (fun e=>linkGeodesic (U e) (A e) t)) 0)^2≤
      198144*coherentSource S U*(∑e,‖A e‖^2) := by
  let V : ℝ → Field (doubleIndex n) := fun t e=>linkGeodesic (U e) (A e) t
  have hJ (e : Link 4 (doubleIndex n)) := unitCurveJet_linkGeodesic (U e) (A e) 0
  have hzero : V 0=U := by funext e; simp [V,linkGeodesic]
  have h := coherentSource_curve_deriv_sq_le S V
    (fun e=>deriv (fun t=>quaternion (V t e)) 0)
    (fun e=>(hJ e).smooth)
    (fun e=>((hJ e).smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (by simpa only [hzero] using hM)
  rw [hzero] at h
  have hs : (∑e,‖deriv (fun t=>quaternion (V t e)) 0‖^2)≤∑e,‖A e‖^2 := by
    exact sum_le_sum (fun e _=>(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hJ e).speed)
  exact h.trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num) (coherentSource_nonneg S U)))

/-- The same source in genuine logarithmic coordinates, about an arbitrary
fixed group field. Fixed exteriors can be absorbed in that field. -/
theorem coherentSource_logRay_deriv_sq_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) (B A : Link 4 (doubleIndex n) → Vector)
    (hB : ∀e,‖B e‖≤1)
    (hM : ∀p∈S,∀i,(1/2:ℝ)≤‖SU2WilsonAveragedPaths.mean (n:=n)
      (fun e : Link 4 (doubleIndex n)=>expChart (B e)*U e) (linkAt p i)‖) :
    (deriv (fun t : ℝ=>coherentSource S (fun e=>expChart (B e+t • A e)*U e)) 0)^2≤
      1783296*coherentSource S (fun e=>expChart (B e)*U e)*(∑e,‖A e‖^2) := by
  let V : ℝ → Field (doubleIndex n) := fun t e=>expChart (B e+t • A e)*U e
  have hJ (e : Link 4 (doubleIndex n)) :
      UnitCurveJet (fun t=>quaternion (V t e)) 0 (3*‖A e‖) := by
    simpa only [V,quaternion_mul,add_zero] using
      (SU2WilsonAveragedSmallFieldHessian.unitCurveJet_logRay (hB e) (A e)).mul
        (UnitCurveJet.const (U e) 0)
  have hzero : V 0=(fun e=>expChart (B e)*U e) := by funext e; simp [V]
  have h := coherentSource_curve_deriv_sq_le S V
    (fun e=>deriv (fun t=>quaternion (V t e)) 0)
    (fun e=>(hJ e).smooth)
    (fun e=>((hJ e).smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (by simpa only [hzero] using hM)
  rw [hzero] at h
  have hs : (∑e,‖deriv (fun t=>quaternion (V t e)) 0‖^2)≤9*∑e,‖A e‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    have hj := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤3*‖A e‖)).mpr (hJ e).speed
    nlinarith only [hj]
  have ht := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ)≤198144)
      (coherentSource_nonneg S (fun e=>expChart (B e)*U e)))
  calc
    _ ≤ 198144*coherentSource S (fun e=>expChart (B e)*U e)*
        (∑e,‖deriv (fun t=>quaternion (V t e)) 0‖^2) := h
    _ ≤ 198144*coherentSource S (fun e=>expChart (B e)*U e)*(9*∑e,‖A e‖^2) := ht
    _ = _ := by ring

private lemma polar_curve_jet_bounds {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    {b : ℝ} (hb : 0≤b) (hr : (1/2:ℝ)≤‖f 0‖)
    (h₁ : ‖deriv f 0‖^2≤b) (h₂ : ‖deriv (deriv f) 0‖≤b) :
    ‖deriv (fun t=>quaternion (SU2WilsonAveragedJets.polar (f t))) 0‖^2≤16*b ∧
      ‖deriv (deriv (fun t=>quaternion (SU2WilsonAveragedJets.polar (f t)))) 0‖≤24*b := by
  let u : ℝ → ℍ := fun t=>quaternion (SU2WilsonAveragedJets.polar (f t))
  let r : ℝ → ℝ := fun t=>‖f t‖
  have hn : f 0≠0 := norm_pos_iff.mp (by linarith only [hr])
  have hu : ContDiffAt ℝ 2 u 0 := contDiffAt_polar_quaternion hf.contDiffAt hn
  have hrc : ContDiffAt ℝ 2 r 0 := hf.contDiffAt.norm ℝ hn
  have hdu : HasDerivAt u (deriv u 0) 0 :=
    (hu.differentiableAt (by norm_num)).hasDerivAt
  have hdr : HasDerivAt r (deriv r 0) 0 :=
    (hrc.differentiableAt (by norm_num)).hasDerivAt
  have hv : (deriv r 0)^2≤b :=
    (deriv_norm_sq_le (hf.differentiable (by norm_num)) hn).trans h₁
  have hs : ‖deriv u 0‖^2≤16*b := by
    have ha := hdu.tendsto_slope.norm.pow 2
    have hc := ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)).tendsto_slope.norm.pow 2
    have hlim := le_of_tendsto_of_tendsto ha
      ((tendsto_const_nhds (x:=(16:ℝ))).mul hc) (Filter.Eventually.of_forall (fun t=>by
        have h := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤4*‖f 0-f t‖)).mpr
          (polar_difference_le (r:=f t) hr)
        have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ‖t⁻¹‖)
        convert! hh using 1 <;>
          simp only [u,slope,vsub_eq_sub,sub_zero,norm_smul,Real.norm_eq_abs,
            mul_pow,sq_abs,norm_sub_rev]; ring))
    exact hlim.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hra : |deriv (deriv r) 0|≤3*b := by
    rw [(hasDerivAt_deriv_norm_general hf hn).deriv,abs_div,abs_norm]
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    have hi := abs_real_inner_le_norm (f 0) (deriv (deriv f) 0)
    have hnz : 0≤‖deriv f 0‖^2-(deriv r 0)^2 :=
      sub_nonneg.mpr (deriv_norm_sq_le (hf.differentiable (by norm_num)) hn)
    have hh := abs_add_le (‖deriv f 0‖^2-(deriv r 0)^2)
      ⟪f 0,deriv (deriv f) 0⟫_ℝ
    rw [abs_of_nonneg hnz] at hh
    have hi' := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (f 0))
    nlinarith only [hh,hi,hi',h₁,sq_nonneg (deriv r 0),
      mul_le_mul_of_nonneg_right hr hb]
  have he : deriv f=ᶠ[𝓝 0] fun t=>deriv r t • u t+r t • deriv u t := by
    filter_upwards [hrc.eventually (by norm_num),hu.eventually (by norm_num)] with t ht₁ ht₂
    have h := (ht₁.differentiableAt (by norm_num)).hasDerivAt.smul
      (ht₂.differentiableAt (by norm_num)).hasDerivAt
    have hre : r • u=f := by funext t; exact (polar_recover (f t)).symm
    rw [hre] at h
    simpa only [add_comm] using h.deriv
  have hrc₁ : ContDiffAt ℝ 1 (deriv r) 0 := hrc.derivWithin (by norm_num)
  have hu₁ : ContDiffAt ℝ 1 (deriv u) 0 := hu.derivWithin (by norm_num)
  have hddr := (hrc₁.differentiableAt (by norm_num)).hasDerivAt
  have hddu := (hu₁.differentiableAt (by norm_num)).hasDerivAt
  have hsecond := ((hddr.smul hdu).add (hdr.smul hddu)).congr_of_eventuallyEq he
  have hid : r 0 • deriv (deriv u) 0=deriv (deriv f) 0-
      deriv (deriv r) 0 • u 0-(2*deriv r 0) • deriv u 0 := by
    rw [hsecond.deriv]
    module
  have hproduct : 2*|deriv r 0| * ‖deriv u 0‖≤8*b := by
    have hz := sq_nonneg (4*|deriv r 0|-‖deriv u 0‖)
    nlinarith only [hz,hv,hs,sq_abs (deriv r 0)]
  have hn₂ := norm_sub_le (deriv (deriv f) 0-deriv (deriv r) 0 • u 0)
    ((2*deriv r 0) • deriv u 0)
  have hn₁ := norm_sub_le (deriv (deriv f) 0) (deriv (deriv r) 0 • u 0)
  rw [←hid,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (f 0)),norm_smul,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hn₂
  rw [norm_smul,Real.norm_eq_abs,show ‖u 0‖=1 from norm_quaternion _,mul_one] at hn₁
  exact ⟨hs,by
    have hm := mul_le_mul_of_nonneg_right hr (norm_nonneg (deriv (deriv u) 0))
    change ‖deriv (deriv u) 0‖≤24*b
    nlinarith only [hn₁,hn₂,h₂,hra,hproduct,hm]⟩

private lemma product_curve_jet_bounds {f g : ℝ → ℍ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hfn : ‖f 0‖=1) (hgn : ‖g 0‖=1) {a b : ℝ} (ha : 0≤a) (_hb : 0≤b)
    (hf₁ : ‖deriv f 0‖≤a) (hg₁ : ‖deriv g 0‖≤b)
    (hf₂ : ‖deriv (deriv f) 0‖≤a^2) (hg₂ : ‖deriv (deriv g) 0‖≤b^2) :
    ‖deriv (fun t=>f t*g t) 0‖≤a+b ∧
      ‖deriv (deriv (fun t=>f t*g t)) 0‖≤(a+b)^2 := by
  have hfd := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hgd := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hf₁c : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hg₁c : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (by norm_num)
  have hfdd := (hf₁c.differentiableAt (by norm_num)).hasDerivAt
  have hgdd := (hg₁c.differentiableAt (by norm_num)).hasDerivAt
  have he : deriv (fun t=>f t*g t)=ᶠ[𝓝 0]
      fun t=>deriv f t*g t+f t*deriv g t := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with t ht₁ ht₂
    exact ((ht₁.differentiableAt (by norm_num)).hasDerivAt.mul
      (ht₂.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hsecond := ((hfdd.mul hgd).add (hfd.mul hgdd)).congr_of_eventuallyEq he
  constructor
  · rw [he.eq_of_nhds]
    calc
      _ ≤ ‖deriv f 0*g 0‖+‖f 0*deriv g 0‖ := norm_add_le _ _
      _ = ‖deriv f 0‖+‖deriv g 0‖ := by
        rw [norm_mul,norm_mul,hfn,hgn,mul_one,one_mul]
      _ ≤ _ := add_le_add hf₁ hg₁
  · rw [hsecond.deriv]
    calc
      _ ≤ (‖deriv (deriv f) 0*g 0‖+‖deriv f 0*deriv g 0‖)+
          (‖deriv f 0*deriv g 0‖+‖f 0*deriv (deriv g) 0‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ = ‖deriv (deriv f) 0‖+2*(‖deriv f 0‖*‖deriv g 0‖)+‖deriv (deriv g) 0‖ := by
        rw [norm_mul,norm_mul,norm_mul,hfn,hgn,mul_one,one_mul]
        ring
      _ ≤ a^2+2*(a*b)+b^2 := by
        have h := mul_le_mul hf₁ hg₁ (norm_nonneg _) ha
        nlinarith only [h,hf₂,hg₂]
      _ = _ := by ring

private lemma conjugate_curve_jet_bounds {f : ℝ → ℍ}
    (hf : ContDiffAt ℝ 2 f 0) :
    ‖deriv (fun t=>star (f t)) 0‖=‖deriv f 0‖ ∧
      ‖deriv (deriv (fun t=>star (f t))) 0‖=‖deriv (deriv f) 0‖ := by
  let L : ℍ →L[ℝ] ℍ := (starL' ℝ : ℍ ≃L[ℝ] ℍ).toContinuousLinearMap
  have he : deriv (fun t=>star (f t))=ᶠ[𝓝 0] fun t=>star (deriv f t) := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hc₁ : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hsecond := (L.hasFDerivAt.comp_hasDerivAt 0
    (hc₁.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq he
  exact ⟨by rw [he.eq_of_nhds,norm_star],by rw [hsecond.deriv]; exact norm_star _⟩

private lemma unitChord_second_le (v : ℝ → SU2)
    (hv : ContDiffAt ℝ 2 (fun t=>quaternion (v t)) 0) :
    |deriv (deriv (fun t=>‖quaternion (v t)-1‖^2)) 0|≤
      2*‖deriv (deriv (fun t=>quaternion (v t))) 0‖ := by
  let f : ℝ → ℍ := fun t=>quaternion (v t)
  have heq : (fun t=>‖quaternion (v t)-1‖^2)=fun t=>2*(1-realCLM (f t)) := by
    funext t
    rw [norm_quaternion_sub_one_sq,Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  have he : deriv (fun t=>2*(1-realCLM (f t)))=ᶠ[𝓝 0]
      fun t=>(-2:ℝ)*realCLM (deriv f t) := by
    filter_upwards [hv.eventually (by norm_num)] with t ht
    have h := ((realCLM.hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by norm_num)).hasDerivAt).const_sub 1).const_mul 2
    convert! h.deriv using 1; ring
  have hf₁ : ContDiffAt ℝ 1 (deriv f) 0 := hv.derivWithin (by norm_num)
  have hsecond := ((realCLM.hasFDerivAt.comp_hasDerivAt 0
    (hf₁.differentiableAt (by norm_num)).hasDerivAt).const_mul (-2)).congr_of_eventuallyEq he
  rw [heq,hsecond.deriv,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)]
  have hr : |realCLM (deriv (deriv f) 0)|≤‖deriv (deriv f) 0‖ := by
    have h := realCLM.le_opNorm (deriv (deriv f) 0)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) norm_realCLM_le)
  nlinarith only [hr]

/-- The true second response of the squared source has a uniform bound
with every acceleration and overlapping-link contact retained. The
metric here is fine-link counting mass. -/
theorem coherentSource_curve_second_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : ℝ → Field (doubleIndex n)) (a : Link 4 (doubleIndex n) → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e))
    (hM : ∀p∈S,∀i,(1/2:ℝ)≤‖mean (U 0) (linkAt p i)‖) :
    |deriv (deriv (fun t=>coherentSource S (U t))) 0|≤154800*∑e,a e^2 := by
  let b : Link 4 n → ℝ := fun l=>(1/16:ℝ)*∑ε : PathIndex,(pathBudget a l ε)^2
  let w (l : Link 4 n) (t : ℝ) := quaternion (SU2WilsonAveragedJets.block (U t) l)
  have hb (l : Link 4 n) : 0≤b l := by dsimp [b]; positivity
  have hm (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l) :=
    SU2WilsonAveragedHessian.contDiff_meanCurve _ (fun ε=>(unitCurveJet_path U a 0 hU l ε).smooth)
  have hne (p : Plaquette 4 n) (hp : p∈S) (i : Fin 4) :
      mean (U 0) (linkAt p i)≠0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hM p hp i))
  have hw (p : Plaquette 4 n) (hp : p∈S) (i : Fin 4) :
      ContDiffAt ℝ 2 (w (linkAt p i)) 0 :=
    contDiffAt_polar_quaternion (hm _).contDiffAt (hne p hp i)
  have hwj (p : Plaquette 4 n) (hp : p∈S) (i : Fin 4) :
      ‖deriv (w (linkAt p i)) 0‖≤5*Real.sqrt (b (linkAt p i)) ∧
      ‖deriv (deriv (w (linkAt p i))) 0‖≤(5*Real.sqrt (b (linkAt p i)))^2 := by
    have hj := meanCurve_jet_bounds _ _ 0 (fun ε=>unitCurveJet_path U a 0 hU (linkAt p i) ε)
    have hh := polar_curve_jet_bounds (hm (linkAt p i)) (hb _) (hM p hp i) hj.1 hj.2
    change ‖deriv (w (linkAt p i)) 0‖^2≤16*b (linkAt p i) ∧
      ‖deriv (deriv (w (linkAt p i))) 0‖≤24*b (linkAt p i) at hh
    have hs := Real.sq_sqrt (hb (linkAt p i))
    constructor
    · nlinarith only [hh.1,hs,norm_nonneg (deriv (w (linkAt p i)) 0),Real.sqrt_nonneg (b (linkAt p i))]
    · nlinarith only [hh.2,hs,hb (linkAt p i)]
  have hlocal (p : Plaquette 4 n) (hp : p∈S) :
      |deriv (deriv (fun t=>coherentChord (U t) p^2)) 0|≤
        200*∑i : Fin 4,b (linkAt p i) := by
    let c : Fin 4 → ℝ := fun i=>5*Real.sqrt (b (linkAt p i))
    let f : Fin 4 → ℝ → ℍ := fun i t=>if i=2 ∨ i=3 then star (w (linkAt p i) t) else w (linkAt p i) t
    have hc (i : Fin 4) : 0≤c i := by dsimp [c]; positivity
    have hf (i : Fin 4) : ContDiffAt ℝ 2 (f i) 0 := by
      dsimp only [f]
      split_ifs
      · simpa only [Function.comp_def,starL'_apply] using
          (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contDiffAt.comp 0 (hw p hp i)
      · exact hw p hp i
    have hfn (i : Fin 4) : ‖f i 0‖=1 := by
      dsimp only [f,w]
      split_ifs <;> simp only [norm_star,norm_quaternion]
    have hfj (i : Fin 4) : ‖deriv (f i) 0‖≤c i ∧
        ‖deriv (deriv (f i)) 0‖≤(c i)^2 := by
      dsimp only [f]
      split_ifs
      · rw [(conjugate_curve_jet_bounds (hw p hp i)).1,
          (conjugate_curve_jet_bounds (hw p hp i)).2]
        exact hwj p hp i
      · exact hwj p hp i
    have hj₁ := product_curve_jet_bounds (hf 0) (hf 1) (hfn 0) (hfn 1)
      (hc 0) (hc 1) (hfj 0).1 (hfj 1).1 (hfj 0).2 (hfj 1).2
    have hj₂ := product_curve_jet_bounds ((hf 0).mul (hf 1)) (hf 2)
      (by rw [norm_mul,hfn,hfn,mul_one]) (hfn 2)
      (add_nonneg (hc 0) (hc 1)) (hc 2) hj₁.1 (hfj 2).1 hj₁.2 (hfj 2).2
    have hj₃ := product_curve_jet_bounds (((hf 0).mul (hf 1)).mul (hf 2)) (hf 3)
      (by rw [norm_mul,norm_mul,hfn,hfn,hfn,mul_one,mul_one]) (hfn 3)
      (add_nonneg (add_nonneg (hc 0) (hc 1)) (hc 2)) (hc 3)
      hj₂.1 (hfj 3).1 hj₂.2 (hfj 3).2
    let v : ℝ → SU2 := fun t=>holonomy (fun i=>SU2WilsonAveragedJets.block (U t) (linkAt p i))
    have he : (fun t=>quaternion (v t))=fun t=>f 0 t*f 1 t*f 2 t*f 3 t := by
      funext t
      simp only [v,holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
      simp [f,w]
    have hv : ContDiffAt ℝ 2 (fun t=>quaternion (v t)) 0 := by
      rw [he]; exact (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
    have hj : ‖deriv (deriv (fun t=>quaternion (v t))) 0‖≤100*∑i : Fin 4,b (linkAt p i) := by
      rw [he]
      have hh := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=c)
      norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
      have hec : (∑i : Fin 4,c i^2)=25*∑i : Fin 4,b (linkAt p i) := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _=>by dsimp [c]; rw [mul_pow,Real.sq_sqrt (hb _)]; norm_num)
      rw [hec,show (∑i : Fin 4,c i)=c 0+c 1+c 2+c 3 by simp [Fin.sum_univ_four,add_assoc]] at hh
      nlinarith only [hj₃.2,hh]
    have h := unitChord_second_le v hv
    calc
      _ ≤ 2*‖deriv (deriv (fun t=>quaternion (v t))) 0‖ := h
      _ ≤ 2*(100*∑i : Fin 4,b (linkAt p i)) := mul_le_mul_of_nonneg_left hj (by norm_num)
      _ = _ := by ring
  have hsc (p : Plaquette 4 n) (hp : p∈S) :
      ContDiffAt ℝ 2 (fun t=>coherentChord (U t) p^2) 0 := by
    have h := contDiffAt_coherentSource_curve {p} U (fun e=>(hU e).smooth)
      (by
        intro q hq i
        have hqp : q=p := by simpa only [mem_singleton] using hq
        subst q
        exact hne p hp i)
    simpa only [coherentSource,sum_singleton] using h
  have hsum := iteratedDeriv_fun_sum (n:=2) hsc
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hsum
  change |deriv (deriv (fun t=>∑p∈S,coherentChord (U t) p^2)) 0|≤_
  rw [hsum]
  have hs : (∑p∈S,∑i : Fin 4,b (linkAt p i))≤6*∑l : Link 4 n,b l := by
    rw [←sum_linkAt_total b]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun p _ _=>sum_nonneg (fun i _=>hb (linkAt p i)))
  have hb_sum : (∑l : Link 4 n,b l)≤129*∑e,a e^2 := by
    dsimp only [b]
    rw [←mul_sum]
    have h := mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le a)
      (by norm_num : (0:ℝ)≤1/16)
    unfold MaxwellAveragedGap.mass at h
    exact h.trans (by nlinarith only [sum_nonneg (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>sq_nonneg (a e))])
  calc
    _ ≤ ∑p∈S,|deriv (deriv (fun t=>coherentChord (U t) p^2)) 0| := abs_sum_le_sum_abs _ _
    _ ≤ 200*∑p∈S,∑i : Fin 4,b (linkAt p i) := by
      rw [mul_sum]; exact sum_le_sum hlocal
    _ ≤ _ := by nlinarith only [hs,hb_sum]

/-- The source Hessian bound in the same logarithmic coordinates as the
regional potential, before choosing the volume or rotation frames. -/
theorem coherentSource_logRay_second_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) (B A : Link 4 (doubleIndex n) → Vector)
    (hB : ∀e,‖B e‖≤1)
    (hM : ∀p∈S,∀i,(1/2:ℝ)≤‖mean
      (fun e : Link 4 (doubleIndex n)=>expChart (B e)*U e) (linkAt p i)‖) :
    |deriv (deriv (fun t : ℝ=>coherentSource S
      (fun e=>expChart (B e+t • A e)*U e))) 0|≤1393200*∑e,‖A e‖^2 := by
  let V : ℝ → Field (doubleIndex n) := fun t e=>expChart (B e+t • A e)*U e
  have hJ (e : Link 4 (doubleIndex n)) :
      UnitCurveJet (fun t=>quaternion (V t e)) 0 (3*‖A e‖) := by
    simpa only [V,quaternion_mul,add_zero] using
      (SU2WilsonAveragedSmallFieldHessian.unitCurveJet_logRay (hB e) (A e)).mul
        (UnitCurveJet.const (U e) 0)
  have hzero : V 0=(fun e=>expChart (B e)*U e) := by funext e; simp [V]
  have h := coherentSource_curve_second_le S V (fun e=>3*‖A e‖) hJ
    (by simpa only [hzero] using hM)
  have he : (∑e,(3*‖A e‖)^2)=9*∑e,‖A e‖^2 := by
    simp only [mul_pow,show (3:ℝ)^2=9 by norm_num,mul_sum]
  rw [he] at h
  nlinarith only [h]

/-- On any parameter space whose fields have the required local regular
centers, the actual source is continuous. No exterior center is restricted. -/
lemma continuous_coherentSource {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : Finset (Plaquette 4 n)) (U : X → Field (doubleIndex n)) (hU : Continuous U)
    (hM : ∀x,∀p∈S,∀i,mean (U x) (linkAt p i)≠0) :
    Continuous (fun x=>coherentSource S (U x)) := by
  have hm (l : Link 4 n) : Continuous (fun x=>mean (U x) l) :=
    (continuous_mean l).comp hU
  have hp (p : Plaquette 4 n) (hps : p∈S) (i : Fin 4) : Continuous
      (fun x=>quaternion (SU2WilsonAveragedJets.block (U x) (linkAt p i))) := by
    have h := ((hm (linkAt p i)).norm.inv₀
      (fun x=>norm_ne_zero_iff.mpr (hM x p hps i))).smul (hm (linkAt p i))
    apply h.congr
    intro x
    exact (SU2WilsonAveragedJets.quaternion_polar (hM x p hps i)).symm
  unfold coherentSource
  apply continuous_finsetSum
  intro p hps
  have hs (i : Fin 4) : Continuous
      (fun x=>star (quaternion (SU2WilsonAveragedJets.block (U x) (linkAt p i)))) :=
    (hp p hps i).star
  have hh := (((hp p hps 0).mul (hp p hps 1)).mul (hs 2)).mul (hs 3)
  have hhol : Continuous (fun x=>quaternion
      (holonomy (fun i=>SU2WilsonAveragedJets.block (U x) (linkAt p i)))) := by
    apply hh.congr
    intro x
    simp only [Pi.mul_apply,holonomy,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star]
  exact ((hhol.sub continuous_const).norm).pow 2

/-! ## Concentration from variance under positive tilts -/

section WeightedTilt
variable {X : Type*} [TopologicalSpace X]
open WilsonBlockElimination

/-- Exact unnormalized density of a positive source tilt. Its partition
is retained by `expectation` and `logPartition`. -/
def tiltWeight (W F : C(X,ℝ)) (t : ℝ) : C(X,ℝ) :=
  ⟨fun x=>W x*Real.exp (t*F x),by fun_prop⟩

@[simp] lemma tiltWeight_zero (W F : C(X,ℝ)) : tiltWeight W F 0=W := by
  ext x
  simp [tiltWeight]

lemma tiltWeight_pos (W F : C(X,ℝ)) (hW : ∀x,0<W x) (t : ℝ) (x : X) :
    0<tiltWeight W F t x := mul_pos (hW x) (Real.exp_pos _)

private lemma continuous_tiltWeight (W F : C(X,ℝ)) :
    Continuous (fun p : ℝ × X=>tiltWeight W F p.1 p.2) := by
  simp only [tiltWeight,ContinuousMap.coe_mk]
  fun_prop

private lemma hasDerivAt_tiltWeight (W F : C(X,ℝ)) (t : ℝ) (x : X) :
    HasDerivAt (fun s=>tiltWeight W F s x)
      (-(-1:ℝ)*(tiltWeight W F t x*F x)) t := by
  convert! (((hasDerivAt_id t).mul_const (F x)).exp).const_mul (W x) using 1
  simp only [tiltWeight,ContinuousMap.coe_mk,id_eq,mul_comm]
  ring

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Differentiation is under the same normalized tilted density. -/
lemma hasDerivAt_tiltMean (W F : C(X,ℝ)) (hW : ∀x,0<W x) (t : ℝ) :
    HasDerivAt (fun s=>expectation μ (tiltWeight W F s) F)
      (covariance μ (tiltWeight W F t) F F) t := by
  have hF : Continuous (fun p : ℝ × X=>F p.2) := F.continuous.comp continuous_snd
  have h := WilsonBoundaryResponse.hasDerivAt_expectation μ (-1)
    (tiltWeight W F) (fun _=>F) (fun _=>F) (fun _=>0)
    (continuous_tiltWeight W F) hF hF continuous_const
    (hasDerivAt_tiltWeight W F) (fun s x=>hasDerivAt_const s (F x)) t
    (tiltWeight_pos W F hW t)
  simpa only [expectation_zero,neg_one_mul,zero_sub,neg_neg] using h

def tiltLogMoment (W F : C(X,ℝ)) (t : ℝ) : ℝ :=
  WilsonBoundaryResponse.logPartition μ (tiltWeight W F t)-
    WilsonBoundaryResponse.logPartition μ W

omit [CompactSpace X] [BorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
@[simp] lemma tiltLogMoment_zero (W F : C(X,ℝ)) : tiltLogMoment μ W F 0=0 := by
  simp [tiltLogMoment]

lemma hasDerivAt_tiltLogMoment (W F : C(X,ℝ)) (hW : ∀x,0<W x) (t : ℝ) :
    HasDerivAt (tiltLogMoment μ W F)
      (expectation μ (tiltWeight W F t) F) t := by
  have h := WilsonBoundaryResponse.hasDerivAt_logPartition μ (-1)
    (tiltWeight W F) (fun _=>F) (continuous_tiltWeight W F)
    (F.continuous.comp continuous_snd) (hasDerivAt_tiltWeight W F) t
    (tiltWeight_pos W F hW t)
  convert! h.sub_const (WilsonBoundaryResponse.logPartition μ W) using 1
  simp only [neg_neg,one_mul]

/-- A self-bound for the actual variance under every positive tilt gives
a quantitative mean bound. No log-Sobolev or Gaussian comparison is assumed. -/
theorem tiltMean_le_of_variance (W F : C(X,ℝ)) (hW : ∀x,0<W x)
    {c T : ℝ} (hT : 0≤T)
    (hvar : ∀s∈Set.Icc 0 T,covariance μ (tiltWeight W F s) F F≤
      c*expectation μ (tiltWeight W F s) F) :
    expectation μ (tiltWeight W F T) F≤Real.exp (c*T)*expectation μ W F := by
  let M : ℝ → ℝ := fun s=>expectation μ (tiltWeight W F s) F
  let Y : ℝ → ℝ := fun s=>M s*Real.exp (-c*s)
  have hd (s : ℝ) : HasDerivAt Y
      ((covariance μ (tiltWeight W F s) F F-c*M s)*Real.exp (-c*s)) s := by
    convert! (hasDerivAt_tiltMean μ W F hW s).mul
      (((hasDerivAt_id s).const_mul (-c)).exp) using 1
    dsimp only [Y,M,id_eq]
    ring
  have hm : AntitoneOn Y (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s _=>(hd s).continuousAt.continuousWithinAt)
      (fun s _=>(hd s).hasDerivWithinAt)
      (fun s hs=>mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hvar s (interior_subset hs))) (Real.exp_pos _).le)
  have h := hm (by exact ⟨le_rfl,hT⟩) (by exact ⟨hT,le_rfl⟩) hT
  change M T*Real.exp (-c*T)≤M 0*Real.exp (-c*0) at h
  simp only [mul_zero,Real.exp_zero,mul_one,M,tiltWeight_zero] at h
  have hh := (le_div_iff₀ (Real.exp_pos (-c*T))).mpr h
  rw [neg_mul,Real.exp_neg,div_inv_eq_mul,mul_comm] at hh
  exact hh

/-- The exact logarithmic moment is bounded from tilted variances and
the original mean. Normalizers of both the source and original law remain. -/
theorem tiltLogMoment_le_of_variance (W F : C(X,ℝ)) (hW : ∀x,0<W x)
    (hF : ∀x,0≤F x) {c T : ℝ} (hc : 0≤c) (hT : 0≤T)
    (hvar : ∀s∈Set.Icc 0 T,covariance μ (tiltWeight W F s) F F≤
      c*expectation μ (tiltWeight W F s) F) :
    tiltLogMoment μ W F T≤T*Real.exp (c*T)*expectation μ W F := by
  have hmean0 := expectation_nonneg μ W F hW hF
  have hm (s : ℝ) (hs : s∈Set.Icc 0 T) :
      expectation μ (tiltWeight W F s) F≤Real.exp (c*T)*expectation μ W F := by
    have h := tiltMean_le_of_variance μ W F hW hs.1
      (fun r hr=>hvar r ⟨hr.1,hr.2.trans hs.2⟩)
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc)) hmean0)
  have h := (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le
    (fun s _=>(hasDerivAt_tiltLogMoment μ W F hW s).continuousAt.continuousWithinAt)
    (fun s _=>(hasDerivAt_tiltLogMoment μ W F hW s).differentiableAt.differentiableWithinAt)
    (fun s hs=>by
      rw [(hasDerivAt_tiltLogMoment μ W F hW s).deriv]
      exact hm s (interior_subset hs))
    0 (by exact ⟨le_rfl,hT⟩) T (by exact ⟨hT,le_rfl⟩) hT
  simpa only [tiltLogMoment_zero,sub_zero,mul_assoc,mul_comm,mul_left_comm] using h

omit [Nonempty X] in
/-- The logarithmic moment is exactly the moment under the original
normalized law. No partition function is discarded. -/
lemma exp_tiltLogMoment (W F : C(X,ℝ)) (hW : ∀x,0<W x) (t : ℝ) :
    Real.exp (tiltLogMoment μ W F t)=
      ∫ x,Real.exp (t*F x) ∂normalizedLaw μ W := by
  rw [tiltLogMoment,Real.exp_sub]
  rw [WilsonBoundaryResponse.logPartition,WilsonBoundaryResponse.logPartition,
    Real.exp_log (partition_pos μ (tiltWeight W F t) (tiltWeight_pos W F hW t)),
    Real.exp_log (partition_pos μ W hW)]
  let E : C(X,ℝ) := ⟨fun x=>Real.exp (t*F x),by fun_prop⟩
  rw [show (fun x=>Real.exp (t*F x))=E from rfl,integral_normalizedLaw μ W hW E]
  rfl

omit [Nonempty X] in
/-- Positive-source Markov bound for the actual normalized weighted law. -/
theorem source_tail_le (W F : C(X,ℝ)) (hW : ∀x,0<W x)
    {T a K : ℝ} (hT : 0≤T) (hK : tiltLogMoment μ W F T≤K) :
    (normalizedLaw μ W).real {x | a≤F x}≤Real.exp (K-T*a) := by
  let P:=normalizedLaw μ W
  let : IsProbabilityMeasure P := isProbabilityMeasure_normalizedLaw μ W hW
  have hE : MeasurableSet {x | a≤F x} := measurableSet_le measurable_const F.continuous.measurable
  have hi : Integrable (fun x=>Real.exp (T*F x)) P :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun P (by fun_prop)
  have hb : Real.exp (T*a)*P.real {x | a≤F x}≤∫ x,Real.exp (T*F x) ∂P := by
    have h := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hE
      (fun x hx=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hT))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h.trans (setIntegral_le_integral hi (ae_of_all _ (fun _=>(Real.exp_pos _).le)))
  have hm : (∫ x,Real.exp (T*F x) ∂P)≤Real.exp K := by
    rw [←exp_tiltLogMoment μ W F hW T]
    exact Real.exp_le_exp.mpr hK
  have hh : P.real {x | a≤F x}≤Real.exp K/Real.exp (T*a) :=
    (le_div_iff₀ (Real.exp_pos (T*a))).mpr (by rw [mul_comm]; exact hb.trans hm)
  simpa only [Real.exp_sub] using hh

/-- A thermal mean and a self-bounded variance under every required tilt
give a birth activity exponentially small in both the threshold squared
and pattern cardinality. These are hypotheses about the actual law. -/
theorem thermal_source_tail_le (W F : C(X,ℝ)) (hW : ∀x,0<W x)
    (hF : ∀x,0≤F x) {β τ v C₀ p : ℝ} (hβ : 0<β) (hτ : 0≤τ)
    (hv : 0≤v) (N : ℕ)
    (hmean : expectation μ W F≤C₀*(N:ℝ)/β)
    (hp : 2*Real.exp (v*τ)*C₀≤p^2)
    (hvar : ∀s∈Set.Icc 0 (τ*β),covariance μ (tiltWeight W F s) F F≤
      (v/β)*expectation μ (tiltWeight W F s) F) :
    (normalizedLaw μ W).real {x | p^2*(N:ℝ)/β≤F x}≤
      Real.exp (-τ*p^2*(N:ℝ)/2) := by
  have hcT : (v/β)*(τ*β)=v*τ := by field_simp
  have hm : tiltLogMoment μ W F (τ*β)≤τ*Real.exp (v*τ)*C₀*(N:ℝ) := by
    have h := tiltLogMoment_le_of_variance μ W F hW hF (div_nonneg hv hβ.le)
      (mul_nonneg hτ hβ.le) hvar
    rw [hcT] at h
    calc
      _ ≤ τ*β*Real.exp (v*τ)*expectation μ W F := h
      _ ≤ τ*β*Real.exp (v*τ)*(C₀*(N:ℝ)/β) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by field_simp
  apply (source_tail_le μ W F hW (mul_nonneg hτ hβ.le) hm).trans
  apply Real.exp_le_exp.mpr
  have hthreshold := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hτ (Nat.cast_nonneg N : (0:ℝ)≤N))
  have he : τ*β*(p^2*(N:ℝ)/β)=τ*p^2*(N:ℝ) := by field_simp
  rw [he]
  nlinarith only [hthreshold]

/-- The thermal-source theorem applies to the actual coarse curvature
pattern whenever its continuous mark, mean and tilted variances are
identified under the same generated law. The last two estimates are
explicit premises rather than conclusions about Wilson evolution. -/
theorem coherent_pattern_tail_le {n : ℕ} (S : Finset (Plaquette 4 n))
    (W F : C(X,ℝ)) (hW : ∀x,0<W x) (U : X → Field (doubleIndex n))
    (hF : ∀x,F x=coherentSource S (U x))
    {β τ v C₀ p : ℝ} (hβ : 0<β) (hτ : 0≤τ) (hv : 0≤v) (hp : 0≤p)
    (hmean : expectation μ W F≤C₀*(S.card:ℝ)/β)
    (hthreshold : 2*Real.exp (v*τ)*C₀≤p^2)
    (hvar : ∀s∈Set.Icc 0 (τ*β),covariance μ (tiltWeight W F s) F F≤
      (v/β)*expectation μ (tiltWeight W F s) F) :
    (normalizedLaw μ W).real {x | ∀q∈S,p/Real.sqrt β≤coherentChord (U x) q}≤
      Real.exp (-τ*p^2*(S.card:ℝ)/2) := by
  let P:=normalizedLaw μ W
  let : IsProbabilityMeasure P:=isProbabilityMeasure_normalizedLaw μ W hW
  have hsub : {x | ∀q∈S,p/Real.sqrt β≤coherentChord (U x) q}⊆
      {x | p^2*(S.card:ℝ)/β≤F x} := by
    intro x hx
    change p^2*(S.card:ℝ)/β≤F x
    rw [hF x]
    have h := sum_le_sum (s:=S) (fun q hq=>(sq_le_sq₀
      (div_nonneg hp (Real.sqrt_nonneg β)) (coherentChord_nonneg (U x) q)).mpr (hx q hq))
    rw [sum_const,nsmul_eq_mul,div_pow,Real.sq_sqrt hβ.le] at h
    convert! h using 1
    ring
  exact (measureReal_mono (μ:=P) hsub).trans
    (thermal_source_tail_le μ W F hW (fun x=>by rw [hF]; exact coherentSource_nonneg S (U x))
      hβ hτ hv S.card hmean hthreshold hvar)

end WeightedTilt

end Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
