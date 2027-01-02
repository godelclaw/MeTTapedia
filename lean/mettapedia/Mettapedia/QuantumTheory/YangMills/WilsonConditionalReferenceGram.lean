/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCurlGram
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalParametrix

/-!
# Weighted coercivity of the conditional integer reference

Restriction to the physical 49 free-root directions and the exact soft
averaging Gram preserve the fine comparison. Coarse rate eta corresponds
to fine rate eta/2; the cell weight costs exp(eta/2) in each direction.
With `C_R = 2*exp(2*rho)*C_G`, the conditional Gram differs from the full
conditional principal by at most `C_R*theta` in the root weighted norm.

Let `L = inverseProductConstant + 343*inverseBudget*C_R`. On
`theta <= 1/(2*(1+L))`, the norm lower bound is
`rootWeightedNorm f <= 686*inverseBudget*rootWeightedNorm(H f)`.
The permitted rates satisfy `0 <= eta <= min(2*rho, filterRate)`.
The bilinear form is symmetric and nonnegative at every background.
The constants precede volume and Gaussian elimination depth. This
reference statement does not bound the actual nonlinear signed Hessian,
its score variance, or the normalized large-field interfaces.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open scoped Quaternion
open WilsonMaxwellBlock WilsonFlatKineticComparison
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior
open WilsonBlockGauge MaxwellAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedCartanJets

lemma referenceLift_regular {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ) (hθ : 0≤θ)
    (hreg : Regular U θ) : Regular (referenceLift U) θ := by
  apply regular_of_plaquettes _ θ hθ
  intro p
  apply WilsonConditionalKinetic.fine_reference_chord U hθ _ p
  intro q
  rw [←SU2WilsonAveragedDissipation.faceAlong_eq_holonomy]
  exact hreg q.1 q.2.1.1 q.2.1.2

lemma cell_distance_error {n : ℕ} (x o : Site 4 n) (ε : Fin 4→Fin 2) (μ : Fin 4) :
    |dist ((cellPoint x ε,μ) : Link 4 (doubleIndex n)) (doubleSite o,(0:Fin 4))-
      2*dist (x,μ) (o,(0:Fin 4))|≤1 := by
  have hc := SU2WilsonAveragedStability.cellPoint_base_dist_le x ε μ μ
  have hs : dist ((doubleSite x,μ) : Link 4 (doubleIndex n)) (doubleSite o,(0:Fin 4))=
      2*dist (x,μ) (o,(0:Fin 4)) := by
    simpa only [blockEdge_zero] using dist_blockEdge_zero (x,μ) (o,(0:Fin 4))
  have h1 := dist_triangle ((cellPoint x ε,μ) : Link 4 (doubleIndex n)) (doubleSite x,μ) (doubleSite o,(0:Fin 4))
  have h2 := dist_triangle ((doubleSite x,μ) : Link 4 (doubleIndex n)) (cellPoint x ε,μ) (doubleSite o,(0:Fin 4))
  rw [dist_comm (doubleSite x,μ) (cellPoint x ε,μ)] at h2
  rw [hs] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma root_distance_error {n : ℕ} (i : RootIndex n) (o : Site 4 n) :
    |dist (freeEdge n i) (doubleSite o,(0:Fin 4))-
      2*dist (rootOrigin n i) (o,(0:Fin 4))|≤1 := by
  obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
  rw [freeEdge_rootCell,rootOrigin_rootCell]
  exact cell_distance_error x o e.val.1 e.val.2

lemma root_weight_le_fine {n : ℕ} (η : ℝ) (hη : 0≤η) (o : Site 4 n) (i : RootIndex n) :
    Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4)))≤
      Real.exp (η/2)*Real.exp ((η/2)*dist (freeEdge n i) (doubleSite o,(0:Fin 4))) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (root_distance_error i o)).1
  nlinarith [mul_le_mul_of_nonneg_left h hη]

lemma fine_weight_le_root {n : ℕ} (η : ℝ) (hη : 0≤η) (o : Site 4 n) (i : RootIndex n) :
    Real.exp ((η/2)*dist (freeEdge n i) (doubleSite o,(0:Fin 4)))≤
      Real.exp (η/2)*Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (root_distance_error i o)).2
  nlinarith [mul_le_mul_of_nonneg_left h hη]

def linkWeightedNorm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) : ℝ :=
  ‖WithLp.toLp 2 (fun e=>Real.exp (η*dist e (o,(0:Fin 4))) • f e)‖

lemma linkWeightedNorm_sq {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) :
    linkWeightedNorm η o f^2=
      ∑e : Link 4 n,(Real.exp (η*dist e (o,(0:Fin 4))))^2*‖f e‖^2 := by
  rw [linkWeightedNorm,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro e _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]

lemma linkWeightedNorm_nonneg {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) :
    0≤linkWeightedNorm η o f := norm_nonneg _

lemma rootWeightedNorm_fine_sq {n : ℕ} (η : ℝ) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o f^2=
      ∑i : RootIndex n,(Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))))^2*‖f i‖^2 := by
  rw [rootWeightedNorm,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]

lemma restrict_weightedNorm {n : ℕ} (η : ℝ) (hη : 0≤η) (o : Site 4 n)
    (g : Link 4 (doubleIndex n)→ℍ[ℝ]) :
    rootWeightedNorm η o (fun i=>g (freeEdge n i))≤
      Real.exp (η/2)*linkWeightedNorm (η/2) (doubleSite o) g := by
  have hs : rootWeightedNorm η o (fun i=>g (freeEdge n i))^2≤
      (Real.exp (η/2)*linkWeightedNorm (η/2) (doubleSite o) g)^2 := by
    rw [mul_pow,rootWeightedNorm_fine_sq,linkWeightedNorm_sq,mul_sum]
    apply sum_le_sum_of_injOn (freeEdge n) (freeEdge_injective n).injOn (subset_univ _)
    · intro i _
      have h := mul_le_mul_of_nonneg_right
        (sq_le_sq₀ (Real.exp_pos _).le (by positivity) |>.mpr (root_weight_le_fine η hη o i))
        (sq_nonneg ‖g (freeEdge n i)‖)
      simpa only [mul_pow,mul_assoc] using h
    · intro e _ _
      positivity
  have hR : 0≤Real.exp (η/2)*linkWeightedNorm (η/2) (doubleSite o) g :=
    mul_nonneg (Real.exp_pos _).le (linkWeightedNorm_nonneg _ _ _)
  nlinarith only [hs,rootWeightedNorm_nonneg η o (fun i=>g (freeEdge n i)),hR]

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open scoped Quaternion
open WilsonMaxwellBlock WilsonFlatKineticComparison
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior
open WilsonBlockGauge MaxwellAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedCartanJets

lemma linkWeightedNorm_channel_sq {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) :
    linkWeightedNorm η o f^2=∑μ : Fin 4,weightedNorm η o (fun x=>f (x,μ))^2 := by
  rw [linkWeightedNorm_sq,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro μ _
  simp only [weightedNorm,countingNorm_sq,WilsonCovariantEnergy.energy,spatialWeight,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
  rfl

lemma linkWeightedNorm_le_channelNorm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) :
    linkWeightedNorm η o f≤channelNorm η o (fun μ x=>f (x,μ)) := by
  have h := sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun μ : Fin 4=>weightedNorm η o (fun x=>f (x,μ)))
    (fun μ _=>weightedNorm_nonneg _ _ _)
  rw [←linkWeightedNorm_channel_sq] at h
  have hn : 0≤channelNorm η o (fun μ x=>f (x,μ)) := sum_nonneg (fun _ _=>weightedNorm_nonneg _ _ _)
  change linkWeightedNorm η o f^2≤(channelNorm η o (fun μ x=>f (x,μ)))^2 at h
  nlinarith only [h,hn,linkWeightedNorm_nonneg η o f]

lemma channelNorm_le_linkWeightedNorm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : Link 4 n→ℍ[ℝ]) :
    channelNorm η o (fun μ x=>f (x,μ))≤2*linkWeightedNorm η o f := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun μ : Fin 4=>(1:ℝ))
    (fun μ : Fin 4=>weightedNorm η o (fun x=>f (x,μ)))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [←linkWeightedNorm_channel_sq] at h
  have hn : 0≤channelNorm η o (fun μ x=>f (x,μ)) := sum_nonneg (fun _ _=>weightedNorm_nonneg _ _ _)
  change (channelNorm η o (fun μ x=>f (x,μ)))^2≤4*linkWeightedNorm η o f^2 at h
  nlinarith only [h,hn,linkWeightedNorm_nonneg η o f]

lemma extend_weightedNorm {n : ℕ} (η : ℝ) (hη : 0≤η) (o : Site 4 n)
    (f : RootIndex n→ℍ[ℝ]) :
    linkWeightedNorm (η/2) (doubleSite o) (extendFree n f)≤Real.exp (η/2)*rootWeightedNorm η o f := by
  have he : (∑i : RootIndex n,Real.exp ((η/2)*dist (freeEdge n i) (doubleSite o,(0:Fin 4)))^2*‖f i‖^2)=
      ∑e : Link 4 (doubleIndex n),Real.exp ((η/2)*dist e (doubleSite o,(0:Fin 4)))^2*‖extendFree n f e‖^2 := by
    apply Fintype.sum_of_injective (freeEdge n) (freeEdge_injective n)
    · intro e he
      have ht : IsTree e := by
        by_contra ht
        exact he (freeEdge_surjective n e ht)
      rw [extendFree_tree n f e ht,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    · intro i
      rw [extendFree_freeEdge]
  have hs : linkWeightedNorm (η/2) (doubleSite o) (extendFree n f)^2≤
      (Real.exp (η/2)*rootWeightedNorm η o f)^2 := by
    rw [linkWeightedNorm_sq,←he,mul_pow,rootWeightedNorm_fine_sq,mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right
      (sq_le_sq₀ (Real.exp_pos _).le (by positivity) |>.mpr (fine_weight_le_root η hη o i))
      (sq_nonneg ‖f i‖)
    simpa only [mul_pow,mul_assoc] using h
  have hR : 0≤Real.exp (η/2)*rootWeightedNorm η o f :=
    mul_nonneg (Real.exp_pos _).le (rootWeightedNorm_nonneg _ _ _)
  nlinarith only [hs,hR,linkWeightedNorm_nonneg (η/2) (doubleSite o) (extendFree n f)]

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open scoped Quaternion
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior
open WilsonBlockGauge MaxwellAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedCartanJets WilsonConditionalInverse WilsonCurlGram WilsonReferenceIntegerPaths

def conditionalGram {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ]) : RootIndex n→ℍ[ℝ] :=
  (fun i=>positiveFine j (referenceLift U) (fun μ x=>extendFree n f (x,μ)) (freeEdge n i).2 (freeEdge n i).1)+
    (4:ℝ) • (rootChannelEquiv n).symm (softAdjoint U (softBlock U f))

def referenceGramBudget : ℝ :=2*Real.exp (2*(factorDecayRate/16))*fullGramBudget

lemma referenceGramBudget_pos : 0<referenceGramBudget := by
  unfold referenceGramBudget
  positivity [fullGramBudget_pos]

lemma conditionalGram_principal_error {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤2*(factorDecayRate/16)) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (conditionalGram j U f-rootFilter U (realSymbolCoefficient j) f)≤
      referenceGramBudget*θ*rootWeightedNorm η o f := by
  let a : ChannelField (Fin 4) (doubleIndex n) :=fun μ x=>extendFree n f (x,μ)
  let g : Link 4 (doubleIndex n)→ℍ[ℝ] :=fun e=>
    (positiveFine j (referenceLift U) a-
      rectFilter (referenceLift U) (fun μ ν k=>(precisionCoefficient j μ ν k).re) a) e.2 e.1
  have he : conditionalGram j U f-rootFilter U (realSymbolCoefficient j) f=
      fun i=>g (freeEdge n i) := by
    rw [conditionalFilter_split]
    funext i
    simp only [conditionalGram,g,a,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,linkFilter,rectFilter,Finset.sum_apply]
    abel
  rw [he]
  have hr := restrict_weightedNorm η hη o g
  have hl := linkWeightedNorm_le_channelNorm (η/2) (doubleSite o) g
  have hc := positiveFine_precision_error j (referenceLift U) θ hθ (referenceLift_regular U θ hθ hreg)
    (η/2) (by positivity) (by linarith) (doubleSite o) a
  have ha := channelNorm_le_linkWeightedNorm (η/2) (doubleSite o) (extendFree n f)
  have hx := extend_weightedNorm η hη o f
  have hL : channelNorm (η/2) (doubleSite o) (fun μ x=>g (x,μ))≤
      fullGramBudget*θ*(2*(Real.exp (η/2)*rootWeightedNorm η o f)) :=
    hc.trans (mul_le_mul_of_nonneg_left
      (ha.trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
      (by positivity [fullGramBudget_pos]))
  have hh := hr.trans (mul_le_mul_of_nonneg_left (hl.trans hL) (Real.exp_pos _).le)
  have heη : Real.exp (η/2)*Real.exp (η/2)≤Real.exp (2*(factorDecayRate/16)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hb := mul_le_mul_of_nonneg_right heη
    (show 0≤2*fullGramBudget*θ*rootWeightedNorm η o f by
      positivity [fullGramBudget_pos,rootWeightedNorm_nonneg η o f])
  apply hh.trans
  unfold referenceGramBudget
  convert hb using 1 <;> ring

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open scoped Quaternion
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior
open WilsonBlockGauge MaxwellAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedCartanJets WilsonConditionalInverse WilsonCurlGram WilsonReferenceIntegerPaths

def conditionalGramLoss : ℝ :=inverseProductConstant+343*inverseBudget*referenceGramBudget

lemma conditionalGramLoss_nonneg : 0≤conditionalGramLoss := by
  unfold conditionalGramLoss
  positivity [inverseProductConstant_nonneg,inverseBudget_pos,referenceGramBudget_pos]

lemma conditionalGram_coercivity {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηg : η≤2*(factorDecayRate/16)) (hηi : η≤filterRate)
    (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    (1-conditionalGramLoss*θ)*rootWeightedNorm η o f≤
      343*inverseBudget*rootWeightedNorm η o (conditionalGram j U f) := by
  have hp := conditional_filter_coercivity U θ hθ hreg j η hη hηi o f
  have he := conditionalGram_principal_error j U θ hθ hreg η hη hηg o f
  have ht := rootWeightedNorm_sub_le η o (conditionalGram j U f)
    (conditionalGram j U f-rootFilter U (realSymbolCoefficient j) f)
  rw [show conditionalGram j U f-(conditionalGram j U f-rootFilter U (realSymbolCoefficient j) f)=
    rootFilter U (realSymbolCoefficient j) f by abel] at ht
  have ha := hp.trans (mul_le_mul_of_nonneg_left (ht.trans (add_le_add (le_refl _) he))
    (by positivity [inverseBudget_pos]))
  unfold conditionalGramLoss
  nlinarith only [ha]

def conditionalGramWindow : ℝ :=1/(2*(1+conditionalGramLoss))

lemma conditionalGramWindow_pos : 0<conditionalGramWindow := by
  unfold conditionalGramWindow
  positivity [conditionalGramLoss_nonneg]

lemma conditionalGramWindow_half {θ : ℝ} (hθ : θ≤conditionalGramWindow) :
    conditionalGramLoss*θ≤1/2 := by
  have hh := mul_le_mul_of_nonneg_left hθ conditionalGramLoss_nonneg
  apply hh.trans
  unfold conditionalGramWindow
  have hp : 0<2*(1+conditionalGramLoss) := by positivity [conditionalGramLoss_nonneg]
  rw [←mul_div_assoc,mul_one]
  apply (div_le_iff₀ hp).mpr
  linarith

lemma conditionalGram_half_bound {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (η : ℝ) (hη : 0≤η) (hηg : η≤2*(factorDecayRate/16)) (hηi : η≤filterRate)
    (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o f≤686*inverseBudget*rootWeightedNorm η o (conditionalGram j U f) := by
  have hc := conditionalGram_coercivity j U θ hθ hreg η hη hηg hηi o f
  have hw := conditionalGramWindow_half hθupper
  have hh := mul_le_mul_of_nonneg_right hw (rootWeightedNorm_nonneg η o f)
  nlinarith only [hc,hh]

lemma conditionalGram_kernel_zero {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (f : RootIndex n→ℍ[ℝ]) (hf : conditionalGram j U f=0) : f=0 := by
  have h := conditionalGram_half_bound j U θ hθ hreg hθupper 0 le_rfl
    (by positivity [factorDecayRate_pos]) filterRate_pos.le 0 f
  rw [hf] at h
  have hz : rootWeightedNorm (n:=n) 0 0 (0 : RootIndex n→ℍ[ℝ])=0 :=
    (rootWeightedNorm_eq_zero_iff 0 0 0).mpr rfl
  rw [hz,mul_zero] at h
  exact (rootWeightedNorm_eq_zero_iff 0 0 f).mp (le_antisymm h (rootWeightedNorm_nonneg _ _ _))

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open scoped Quaternion
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior
open WilsonBlockGauge MaxwellAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRooted SU2WilsonAveragedAlias SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedCartanJets WilsonConditionalInverse WilsonCurlGram WilsonReferenceIntegerPaths

lemma root_pairing_restrict {n : ℕ} (f : RootIndex n→ℍ[ℝ]) (g : Link 4 (doubleIndex n)→ℍ[ℝ]) :
    (∑i : RootIndex n,inner ℝ (f i) (g (freeEdge n i)))=
      ∑e : Link 4 (doubleIndex n),inner ℝ (extendFree n f e) (g e) := by
  apply Fintype.sum_of_injective (freeEdge n) (freeEdge_injective n)
  · intro e he
    have ht : IsTree e := by
      by_contra ht
      exact he (freeEdge_surjective n e ht)
    rw [extendFree_tree n f e ht,inner_zero_left]
  · intro i
    rw [extendFree_freeEdge]

lemma root_pairing_channels {n : ℕ} (f g : RootIndex n→ℍ[ℝ]) :
    (∑i : RootIndex n,inner ℝ (f i) (g i))=
      ∑e,pairing (rootChannelEquiv n f e) (rootChannelEquiv n g e) := by
  rw [←Equiv.sum_comp (rootCellEquiv n).symm,Fintype.sum_prod_type,sum_comm]
  simp only [pairing,rootChannelEquiv_apply]

lemma conditionalGram_pairing {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f g : RootIndex n→ℍ[ℝ]) :
    (∑i,inner ℝ (f i) (conditionalGram j U g i))=
      (∑μ : Fin 4,pairing (fun x=>extendFree n f (x,μ))
        (positiveFine j (referenceLift U) (fun μ x=>extendFree n g (x,μ)) μ))+
      4*∑μ : Fin 4,pairing (softBlock U f μ) (softBlock U g μ) := by
  simp only [conditionalGram,Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,
    sum_add_distrib,←mul_sum]
  congr 1
  · rw [root_pairing_restrict f (fun e=>positiveFine j (referenceLift U)
      (fun μ x=>extendFree n g (x,μ)) e.2 e.1),Fintype.sum_prod_type,sum_comm]
    rfl
  · rw [root_pairing_channels]
    simp only [LinearEquiv.apply_symm_apply]
    exact congrArg (fun x : ℝ=>4*x) (softBlock_adjoint U f (softBlock U g)).symm

lemma conditionalGram_symmetric {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f g : RootIndex n→ℍ[ℝ]) :
    (∑i,inner ℝ (f i) (conditionalGram j U g i))=
      ∑i,inner ℝ (g i) (conditionalGram j U f i) := by
  rw [conditionalGram_pairing,conditionalGram_pairing,positiveFine_pairing,positiveFine_pairing]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · apply sum_congr rfl
    intro p _
    rw [pairing_comm (curl (referenceLift U) (fun μ x=>extendFree n f (x,μ)) p),
      pairing_comm (integerFilter _ _ (curl (referenceLift U) (fun μ x=>extendFree n f (x,μ)) p))]
  · refine congrArg (fun x : ℝ => 4 * x) ?_
    apply sum_congr rfl
    intro μ _
    exact pairing_comm _ _

lemma conditionalGram_nonneg {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : RootIndex n→ℍ[ℝ]) :
    0≤∑i,inner ℝ (f i) (conditionalGram j U f i) := by
  rw [conditionalGram_pairing]
  apply add_nonneg (positiveFine_nonneg j (referenceLift U) _)
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro μ _
  rw [pairing_self]
  exact sum_nonneg (fun _ _=>sq_nonneg _)

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
