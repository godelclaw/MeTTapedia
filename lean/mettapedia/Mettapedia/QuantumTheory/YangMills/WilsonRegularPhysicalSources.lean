/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularThermalComparison

/-!
# Physical Wilson sources along regular reference interpolation

Complete the actual selected fine Wilson plaquette energy without
changing its full Taylor polynomial. On the half-cutoff chart the
completed source is exactly beta times that physical energy. The
normalized averaged kernel and Haar logarithmic density remain in the
primitive Hamiltonian.

For every existing remainder profile in [-1,1], subtracting a physical
source in the fixed interval [0,sourceRate] leaves counting gap
beta*centerGap/4 and spatially weighted gap beta*centerGap/8. The full
first jet and the thermally bounded frozen exterior locate every
constrained sourced minimum, including boundary minima. All local even
moments and actual physical-score variances have volume-independent
constants, chosen before regions, source sets and retained backgrounds.

The reference remains on its specified product chart. No zero-mean,
interior-minimum or flat-retained substitution is used. Arbitrary bad
exteriors, later generated priors and full-Haar reconstruction require
separate estimates. Normalized source comparison is proved in
WilsonRegularPhysicalComparison.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave CompactGibbsPolynomialMoments
open Mettapedia.Analysis.QuadraticCompletion
open _root_.ProbabilityTheory

def factors {n : ℕ} (T : Finset (Plaquette 4 (doubleIndex n))) : Finset (Index n) :=
  T.image (fun q=>Sum.inl (Sum.inl q))

lemma sum_factors {n : ℕ} (T : Finset (Plaquette 4 (doubleIndex n))) (F : Index n→ℝ) :
    (∑f∈factors T,F f)=∑q∈T,F (.inl (.inl q)) := by
  unfold factors
  exact sum_image (fun a _ b _ h=>Sum.inl.inj (Sum.inl.inj h))

def completedSource (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : Tangent R.n) : ℝ :=
  ∑f∈factors T,completedTerm R.n R.β R.α R.cutoff R.retained f B

lemma completedSource_smooth (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    ContDiff ℝ 4 (completedSource R T) :=
  ContDiff.sum (fun f _=>completedTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f)

lemma completedSource_agrees (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : Tangent R.n) (hB : ‖B‖≤R.cutoff/2) :
    completedSource R T B=R.β*WilsonConditionalSources.selectedEnergy R.n R.retained T B := by
  unfold completedSource
  rw [sum_factors]
  unfold WilsonConditionalSources.selectedEnergy
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  change completed (localTerm R.n R.β R.α R.retained (.inl (.inl q)))
    (productCutoff R.cutoff) (restriction R.n (.inl (.inl q)) B)=_
  rw [completed_agrees _ _ (productCutoff_one R.cutoff_pos _
    ((restriction_norm R.n (.inl (.inl q)) B).trans hB)),localTerm_agrees]
  change R.β*SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark R.n 0 R.retained q (fun i=>expChart (B i))=_
  rw [SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark_expChart]

lemma completedSource_germ (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    completedSource R T=ᶠ[𝓝 0] fun B=>R.β*WilsonConditionalSources.selectedEnergy R.n R.retained T B := by
  filter_upwards [Metric.ball_mem_nhds (0:Tangent R.n) (half_pos R.cutoff_pos)] with B hB
  exact completedSource_agrees R T B (le_of_lt (by simpa using hB))

lemma completedSource_first (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (A : Tangent R.n) :
    fderiv ℝ (completedSource R T) 0 A=
      R.β*fderiv ℝ (WilsonConditionalSources.selectedEnergy R.n R.retained T) 0 A := by
  rw [(completedSource_germ R T).fderiv_eq,
    fderiv_const_mul ((WilsonConditionalSources.contDiff_selectedEnergy R.n R.retained T).differentiable
      (by norm_num) 0) R.β]
  simp

lemma completedSource_hessian_zero (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (completedSource R T)) 0 A A=
      R.β*fderiv ℝ (fderiv ℝ (WilsonConditionalSources.selectedEnergy R.n R.retained T)) 0 A A := by
  have h:=congrArg (fun M : (Tangent R.n) [×2]→L[ℝ] ℝ=>M ![A,A])
    ((completedSource_germ R T).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rw [h,hessian_const_mul _ _
    ((WilsonConditionalSources.contDiff_selectedEnergy R.n R.retained T).of_le (by norm_num))]

lemma completedSource_hessian_error (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : Tangent R.n) :
    |fderiv ℝ (fderiv ℝ (completedSource R T)) B A A-
      fderiv ℝ (fderiv ℝ (completedSource R T)) 0 A A|≤
      R.β*completionBudget*R.cutoff*mass A := by
  have hs (f : Index R.n) := completedTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f
  have he (X : Tangent R.n) : fderiv ℝ (fderiv ℝ (completedSource R T)) X A A=
      ∑f∈factors T,fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) X A A := by
    have h:=congrArg (fun M : (Tangent R.n) [×2]→L[ℝ] ℝ=>M ![A,A])
      (iteratedFDeriv_fun_sum_apply (x:=X) (fun f (_ : f∈factors T)=>
        (hs f).contDiffAt.of_le (by norm_num : (2:ℕ∞ω)≤4)))
    change fderiv ℝ (fderiv ℝ (fun z=>∑f∈factors T,completedTerm R.n R.β R.α R.cutoff R.retained f z)) X A A=_
    simpa only [_root_.sum_apply,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using h
  rw [he,he,←sum_sub_distrib]
  calc
    _≤∑f∈factors T,|fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) B A A-
        fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A|:=abs_sum_le_sum_abs _ _
    _≤∑f∈factors T,R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2*
        (∑i∈support R.n f,‖A i‖^2):=sum_le_sum (fun f _=>
      completedTerm_hessian_error R.n R.coupling (by linarith [R.width_lower]) R.width_upper
        R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f B A)
    _≤∑f : Index R.n,R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2*
        (∑i∈support R.n f,‖A i‖^2):=sum_le_univ_sum_of_nonneg (fun f=>by
          positivity [R.coupling,localThirdBudget_pos,R.cutoff_pos])
    _≤_:=by
      rw [←mul_sum]
      have h:=mul_le_mul_of_nonneg_left (support_sum R.n (fun i=>‖A i‖^2) (fun _=>sq_nonneg _))
        (show 0≤R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2 by
          positivity [R.coupling,localThirdBudget_pos,R.cutoff_pos])
      convert! h using 1
      unfold completionBudget mass
      ring

def sourceBudget : ℝ := 9648+centerGap/2
lemma sourceBudget_pos : 0<sourceBudget := by unfold sourceBudget;positivity [centerGap_pos]

lemma completedSource_hessian_bound (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : Tangent R.n) :
    |fderiv ℝ (fderiv ℝ (completedSource R T)) B A A|≤R.β*sourceBudget*mass A := by
  have he:=completedSource_hessian_error R T B A
  have hz:=WilsonConditionalSources.selectedEnergy_hessian_bound R.n R.retained T 0 A (by simp)
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hz':=mul_le_mul_of_nonneg_left hz hβ
  rw [←abs_of_nonneg hβ,←abs_mul,←completedSource_hessian_zero R T A] at hz'
  rw [abs_of_nonneg hβ] at hz'
  have hc : completionBudget*R.cutoff≤centerGap/2 := by
    have h:=(le_div_iff₀ (mul_pos (by norm_num) completionBudget_pos)).mp
      (R.cutoff_le.trans (min_le_right (1/132:ℝ) (centerGap/(2*completionBudget))))
    linarith only [h]
  have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hβ)
    (show 0≤mass A from sum_nonneg (fun _ _=>sq_nonneg _))
  have ha:=abs_add_le (fderiv ℝ (fderiv ℝ (completedSource R T)) B A A-
    fderiv ℝ (fderiv ℝ (completedSource R T)) 0 A A)
    (fderiv ℝ (fderiv ℝ (completedSource R T)) 0 A A)
  rw [sub_add_cancel] at ha
  dsimp only [sourceBudget]
  nlinarith only [he,hz',hd,ha]

lemma completedSource_hessian_range (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : Tangent R.n) (i k : RootIndex R.n)
    (hd : 4<dist (origin R.n 0 i) (origin R.n 0 k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (completedSource R T)) B (Pi.single i u) (Pi.single k v)=0 := by
  have hs (f : Index R.n) := completedTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f
  have he:=congrArg (fun M : (Tangent R.n) [×2]→L[ℝ] ℝ=>M ![Pi.single i u,Pi.single k v])
    (iteratedFDeriv_fun_sum_apply (x:=B) (fun f (_ : f∈factors T)=>
      (hs f).contDiffAt.of_le (by norm_num : (2:ℕ∞ω)≤4)))
  have hsum : fderiv ℝ (fderiv ℝ (completedSource R T)) B (Pi.single i u) (Pi.single k v)=
      ∑f∈factors T,fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) B
        (Pi.single i u) (Pi.single k v) := by
    change fderiv ℝ (fderiv ℝ (fun z=>∑f∈factors T,completedTerm R.n R.β R.α R.cutoff R.retained f z)) B (Pi.single i u) (Pi.single k v)=_
    simpa only [_root_.sum_apply,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using he
  rw [hsum]
  apply sum_eq_zero
  intro f _
  have hdep:=completedTerm_depends R.n R.β R.α R.cutoff R.retained f
  by_cases hi : i∈support R.n f
  · have hk : k∉support R.n f:=fun hk=>(not_le.mpr hd) (support_distance R.n f i k hi hk)
    exact hessian_single_eq_zero_of_dependsOn hdep hk v B (Pi.single i u)
      ((hs f).contDiffAt.of_le (by norm_num))
  · rw [((hs f).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]
    exact hessian_single_eq_zero_of_dependsOn hdep hi u B (Pi.single k v)
      ((hs f).contDiffAt.of_le (by norm_num))

def sourceMajorant (n : ℕ) (β : ℝ) (i k : RootIndex n) : ℝ :=
  if dist (origin n 0 i) (origin n 0 k)≤4 then 2*β*sourceBudget else 0
def sourceRow : ℝ := 2*sourceBudget*neighborBudget
lemma sourceRow_pos : 0<sourceRow := by unfold sourceRow;positivity [sourceBudget_pos,neighborBudget_pos]
lemma sourceMajorant_nonneg (n : ℕ) {β : ℝ} (hβ : 0≤β) (i k : RootIndex n) :
    0≤sourceMajorant n β i k := by unfold sourceMajorant;split_ifs <;> positivity [sourceBudget_pos]

lemma sourceMajorant_row (n : ℕ) {β : ℝ} (hβ : 0≤β) (i : RootIndex n) :
    (∑k,sourceMajorant n β i k)≤β*sourceRow := by
  have he : (∑k,sourceMajorant n β i k)=(2*β*sourceBudget)*
      ∑k : RootIndex n,if dist (origin n 0 i) (origin n 0 k)≤4 then (1:ℝ) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [sourceMajorant]
    split_ifs <;> ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (neighbor_sum_le n i)
    (by positivity [sourceBudget_pos] : 0≤2*β*sourceBudget)).trans_eq (by unfold sourceRow;ring)

lemma sourceMajorant_column (n : ℕ) {β : ℝ} (hβ : 0≤β) (k : RootIndex n) :
    (∑i,sourceMajorant n β i k)≤β*sourceRow := by
  simpa only [sourceMajorant,dist_comm] using sourceMajorant_row n hβ k

lemma completedSource_hessian_entry (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : Tangent R.n) (i k : RootIndex R.n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (completedSource R T)) B (Pi.single i u) (Pi.single k v)|≤
      sourceMajorant R.n R.β i k*‖u‖*‖v‖ := by
  by_cases hd : dist (origin R.n 0 i) (origin R.n 0 k)≤4
  · have hh:=bilinear_single_bound (fderiv ℝ (fderiv ℝ (completedSource R T)) B)
      (by positivity [R.coupling,sourceBudget_pos] : 0≤R.β*sourceBudget)
      (fun A C=>((completedSource_smooth R T).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq A C)
      (fun A=>completedSource_hessian_bound R T B A) i k u v
    simpa only [sourceMajorant,ite_eq_left hd,mul_assoc,mul_left_comm,mul_comm] using hh
  · rw [sourceMajorant,ite_eq_right hd,completedSource_hessian_range R T B i k (lt_of_not_ge hd) u v]
    simp

def weightedSourceBudget : ℝ := sourceBudget+(8*WilsonRegularThermalComparison.rate)*sourceRow
lemma weightedSourceBudget_pos : 0<weightedSourceBudget := by
  unfold weightedSourceBudget
  positivity [sourceBudget_pos,WilsonRegularThermalComparison.rate_pos,sourceRow_pos]
def sourceRate : ℝ := min (1/2) (centerGap/(8*weightedSourceBudget))
lemma sourceRate_pos : 0<sourceRate := by
  unfold sourceRate
  positivity [centerGap_pos,weightedSourceBudget_pos]
lemma sourceRate_le_half : sourceRate≤1/2:=min_le_left _ _
lemma sourceRate_budget : sourceRate*weightedSourceBudget≤centerGap/8 := by
  have h:=(le_div_iff₀ (by positivity [weightedSourceBudget_pos] : 0<8*weightedSourceBudget)).mp
    (min_le_right (1/2:ℝ) (centerGap/(8*weightedSourceBudget)))
  change sourceRate*(8*weightedSourceBudget)≤centerGap at h
  linarith only [h]

lemma completedSource_weighted_hessian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : Tangent R.n) (o : RootIndex R.n) :
    |fderiv ℝ (fderiv ℝ (completedSource R T)) B A
      (scale (fun i=>(WilsonRegularThermalComparison.weights R.n o i)^2) A)|≤
      R.β*weightedSourceBudget*mass (scale (WilsonRegularThermalComparison.weights R.n o) A) := by
  let s:=WilsonRegularThermalComparison.weights R.n o
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have ho (i k : RootIndex R.n) (hi : sourceMajorant R.n R.β i k≠0) :
      |s i-s k|≤(8*WilsonRegularThermalComparison.rate)*s k := by
    have hd : dist (origin R.n 0 i) (origin R.n 0 k)≤4:=by
      by_contra hd
      exact hi (ite_eq_right hd)
    have hh:=localWeight_oscillation WilsonRegularThermalComparison.rate_pos.le
      (by linarith only [WilsonRegularThermalComparison.rate_le] : WilsonRegularThermalComparison.rate*4≤1)
      (origin R.n 0 o) (origin R.n 0 i) (origin R.n 0 k) hd
    simpa only [s,WilsonRegularThermalComparison.weights,
      show 2*WilsonRegularThermalComparison.rate*4=8*WilsonRegularThermalComparison.rate by ring] using hh
  let D:=fderiv ℝ (fderiv ℝ (completedSource R T)) B
  have hh:=bilinear_localization_error D (sourceMajorant R.n R.β) s A
    (sourceMajorant_nonneg R.n hβ) (fun i=>(localWeight_pos _ _ _).le)
    (by positivity [WilsonRegularThermalComparison.rate_pos] : 0≤8*WilsonRegularThermalComparison.rate)
    (sourceMajorant_row R.n hβ) (sourceMajorant_column R.n hβ)
    (fun i k=>completedSource_hessian_entry R T B i k (A i) (A k)) ho
  have hc:=((completedSource_smooth R T).contDiffAt (x:=B) |>.isSymmSndFDerivAt (by norm_num)).eq A
    (scale (fun i=>(s i)^2) A)
  rw [hc]
  have ha:=abs_add_le (D (scale (fun i=>(s i)^2) A) A-D (scale s A) (scale s A))
    (D (scale s A) (scale s A))
  rw [sub_add_cancel] at ha
  have hd:=completedSource_hessian_bound R T B (scale s A)
  dsimp only [D,weightedSourceBudget] at *
  nlinarith only [hh,hd,ha]


structure Profile (R : Chart) where
  base : WilsonRegularComparison.Profile R
  selected : Finset (Plaquette 4 (doubleIndex R.n))
  strength : ℝ
  nonneg : 0≤strength
  small : strength≤sourceRate

namespace Profile
variable {R : Chart} (P : Profile R)

def full (B : Tangent R.n) : ℝ :=
  fullHamiltonian R P.base.weights B-P.strength*completedSource R P.selected B

lemma full_smooth : ContDiff ℝ 4 P.full :=
  (fullHamiltonian_smooth R P.base.weights).sub
    (contDiff_const.mul (completedSource_smooth R P.selected))

lemma full_first (B A : Tangent R.n) :
    fderiv ℝ P.full B A=fderiv ℝ (fullHamiltonian R P.base.weights) B A-
      P.strength*fderiv ℝ (completedSource R P.selected) B A := by
  exact congrArg (fun L : Tangent R.n→L[ℝ] ℝ=>L A)
    (((fullHamiltonian_smooth R P.base.weights).differentiable (by norm_num) B).hasFDerivAt.sub
      (((completedSource_smooth R P.selected).differentiable (by norm_num) B).hasFDerivAt.const_mul P.strength)).fderiv

lemma full_hessian (B A C : Tangent R.n) :
    fderiv ℝ (fderiv ℝ P.full) B A C=
      fderiv ℝ (fderiv ℝ (fullHamiltonian R P.base.weights)) B A C-
      P.strength*fderiv ℝ (fderiv ℝ (completedSource R P.selected)) B A C := by
  have hH : ContDiffAt ℝ 2 (fullHamiltonian R P.base.weights) B:=
    (fullHamiltonian_smooth R P.base.weights).contDiffAt.of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 (completedSource R P.selected) B:=
    (completedSource_smooth R P.selected).contDiffAt.of_le (by norm_num)
  have hscale:=hF.const_smul P.strength
  have hh:=iteratedFDeriv_sub_apply hH hscale
  rw [iteratedFDeriv_const_smul_apply' (a:=P.strength) hF] at hh
  have he:=congrArg (fun L : (Tangent R.n) [×2]→L[ℝ] ℝ=>L ![A,C]) hh
  change fderiv ℝ (fderiv ℝ ((fullHamiltonian R P.base.weights)-
    (fun B=>P.strength • completedSource R P.selected B))) B A C=_
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

lemma strength_budget : P.strength*weightedSourceBudget≤centerGap/8 :=
  (mul_le_mul_of_nonneg_right P.small weightedSourceBudget_pos.le).trans sourceRate_budget

lemma strength_sourceBudget : P.strength*sourceBudget≤centerGap/8 := by
  apply (mul_le_mul_of_nonneg_left (show sourceBudget≤weightedSourceBudget from
    le_add_of_nonneg_right (by positivity [WilsonRegularThermalComparison.rate_pos,sourceRow_pos])) P.nonneg).trans
  exact P.strength_budget

lemma full_lower (B A : Tangent R.n) :
    (R.β*centerGap/4)*mass A≤fderiv ℝ (fderiv ℝ P.full) B A A := by
  rw [P.full_hessian]
  have h:=fullHamiltonian_lower R P.base.weights P.base.bounded B A
  have hs:=(abs_le.mp (completedSource_hessian_bound R P.selected B A)).2
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left hs P.nonneg
  have hb:=mul_le_mul_of_nonneg_right P.strength_sourceBudget (mul_nonneg hβ hm)
  have hp:=mul_nonneg (mul_nonneg hβ centerGap_pos.le) hm
  nlinarith only [h,hh,hb,hp]

lemma full_upper (B A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ P.full) B A A≤R.β*(upperBudget+sourceBudget)*mass A := by
  rw [P.full_hessian]
  have h:=fullHamiltonian_upper R P.base.weights P.base.bounded B A
  have hs:=(abs_le.mp (completedSource_hessian_bound R P.selected B A)).1
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left hs P.nonneg
  have ht : P.strength≤1:=P.small.trans (sourceRate_le_half.trans (by norm_num))
  have hb:=mul_le_mul_of_nonneg_right ht (by positivity [sourceBudget_pos] : 0≤R.β*sourceBudget*mass A)
  nlinarith only [h,hh,hb]

lemma full_weighted_hessian (B A : Tangent R.n) (o : RootIndex R.n) :
    (R.β*centerGap/8)*mass (scale (WilsonRegularThermalComparison.weights R.n o) A)≤
      fderiv ℝ (fderiv ℝ P.full) B A
        (scale (fun i=>(WilsonRegularThermalComparison.weights R.n o i)^2) A) := by
  rw [P.full_hessian]
  have h:=WilsonRegularThermalComparison.full_weighted_hessian R P.base.weights P.base.bounded B A o
  have hs:=(abs_le.mp (completedSource_weighted_hessian R P.selected B A o)).2
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hm : 0≤mass (scale (WilsonRegularThermalComparison.weights R.n o) A):=
    sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left hs P.nonneg
  have hb:=mul_le_mul_of_nonneg_right P.strength_budget (mul_nonneg hβ hm)
  nlinarith only [h,hh,hb]

def hamiltonian (B : R.region→Vector) : ℝ := P.full (freezeCoordinates R.region R.exterior B)
lemma smooth : ContDiff ℝ 4 P.hamiltonian :=
  P.full_smooth.comp (contDiff_freezeCoordinates R.region R.exterior)

lemma mixed_hessian (B A C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ P.hamiltonian) B A C=
      fderiv ℝ (fderiv ℝ P.full) (freezeCoordinates R.region R.exterior B)
        (insertCoordinates R.region A) (insertCoordinates R.region C) := by
  change fderiv ℝ (fderiv ℝ (fun y : R.region→Vector=>P.full
    (insertCoordinates R.region y+(fun i=>if i∈R.region then 0 else R.exterior i)))) B A C=_
  exact hessian_comp_affine_apply_on_open _ _ _ isOpen_univ
    (P.full_smooth.of_le (by norm_num)).contDiffOn B A C (mem_univ _)

lemma weighted_hessian (B A : R.region→Vector) (o : RootIndex R.n) :
    (R.β*centerGap/8)*mass (scale (fun i : R.region=>WilsonRegularThermalComparison.weights R.n o i.val) A)≤
      fderiv ℝ (fderiv ℝ P.hamiltonian) B A
        (scale (fun i : R.region=>(WilsonRegularThermalComparison.weights R.n o i.val)^2) A) := by
  rw [P.mixed_hessian,WilsonRegularThermalComparison.Profile.insert_scale (R:=R)
    (fun i=>(WilsonRegularThermalComparison.weights R.n o i)^2) A]
  have hh:=P.full_weighted_hessian (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) o
  rw [←WilsonRegularThermalComparison.Profile.insert_scale (R:=R) (WilsonRegularThermalComparison.weights R.n o) A] at hh
  simpa only [mass,sum_norm_sq_insertCoordinates] using hh

lemma lower (B A : R.region→Vector) :
    (R.β*centerGap/4)*(∑i,‖A i‖^2)≤fderiv ℝ (fderiv ℝ P.hamiltonian) B A A := by
  rw [P.mixed_hessian]
  simpa only [mass,sum_norm_sq_insertCoordinates] using
    P.full_lower (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)

lemma upper (B A : R.region→Vector) :
    fderiv ℝ (fderiv ℝ P.hamiltonian) B A A≤R.β*(upperBudget+sourceBudget)*(∑i,‖A i‖^2) := by
  rw [P.mixed_hessian]
  simpa only [mass,sum_norm_sq_insertCoordinates] using
    P.full_upper (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)

def law : Measure (R.region→Vector) :=
  (volume.restrict (Metric.ball 0 R.r)).tilted (fun B=>-P.hamiltonian B)
lemma probability : IsProbabilityMeasure P.law :=
  ball_tilted_probability P.hamiltonian R.radius_pos P.smooth.continuous.continuousOn

end Profile

open WilsonRegularThermalComparison (weights weightMass weightMass_pos weights_mass rate rate_pos rate_le)

def totalMajorant (n : ℕ) (β : ℝ) (i k : RootIndex n) : ℝ :=
  WilsonRegularThermalComparison.majorant n β i k+sourceMajorant n β i k
def totalRow : ℝ := WilsonRegularThermalComparison.rowConstant+sourceRow
def forceBudget : ℝ := 36+totalRow
lemma forceBudget_pos : 0<forceBudget := by
  unfold forceBudget totalRow
  positivity [WilsonRegularThermalComparison.rowConstant_pos,sourceRow_pos]

lemma totalMajorant_nonneg (n : ℕ) {β : ℝ} (hβ : 0≤β) (i k : RootIndex n) :
    0≤totalMajorant n β i k := add_nonneg
  (WilsonRegularThermalComparison.majorant_nonneg n hβ i k) (sourceMajorant_nonneg n hβ i k)

lemma totalMajorant_row (n : ℕ) {β : ℝ} (hβ : 0≤β) (i : RootIndex n) :
    (∑k,totalMajorant n β i k)≤β*totalRow := by
  simp only [totalMajorant,sum_add_distrib,totalRow,mul_add]
  exact add_le_add (WilsonRegularThermalComparison.majorant_row n hβ i) (sourceMajorant_row n hβ i)

lemma totalMajorant_column (n : ℕ) {β : ℝ} (hβ : 0≤β) (k : RootIndex n) :
    (∑i,totalMajorant n β i k)≤β*totalRow := by
  simp only [totalMajorant,sum_add_distrib,totalRow,mul_add]
  exact add_le_add (WilsonRegularThermalComparison.majorant_column n hβ k) (sourceMajorant_column n hβ k)

namespace Profile
variable {R : Chart} (P : Profile R)

lemma full_hessian_entry (B : Tangent R.n) (i k : RootIndex R.n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ P.full) B (Pi.single i u) (Pi.single k v)|≤
      totalMajorant R.n R.β i k*‖u‖*‖v‖ := by
  rw [P.full_hessian]
  have hH:=WilsonRegularThermalComparison.full_hessian_entry R P.base.weights P.base.bounded B i k u v
  have hF:=completedSource_hessian_entry R P.selected B i k u v
  have ht : P.strength≤1:=P.small.trans (sourceRate_le_half.trans (by norm_num))
  have hβ : 0≤R.β:=by linarith [R.coupling]
  calc
    _≤|fderiv ℝ (fderiv ℝ (fullHamiltonian R P.base.weights)) B (Pi.single i u) (Pi.single k v)|+
      |P.strength*fderiv ℝ (fderiv ℝ (completedSource R P.selected)) B (Pi.single i u) (Pi.single k v)|:=abs_sub _ _
    _≤WilsonRegularThermalComparison.majorant R.n R.β i k*‖u‖*‖v‖+
      sourceMajorant R.n R.β i k*‖u‖*‖v‖:=by
        apply add_le_add hH
        rw [abs_mul,abs_of_nonneg P.nonneg]
        exact (mul_le_mul_of_nonneg_left hF P.nonneg).trans
          (mul_le_of_le_one_left (by positivity [sourceMajorant_nonneg R.n hβ i k]) ht)
    _=_:=by unfold totalMajorant;ring

lemma full_origin_force (A : Tangent R.n) :
    |fderiv ℝ P.full 0 A|≤(36*R.β*(R.p/Real.sqrt R.β))*(∑i,‖A i‖) := by
  rw [P.full_first]
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hH:=WilsonRegularThermalComparison.full_origin_force R P.base.weights A
  have hF:=WilsonConditionalSources.selectedEnergy_force_bound R.n R.retained
    (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) R.curvature P.selected A
  have hC : |fderiv ℝ (completedSource R P.selected) 0 A|≤
      (18*R.β*(R.p/Real.sqrt R.β))*(∑i,‖A i‖) := by
    rw [completedSource_first,abs_mul,abs_of_nonneg hβ]
    convert! mul_le_mul_of_nonneg_left hF hβ using 1; ring
  have hR : 0≤(18*R.β*(R.p/Real.sqrt R.β))*(∑i,‖A i‖):=by
    positivity [R.thermal_nonneg]
  have ht : P.strength≤1:=P.small.trans (sourceRate_le_half.trans (by norm_num))
  have ha:=abs_sub (fderiv ℝ (fullHamiltonian R P.base.weights) 0 A)
    (P.strength*fderiv ℝ (completedSource R P.selected) 0 A)
  rw [abs_mul,abs_of_nonneg P.nonneg] at ha
  have hh:=(mul_le_mul_of_nonneg_left hC P.nonneg).trans (mul_le_of_le_one_left hR ht)
  linarith only [ha,hH,hh]

end Profile

namespace Profile
variable {R : Chart} (P : Profile R)
lemma full_hessian_force {R : Chart} (P : Profile R)
    {θ : ℝ} (hθ : 0≤θ) (B E : Tangent R.n) (hE : ∀i,‖E i‖≤θ)
    (i : RootIndex R.n) (u : Vector) :
    |fderiv ℝ (fderiv ℝ (P.full)) B E (Pi.single i u)|≤
      R.β*totalRow*θ*‖u‖ := by
  let D:=fderiv ℝ (fderiv ℝ (P.full)) B
  have he : D E (Pi.single i u)=∑k : RootIndex R.n,D (Pi.single k (E k)) (Pi.single i u) := by
    conv_lhs => rw [←Finset.univ_sum_single E]
    rw [map_sum]
    simp only [_root_.sum_apply]
  rw [he]
  calc
    _≤∑k : RootIndex R.n,|D (Pi.single k (E k)) (Pi.single i u)|:=abs_sum_le_sum_abs _ _
    _≤∑k : RootIndex R.n,totalMajorant R.n R.β k i*‖E k‖*‖u‖:=
      sum_le_sum (fun k _=>P.full_hessian_entry B k i (E k) u)
    _≤∑k : RootIndex R.n,totalMajorant R.n R.β k i*θ*‖u‖:=by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE k) (totalMajorant_nonneg R.n (by linarith [R.coupling]) k i)) (norm_nonneg u)
    _=((∑k : RootIndex R.n,totalMajorant R.n R.β k i)*θ)*‖u‖:=by rw [sum_mul,sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (totalMajorant_column R.n (by linarith [R.coupling]) i) hθ) (norm_nonneg u)

lemma full_force_at {R : Chart} (P : Profile R)
    (E : Tangent R.n) (hE : ∀i,‖E i‖≤R.p/Real.sqrt R.β)
    (i : RootIndex R.n) (u : Vector) :
    |fderiv ℝ (P.full) E (Pi.single i u)|≤
      (36+totalRow)*R.β*(R.p/Real.sqrt R.β)*‖u‖ := by
  let F:=P.full
  let f (t : ℝ):=fderiv ℝ F (t • E) (Pi.single i u)
  let df (t : ℝ):=fderiv ℝ (fderiv ℝ F) (t • E) E (Pi.single i u)
  have hF : ContDiff ℝ 2 F:=(P.full_smooth).of_le (by norm_num)
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have hh:=((hF.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) (t • E)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const E)
    simpa only [f,df,id_eq,one_smul,Function.comp_apply,ContinuousLinearMap.map_zero,add_zero] using hh.clm_apply (hasDerivAt_const t (Pi.single i u))
  have hb (t : ℝ) (_ht : t∈Ico (0:ℝ) 1) : ‖df t‖≤R.β*totalRow*(R.p/Real.sqrt R.β)*‖u‖:=by
    rw [Real.norm_eq_abs]
    exact P.full_hessian_force (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) (t • E) E hE i u
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _=>(hd t).hasDerivWithinAt) hb
  have hz:=P.full_origin_force (Pi.single i u)
  have hsum : (∑k : RootIndex R.n,‖(Pi.single i u : Tangent R.n) k‖)=‖u‖:=by
    rw [sum_eq_single i]
    · simp only [Pi.single_eq_same]
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki,norm_zero]
    · intro hi
      exact (hi (mem_univ i)).elim
  rw [hsum] at hz
  simp only [f,one_smul,zero_smul,Real.norm_eq_abs] at hh
  have ht:=(abs_add_le (fderiv ℝ F E (Pi.single i u)-fderiv ℝ F 0 (Pi.single i u))
    (fderiv ℝ F 0 (Pi.single i u)))
  simp only [sub_add_cancel] at ht
  dsimp only [F] at *
  nlinarith only [ht,hh,hz]
lemma first_derivative (B A : R.region→Vector) :
    fderiv ℝ P.hamiltonian B A=
      fderiv ℝ P.full (freezeCoordinates R.region R.exterior B)
        (insertCoordinates R.region A) := by
  change fderiv ℝ (P.full ∘ freezeCoordinates R.region R.exterior) B A=_
  rw [fderiv_comp B (P.full_smooth.differentiable (by norm_num) _)
    ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
  have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
    unfold freezeCoordinates
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  rw [ContinuousLinearMap.comp_apply,he]
lemma origin_force_coordinate
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (i : R.region) (u : Vector) :
    |fderiv ℝ P.hamiltonian 0 (Pi.single i u)|≤
      (forceBudget)*R.β*(R.p/Real.sqrt R.β)*‖u‖ := by
  rw [first_derivative,WilsonRegularThermalComparison.Profile.insert_single]
  apply P.full_force_at
  intro k
  rw [freezeCoordinates_apply]
  split_ifs with hk
  · simpa only [Pi.zero_apply,norm_zero] using div_nonneg R.thermal_nonneg (Real.sqrt_nonneg R.β)
  · exact hext k hk

lemma origin_force_weighted
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (s : R.region→ℝ) (A : R.region→Vector) :
    |fderiv ℝ P.hamiltonian 0 (scale (fun i=>(s i)^2) A)|≤
      ((forceBudget)*R.β*(R.p/Real.sqrt R.β))*(∑i,(s i)^2*‖A i‖) := by
  rw [←ContinuousLinearMap.sum_comp_single]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h:=origin_force_coordinate P hext i (scale (fun i=>(s i)^2) A i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s i)),mul_assoc,mul_left_comm,mul_comm] using h

end Profile
def centerCoefficient : ℝ := (8*forceBudget/centerGap)*Real.sqrt weightMass
lemma centerCoefficient_pos : 0<centerCoefficient := by
  unfold centerCoefficient
  positivity [forceBudget_pos,centerGap_pos,weightMass_pos]

namespace Profile
variable {R : Chart} (P : Profile R)

theorem minimum_bound
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (b : R.region→Vector) (hb : ‖b‖≤R.r)
    (hmin : IsMinOn P.hamiltonian (Metric.closedBall 0 R.r) b)
    (o : R.region) : ‖b o‖≤centerCoefficient*(R.p/Real.sqrt R.β) := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  let s:=fun i : R.region=>weights R.n o.val i.val
  have hs (i : R.region) : 0≤s i:=(localWeight_pos _ _ _).le
  have hs1 (i : R.region) : s i≤1:=localWeight_le_one rate_pos.le _ _
  have hgrad:=weighted_gradient_lower P.hamiltonian s b
    (fun t ht=>P.smooth.contDiffAt.of_le (by norm_num))
    (fun t ht=>weighted_hessian P (t • b) b o.val)
  have hstat:=weighted_stationary_of_isMinOn_closedBall P.hamiltonian s b
    R.radius_pos.le hs hs1 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
    hmin (P.smooth.differentiable (by norm_num) b)
  have hmass:=mass_le_of_weighted_stationary P.hamiltonian s b
    (show 0<R.β*centerGap/8 by positivity [centerGap_pos]) hs hgrad
    (origin_force_weighted P hext s b) hstat
  have hself : s o=1:=by simp [s,weights]
  have hsingle : ‖b o‖^2≤mass (scale s b) := by
    have h:=single_le_sum (fun i (_ : i∈(univ : Finset R.region))=>sq_nonneg ‖scale s b i‖) (mem_univ o)
    simpa only [mass,scale,hself,one_smul] using h
  have hl:=mul_le_mul_of_nonneg_left hsingle (sq_nonneg (R.β*centerGap/8))
  have hu:=mul_le_mul_of_nonneg_left (WilsonRegularThermalComparison.Profile.weight_mass (R:=R) o.val)
    (sq_nonneg (forceBudget*R.β*(R.p/Real.sqrt R.β)))
  have hh:=(hl.trans (hmass.trans hu))
  have hc : (R.β*centerGap/8)^2*(centerCoefficient*(R.p/Real.sqrt R.β))^2=
      (forceBudget*R.β*(R.p/Real.sqrt R.β))^2*weightMass := by
    unfold centerCoefficient
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt weightMass_pos.le]
    ring
  rw [←hc] at hh
  have h0 : 0≤centerCoefficient*(R.p/Real.sqrt R.β):=by
    positivity [centerCoefficient_pos,R.thermal_nonneg]
  have hle : ‖b o‖^2≤(centerCoefficient*(R.p/Real.sqrt R.β))^2:=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos (by positivity [centerGap_pos] : 0<R.β*centerGap/8))).mp hh
  exact (sq_le_sq₀ (norm_nonneg _) h0).mp hle

end Profile
def momentCoefficient (k : ℕ) : ℝ := CompactGibbsPolynomialMoments.budget (3*weightMass) k*(8/centerGap)^k
lemma momentCoefficient_nonneg (k : ℕ) : 0≤momentCoefficient k := by
  unfold momentCoefficient
  positivity [budget_nonneg (by positivity [weightMass_pos] : 0≤3*weightMass) k,centerGap_pos]

namespace Profile
variable {R : Chart} (P : Profile R)

theorem centered_moment (b : R.region→Vector) (hb : ‖b‖≤R.r)
    (hmin : IsMinOn P.hamiltonian (Metric.closedBall 0 R.r) b) (o : R.region) (k : ℕ) :
    (∫A,‖A o-b o‖^(2*k) ∂P.law)≤momentCoefficient k/R.β^k := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  let s:=fun i : R.region=>weights R.n o.val i.val
  have hs (i : R.region) : 0≤s i:=(localWeight_pos _ _ _).le
  have hs1 (i : R.region) : s i≤1:=localWeight_le_one rate_pos.le _ _
  have hself : s o=1:=by simp [s,weights]
  have h:=coordinate_power_moment_at_min R.radius_pos
    (show R.r<R.r+1 by linarith)
    (show 0<R.β*centerGap/8 by positivity [centerGap_pos]) P.hamiltonian
    (fun A _=>P.smooth.contDiffAt.of_le (by norm_num)) b hb hmin s hs hs1 o hself
    (fun B _ A=>weighted_hessian P B A o.val) k
  rw [volume_restrict_closedBall_eq_ball _ R.radius_pos.ne'] at h
  have hD : dimension (δ:=Fin 3) s≤3*weightMass := by
    simpa only [dimension,Fintype.card_fin,Nat.cast_ofNat,s] using
      mul_le_mul_of_nonneg_left (WilsonRegularThermalComparison.Profile.weight_mass (R:=R) o.val) (show (0:ℝ)≤3 by norm_num)
  have hc:=div_le_div_of_nonneg_right (budget_mono (dimension_nonneg _) hD k)
    (pow_nonneg (show 0≤R.β*centerGap/8 by positivity [centerGap_pos]) k)
  apply h.trans (hc.trans_eq _)
  unfold momentCoefficient
  simp only [div_pow,mul_pow]
  field_simp [hβ.ne',centerGap_pos.ne']

end Profile

def rawMoment (k : ℕ) : ℝ := 1+(2:ℝ)^(2*k)*(momentCoefficient k+centerCoefficient^(2*k))
lemma rawMoment_one (k : ℕ) : 1≤rawMoment k := by
  unfold rawMoment
  exact le_add_of_nonneg_right (by positivity [momentCoefficient_nonneg k,centerCoefficient_pos])
lemma rawMoment_pos (k : ℕ) : 0<rawMoment k:=lt_of_lt_of_le (by norm_num) (rawMoment_one k)
namespace Profile
variable {R : Chart} (P : Profile R)

theorem coordinate_moment
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (o : R.region) (k : ℕ) :
    (∫A,‖A o‖^(2*k) ∂P.law)≤rawMoment k*(1+R.p)^(2*k)/R.β^k := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hK:=isCompact_closedBall (0 : R.region→Vector) R.r
  obtain ⟨b,hb,hmin⟩:=hK.exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩
    P.smooth.continuous.continuousOn
  have hbball : ‖b‖≤R.r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hbloc:=minimum_bound P hext b hbball hmin o
  have hcenter:=centered_moment P b hbball hmin o k
  let μ:=P.law
  have := P.probability
  have hT : Integrable (fun A : R.region→Vector=>‖A o-b o‖^(2*k)) μ:=by
    dsimp only [μ,Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (by fun_prop) hK 1).integrable le_rfl
  have hi : (∫A,‖A o‖^(2*k) ∂μ)≤((2:ℝ)^(2*k))*((∫A,‖A o-b o‖^(2*k) ∂μ)+‖b o‖^(2*k)) := by
    have hc : (∫_A : R.region→Vector,‖b o‖^(2*k) ∂μ)=‖b o‖^(2*k):=by simp [μ]
    rw [←hc,←integral_add hT (integrable_const _),←integral_const_mul]
    have hA : Integrable (fun A : R.region→Vector=>‖A o‖^(2*k)) μ:=by
      dsimp only [μ,Profile.law]
      rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
      exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _ (by fun_prop) hK 1).integrable le_rfl
    apply integral_mono hA ((hT.add (integrable_const _)).const_mul _)
    intro A
    change ‖A o‖^(2*k)≤((2:ℝ)^(2*k))*(‖A o-b o‖^(2*k)+‖b o‖^(2*k))
    simpa only [sub_add_cancel] using CompactGibbsPolynomialMoments.norm_add_pow_le (A o-b o) (b o) (2*k)
  have hb6:=pow_le_pow_left₀ (norm_nonneg (b o)) hbloc (2*k)
  have hsqrt : (Real.sqrt R.β)^(2*k)=R.β^k:=by
    rw [pow_mul,Real.sq_sqrt hβ.le]
  rw [mul_pow,div_pow,hsqrt] at hb6
  have hboth : (∫A,‖A o‖^(2*k) ∂μ)≤((2:ℝ)^(2*k))*(momentCoefficient k+centerCoefficient^(2*k)*R.p^(2*k))/R.β^k := by
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hcenter hb6) (pow_nonneg (by norm_num : (0:ℝ)≤2) (2*k))
    exact hi.trans (by convert! hh using 1;ring)
  have hp1 : 1≤(1+R.p)^(2*k):=one_le_pow₀ (by linarith [R.thermal_nonneg])
  have hpp : R.p^(2*k)≤(1+R.p)^(2*k):=pow_le_pow_left₀ R.thermal_nonneg (by linarith) (2*k)
  apply hboth.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hβ.le k)
  unfold rawMoment
  have h1:=mul_le_mul_of_nonneg_left hp1 (momentCoefficient_nonneg k)
  have h2:=mul_le_mul_of_nonneg_left hpp (pow_nonneg centerCoefficient_pos.le (2*k))
  have hp2 : 0≤(2:ℝ)^(2*k):=by positivity
  nlinarith only [mul_nonneg hp2 (sub_nonneg.mpr h1),mul_nonneg hp2 (sub_nonneg.mpr h2),pow_nonneg (show 0≤1+R.p by linarith [R.thermal_nonneg ]) (2*k)]

theorem frozen_moment
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (o : RootIndex R.n) (k : ℕ) :
    (∫A,‖freezeCoordinates R.region R.exterior A o‖^(2*k) ∂P.law)≤
      rawMoment k*(1+R.p)^(2*k)/R.β^k := by
  have := P.probability
  by_cases ho : o∈R.region
  · simpa only [freezeCoordinates_apply,dite_eq_left ho] using coordinate_moment P hext ⟨o,ho⟩ k
  · have he : (fun A : R.region→Vector=>‖freezeCoordinates R.region R.exterior A o‖^(2*k))=
        fun _=>‖R.exterior o‖^(2*k):=by ext A;simp only [freezeCoordinates_apply,dite_eq_right ho]
    rw [he]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hext o ho) (2*k)
    rw [div_pow,show (Real.sqrt R.β)^(2*k)=R.β^k by
      rw [pow_mul,Real.sq_sqrt (show 0≤R.β by linarith [R.coupling])]] at hh
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity [R.coupling])
    have hp:=pow_le_pow_left₀ R.thermal_nonneg (show R.p≤1+R.p by linarith) (2*k)
    exact hp.trans (le_mul_of_one_le_left (pow_nonneg (by linarith [R.thermal_nonneg ]) (2*k)) (rawMoment_one k))

end Profile

open SU2WilsonAveragedSmallFieldVariance WilsonConditionalSourceVariance
open WilsonCycleResponse WilsonCycleSecondResponse

lemma plaquette_value_local (R : Chart) (q : Plaquette 4 (doubleIndex R.n)) (B : Tangent R.n) :
    finePlaquetteMark R.n 0 R.retained q B≤(R.p/Real.sqrt R.β)^2+
      16*(∑i∈support R.n (.inl (.inl q)),‖B i‖^2) := by
  let I:=support R.n (.inl (.inl q))
  let X:=insertCoordinates I (restriction R.n (.inl (.inl q)) B)
  have he : finePlaquetteMark R.n 0 R.retained q B=finePlaquetteMark R.n 0 R.retained q X := by
    have hdep:=logFactor_depends R.n 1 R.α R.retained (.inl q)
    rw [logFactor_finePlaquetteMark] at hdep
    apply hdep
    intro i hi
    have hi' : i∈I:=hi
    simp only [X,insertCoordinates_apply,dite_eq_left hi',restriction,ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
  rw [he]
  let a:=fun i : Fin 4=>‖rootCoordinateL R.n (linkAt q i) X‖
  have hs : (∑i,a i)^2≤4*∑i,a i^2 := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a)
  have hi (i : Fin 4) : a i^2≤mass X := by
    have hh:=single_le_sum (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex R.n))))=>
      sq_nonneg ‖rootCoordinateL R.n e X‖) (mem_univ (linkAt q i))
    rw [rootCoordinateL_mass] at hh
    exact hh
  have hsum : (∑i,a i^2)≤4*mass X := by
    exact (sum_le_sum (fun i _=>hi i)).trans_eq (by simp)
  have hch:=plaquette_chord_le R.n R.retained X 0 q
  simp only [sub_zero,rootedChart_zero] at hch
  have hbase:=fine_reference_chord R.retained
    (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) R.curvature q
  have htri:=norm_add_le (quaternion (holonomy (fun i=>rootedChart R.n R.retained X (linkAt q i)))-
    quaternion (holonomy (fun i=>referenceLift R.retained (linkAt q i))))
    (quaternion (holonomy (fun i=>referenceLift R.retained (linkAt q i)))-1)
  rw [sub_add_sub_cancel] at htri
  have hle : ‖quaternion (holonomy (fun i=>rootedChart R.n R.retained X (linkAt q i)))-1‖≤
      R.p/Real.sqrt R.β+∑i,a i := by
    dsimp only [a] at *
    linarith only [hch,hbase,htri]
  have hsquare:= (sq_le_sq₀ (norm_nonneg _) (show 0≤R.p/Real.sqrt R.β+∑i,a i by
    positivity [R.thermal_nonneg])).mpr hle
  have hsq:=sq_nonneg (R.p/Real.sqrt R.β-∑i,a i)
  rw [norm_quaternion_sub_one_sq] at hsquare
  have hm : mass X=∑i∈I,‖B i‖^2 := by
    rw [mass,sum_norm_sq_insertCoordinates]
    simpa only [X,restriction,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply] using
      (Finset.sum_coe_sort I (fun i=>‖B i‖^2))
  rw [hm] at hsum
  change SU2WilsonBlockIntegration.potential (holonomy (fun i=>rootedChart R.n R.retained X (linkAt q i)))≤_
  dsimp only [I] at hsum
  nlinarith only [hsquare,hs,hsum,hsq]

def energyMomentCoefficient : ℝ := 1+528*rawMoment 1
lemma energyMomentCoefficient_pos : 0<energyMomentCoefficient := by
  unfold energyMomentCoefficient
  positivity [rawMoment_pos 1]

namespace Profile
variable {R : Chart} (P : Profile R)

theorem physical_energy_mean
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    (∫A,WilsonConditionalSources.selectedEnergy R.n R.retained T
      (freezeCoordinates R.region R.exterior A) ∂P.law)≤
      energyMomentCoefficient*(1+R.p)^2*T.card/R.β := by
  have := P.probability
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hK:=isCompact_closedBall (0 : R.region→Vector) R.r
  let X : (R.region→Vector)→Tangent R.n:=freezeCoordinates R.region R.exterior
  have hX : Continuous X:=(contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous
  let f (q : Plaquette 4 (doubleIndex R.n)) (A : R.region→Vector) : ℝ:=
    finePlaquetteMark R.n 0 R.retained q (X A)
  let m (i : RootIndex R.n) (A : R.region→Vector) : ℝ:=‖X A i‖^2
  have hint (F : (R.region→Vector)→ℝ) (hF : Continuous F) : Integrable F P.law := by
    unfold law
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _ hF hK 1).integrable le_rfl
  have hfc (q : Plaquette 4 (doubleIndex R.n)) : Continuous (fun A : Tangent R.n=>finePlaquetteMark R.n 0 R.retained q A):=
    (contDiff_finePlaquetteMark R.n 0 R.retained q).continuous
  have hf (q : Plaquette 4 (doubleIndex R.n)) : Integrable (f q) P.law:=
    hint _ ((hfc q).comp hX)
  have hm (i : RootIndex R.n) : Integrable (m i) P.law:=hint _
    (((continuous_apply i).comp hX).norm.pow 2)
  have hi (i : RootIndex R.n) : (∫A,m i A ∂P.law)≤rawMoment 1*(1+R.p)^2/R.β:=by
    simpa only [m,X,Nat.mul_one,pow_one] using P.frozen_moment hext i 1
  have hq (q : Plaquette 4 (doubleIndex R.n)) : (∫A,f q A ∂P.law)≤
      energyMomentCoefficient*(1+R.p)^2/R.β := by
    let I:=support R.n (.inl (.inl q))
    let g : (R.region→Vector)→ℝ:=fun A=>(R.p/Real.sqrt R.β)^2+16*∑i∈I,m i A
    have hs : Integrable (fun A=>∑i∈I,m i A) P.law:=integrable_finsetSum I (fun i _=>hm i)
    have hg : Integrable g P.law:=(integrable_const _).add (hs.const_mul 16)
    have h : (∫A,f q A ∂P.law)≤∫A,g A ∂P.law:=integral_mono (hf q) hg
      (fun A=>plaquette_value_local R q (X A))
    have heg : (∫A,g A ∂P.law)=(R.p/Real.sqrt R.β)^2+16*∑i∈I,∫A,m i A ∂P.law := by
      change (∫A,(R.p/Real.sqrt R.β)^2+16*(∑i∈I,m i A) ∂P.law)=_
      rw [integral_add (integrable_const _) (hs.const_mul 16),integral_const,
        measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,
        integral_finsetSum I (fun i _=>hm i)]
    rw [heg] at h
    have hsum : (∑i∈I,∫A,m i A ∂P.law)≤33*(rawMoment 1*(1+R.p)^2/R.β) := by
      apply (sum_le_sum (fun i _=>hi i)).trans
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card R.n (.inl (.inl q)))
        (by positivity [rawMoment_pos 1])
    have htheta : (R.p/Real.sqrt R.β)^2=R.p^2/R.β:=by rw [div_pow,Real.sq_sqrt hβ.le]
    have hp : R.p^2≤(1+R.p)^2:=pow_le_pow_left₀ R.thermal_nonneg (by linarith) 2
    have hp':=div_le_div_of_nonneg_right hp hβ.le
    rw [htheta] at h
    have he : energyMomentCoefficient*(1+R.p)^2/R.β=
        (1+R.p)^2/R.β+16*(33*(rawMoment 1*(1+R.p)^2/R.β)):=by unfold energyMomentCoefficient;ring
    rw [he]
    exact h.trans (add_le_add hp' (mul_le_mul_of_nonneg_left hsum (by norm_num)))
  change (∫A,∑q∈T,f q A ∂P.law)≤_
  rw [integral_finsetSum (f:=f) T (fun q _=>hf q)]
  exact (sum_le_sum (fun q _=>hq q)).trans_eq (by simp only [sum_const,nsmul_eq_mul];ring)

end Profile

def physicalEnergy (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B : R.region→Vector) : ℝ :=
  WilsonConditionalSources.selectedEnergy R.n R.retained T (freezeCoordinates R.region R.exterior B)

lemma physicalEnergy_smooth (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    ContDiff ℝ 4 (physicalEnergy R T) :=
  ((WilsonConditionalSources.contDiff_selectedEnergy R.n R.retained T).of_le (by norm_num)).comp
    (contDiff_freezeCoordinates R.region R.exterior)

lemma physicalEnergy_nonneg (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) (B : R.region→Vector) :
    0≤physicalEnergy R T B := selectedEnergy_nonneg R.n R.retained T _

lemma physicalEnergy_first (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : R.region→Vector) :
    fderiv ℝ (physicalEnergy R T) B A=
      fderiv ℝ (WilsonConditionalSources.selectedEnergy R.n R.retained T)
        (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) := by
  change fderiv ℝ (WilsonConditionalSources.selectedEnergy R.n R.retained T ∘
    freezeCoordinates R.region R.exterior) B A=_
  rw [fderiv_comp B ((WilsonConditionalSources.contDiff_selectedEnergy R.n R.retained T).differentiable
    (by norm_num) _) ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
  have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
    unfold freezeCoordinates
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  rw [ContinuousLinearMap.comp_apply,he]

lemma physicalEnergy_gradient_square (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (B A : R.region→Vector) :
    (fderiv ℝ (physicalEnergy R T) B A)^2≤48*physicalEnergy R T B*(∑i,‖A i‖^2) := by
  rw [physicalEnergy_first]
  have h:=selectedEnergy_gradient_square R.n R.retained T
    (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
  simpa only [physicalEnergy,mass,sum_norm_sq_insertCoordinates] using h

def energyVarianceCoefficient : ℝ := 192*energyMomentCoefficient/centerGap
lemma energyVarianceCoefficient_pos : 0<energyVarianceCoefficient := by
  unfold energyVarianceCoefficient
  positivity [energyMomentCoefficient_pos,centerGap_pos]

namespace Profile
variable {R : Chart} (P : Profile R)

theorem physical_energy_variance
    (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    variance (physicalEnergy R T) P.law≤
      (192/(R.β*centerGap))*(∫A,physicalEnergy R T A ∂P.law) := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hF : ContDiff ℝ 2 (physicalEnergy R T):=(physicalEnergy_smooth R T).of_le (by norm_num)
  have hh:=euclideanBlock_variance_le R.radius_pos (show 2*R.r<2*R.r+1 by linarith)
    P.hamiltonian (physicalEnergy R T) (fun A=>48*physicalEnergy R T A)
    (fun _ _=>P.smooth.contDiffAt.of_le (by norm_num)) hF (contDiff_const.mul hF)
    (show 0<R.β*centerGap/4 by positivity [centerGap_pos])
    (fun B _ A=>P.lower B A)
    (fun B _=>sum_blockBasis_sq_le_of_apply_sq_le _
      (mul_nonneg (by norm_num : (0:ℝ)≤48) (physicalEnergy_nonneg R T B))
      (fun A=>physicalEnergy_gradient_square R T B A))
  rw [integral_const_mul] at hh
  convert! hh using 1
  unfold law
  field_simp [hβ.ne',centerGap_pos.ne']
  ring

theorem physical_score_variance
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    variance (fun A=>R.β*physicalEnergy R T A) P.law≤
      energyVarianceCoefficient*(1+R.p)^2*T.card := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  rw [variance_const_mul]
  have hmean:=P.physical_energy_mean hext T
  change (∫A,physicalEnergy R T A ∂P.law)≤energyMomentCoefficient*(1+R.p)^2*T.card/R.β at hmean
  calc
    _≤R.β^2*((192/(R.β*centerGap))*(∫A,physicalEnergy R T A ∂P.law)):=
      mul_le_mul_of_nonneg_left (P.physical_energy_variance T) (sq_nonneg _)
    _≤R.β^2*((192/(R.β*centerGap))*(energyMomentCoefficient*(1+R.p)^2*T.card/R.β)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean (by positivity [centerGap_pos])) (sq_nonneg _)
    _=_:=by unfold energyVarianceCoefficient;field_simp [hβ.ne',centerGap_pos.ne']

end Profile

end Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
