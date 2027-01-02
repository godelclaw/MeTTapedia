/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonThermalRemainders
import Mettapedia.QuantumTheory.YangMills.WilsonFlatCurrentSources

/-!
# Fixed-chart thermal comparison for the regular Wilson law

The existing completed local Wilson/kernel/Haar profile has a weighted
Hessian gap uniform over all remainder coefficients in [-1,1]. Its first
jet at the reference origin is exactly the primitive first jet. A frozen
exterior of size p/sqrt(beta) adds an explicit local force cost. Every
constrained regional minimum, including boundary minima, is localized by
that force and the weighted gap, with constants before volume and region.

Local even moments and a cubic envelope give variance of every completed
Taylor remainder at most C*(1+p)^6/beta on a fixed product chart. The
existing colour tensorization and finite propagation then control the
covariance of the total remainder with a selected local patch. Integrating
the exact covariance over the full source rectangle gives the normalized
log-moment comparison with error C'*(1+p)^6*card(I)/beta. Both source
normalizers and the full quadratic reference, including its constant and
linear terms, remain explicit.

On the half-cutoff agreement chart, the endpoint is exactly the primitive
Wilson conditional with its normalized averaged kernel and Haar density.
fixed_primitive_source_comparison chooses cutoff completionRadius and
integration radius completionRadius/2 independently of beta, with an
explicit threshold fixedThreshold(p) before volume, retained field and
frozen exterior. Nonflat retained fields and arbitrary admissible frozen
regions are included. The shared reference need not have zero mean.

The source here is a selected sum of local Taylor remainders. No arbitrary
physical curvature-source entropy, exact classical minimum shift, later
generated-prior preservation, full-Haar bad-region activity or signed
reserve is asserted. The regular chart complement remains to be paid.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularThermalComparison
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave CompactGibbsPolynomialMoments
open Mettapedia.Analysis.QuadraticCompletion
open _root_.ProbabilityTheory

def rowConstant : ℝ := 2*upperBudget*neighborBudget
def rate : ℝ := min (1/16) (centerGap/(32*rowConstant))
def weightMass : ℝ := 49*exponentialVolumeBound 4 (2*rate)
def weights (n : ℕ) (o i : RootIndex n) : ℝ :=
  localWeight rate (origin n 0 o) (origin n 0 i)

lemma rowConstant_pos : 0<rowConstant := by unfold rowConstant;positivity [upperBudget_pos,neighborBudget_pos]
lemma rate_pos : 0<rate := by unfold rate;positivity [centerGap_pos,rowConstant_pos]
lemma rate_le : rate≤1/16 := min_le_left _ _
lemma rate_budget : (8*rate)*rowConstant≤centerGap/4 := by
  have h:= (le_div_iff₀ (show 0<32*rowConstant by positivity [rowConstant_pos])).mp
    (min_le_right (1/16:ℝ) (centerGap/(32*rowConstant)))
  change rate*(32*rowConstant)≤centerGap at h
  nlinarith only [h]
lemma weightMass_pos : 0<weightMass := by
  unfold weightMass exponentialVolumeBound
  have h : 0<1-Real.exp (-(2*rate/4)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [rate_pos]))
  push_cast
  exact mul_pos (by norm_num)
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr h)) _))

lemma weights_mass (n : ℕ) (o : RootIndex n) : (∑i,(weights n o i)^2)≤weightMass := by
  have he (i : RootIndex n) : weights n o i^2=Real.exp (-(2*rate)*dist (origin n 0 o) (origin n 0 i)) := by
    rw [weights,localWeight,sq,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact root_weight_sum n o (by positivity [rate_pos])

def majorant (n : ℕ) (β : ℝ) (i k : RootIndex n) : ℝ :=
  if dist (origin n 0 i) (origin n 0 k)≤4 then 2*β*upperBudget else 0

lemma majorant_nonneg (n : ℕ) {β : ℝ} (hβ : 0≤β) (i k : RootIndex n) : 0≤majorant n β i k := by
  unfold majorant
  split_ifs <;> positivity [upperBudget_pos]

lemma majorant_row (n : ℕ) {β : ℝ} (hβ : 0≤β) (i : RootIndex n) :
    (∑k,majorant n β i k)≤β*rowConstant := by
  have he : (∑k,majorant n β i k)=(2*β*upperBudget)*
      ∑k : RootIndex n,if dist (origin n 0 i) (origin n 0 k)≤4 then (1:ℝ) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [majorant]
    split_ifs <;> ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (neighbor_sum_le n i)
    (by positivity [upperBudget_pos] : 0≤2*β*upperBudget)).trans_eq (by unfold rowConstant;ring)

lemma majorant_column (n : ℕ) {β : ℝ} (hβ : 0≤β) (k : RootIndex n) :
    (∑i,majorant n β i k)≤β*rowConstant := by
  simpa only [majorant,dist_comm] using majorant_row n hβ k

lemma full_hessian_range (R : Chart) (w : Index R.n→ℝ) (B : Tangent R.n)
    (i k : RootIndex R.n) (hd : 4<dist (origin R.n 0 i) (origin R.n 0 k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B (Pi.single i u) (Pi.single k v)=0 := by
  have he:=congrArg (fun M : (Tangent R.n) [×2]→L[ℝ] ℝ=>M ![Pi.single i u,Pi.single k v])
    (iteratedFDeriv_fun_sum_apply (x:=B) (fun f (_ : f∈(univ : Finset (Index R.n)))=>
      (term_smooth R w f).contDiffAt.of_le (by norm_num : (2:ℕ∞ω)≤4)))
  have hsum : fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B (Pi.single i u) (Pi.single k v)=
      ∑f : Index R.n,fderiv ℝ (fderiv ℝ (term R w f)) B (Pi.single i u) (Pi.single k v) := by
    change fderiv ℝ (fderiv ℝ (fun z=>∑j,term R w j z)) B (Pi.single i u) (Pi.single k v)=_
    simpa only [_root_.sum_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using he
  rw [hsum]
  apply sum_eq_zero
  intro f _
  have hsep : i∉support R.n f ∨ k∉support R.n f := by
    by_cases hi : i∈support R.n f
    · right
      intro hk
      exact (not_le.mpr hd) (support_distance R.n f i k hi hk)
    · exact Or.inl hi
  rcases hsep with hi|hk
  · rw [((term_smooth R w f).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]
    exact hessian_single_eq_zero_of_dependsOn (term_depends R w f) hi u B (Pi.single k v)
      ((term_smooth R w f).contDiffAt.of_le (by norm_num))
  · exact hessian_single_eq_zero_of_dependsOn (term_depends R w f) hk v B (Pi.single i u)
      ((term_smooth R w f).contDiffAt.of_le (by norm_num))

lemma full_hessian_entry (R : Chart) (w : Index R.n→ℝ) (hw : ∀f,|w f|≤1)
    (B : Tangent R.n) (i k : RootIndex R.n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B (Pi.single i u) (Pi.single k v)|≤
      majorant R.n R.β i k*‖u‖*‖v‖ := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  by_cases hd : dist (origin R.n 0 i) (origin R.n 0 k)≤4
  · have hh:=bilinear_single_bound (fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B)
      (by positivity [upperBudget_pos] : 0≤R.β*upperBudget)
      (fun A C=>((fullHamiltonian_smooth R w).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq A C)
      (fun A=>by
        have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
        rw [abs_of_nonneg (le_trans (by positivity [centerGap_pos] : 0≤R.β*centerGap/2*mass A)
          (fullHamiltonian_lower R w hw B A))]
        exact fullHamiltonian_upper R w hw B A) i k u v
    simpa only [majorant,ite_eq_left hd,mul_assoc,mul_left_comm,mul_comm] using hh
  · rw [majorant,ite_eq_right hd,full_hessian_range R w B i k (lt_of_not_ge hd) u v]
    simp

lemma full_weighted_hessian (R : Chart) (w : Index R.n→ℝ) (hw : ∀f,|w f|≤1)
    (B A : Tangent R.n) (o : RootIndex R.n) :
    (R.β*centerGap/4)*mass (scale (weights R.n o) A)≤
      fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B A (scale (fun i=>(weights R.n o i)^2) A) := by
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have ho (i k : RootIndex R.n) (hi : majorant R.n R.β i k≠0) :
      |weights R.n o i-weights R.n o k|≤(8*rate)*weights R.n o k := by
    have hd : dist (origin R.n 0 i) (origin R.n 0 k)≤4:=by
      by_contra hd
      exact hi (ite_eq_right hd)
    have hh:=localWeight_oscillation rate_pos.le
      (by linarith only [rate_le] : rate*4≤1) (origin R.n 0 o) (origin R.n 0 i) (origin R.n 0 k) hd
    simpa only [weights,show 2*rate*4=8*rate by ring] using hh
  have hh:=weighted_coercivity (fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B)
    (majorant R.n R.β) (weights R.n o) A
    (majorant_nonneg R.n hβ) (fun i=>(localWeight_pos _ _ _).le)
    (by positivity [rate_pos] : 0≤8*rate)
    (majorant_row R.n hβ) (majorant_column R.n hβ)
    (fun i k=>full_hessian_entry R w hw B i k (A i) (A k)) ho
    (fullHamiltonian_lower R w hw B (scale (weights R.n o) A))
  rw [((fullHamiltonian_smooth R w).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq] at hh
  have hb:=mul_le_mul_of_nonneg_left rate_budget hβ
  have hcoef : R.β*centerGap/4≤R.β*centerGap/2-(8*rate)*(R.β*rowConstant):=by
    nlinarith only [hb]
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _=>sq_nonneg _))).trans hh

lemma term_first_zero (R : Chart) (w : Index R.n→ℝ) (f : Index R.n) :
    fderiv ℝ (term R w f) 0=
      fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f) 0 := by
  let C:=completedTerm R.n R.β R.α R.cutoff R.retained f
  let Q:=quadraticTerm R f
  let M:=regularTerm R.n R.β R.α R.cutoff R.retained f
  have hC:=completedTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f
  have hQ:=quadraticTerm_smooth R f
  have hM:=regularTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f
  have he : M=fun B=>C B-Q B := by
    funext B
    dsimp only [M,C,Q,regularTerm,localRemainder,completedTerm,completed,quadraticTerm,Function.comp_apply]
    ring
  have hdz : fderiv ℝ M 0=0 := by
    rw [he,fderiv_fun_sub (hC.differentiable (by norm_num) 0) (hQ.differentiable (by norm_num) 0)]
    rw [WilsonFlatCurrentSources.quadraticTerm_first_eq]
    exact sub_self _
  change fderiv ℝ (fun B=>Q B+w f*M B) 0=fderiv ℝ C 0
  rw [fderiv_fun_add (hQ.differentiable (by norm_num) 0)
    ((hM.differentiable (by norm_num) 0).const_mul (w f)),
    fderiv_const_mul (hM.differentiable (by norm_num) 0) (w f),hdz]
  simpa only [smul_zero,add_zero] using WilsonFlatCurrentSources.quadraticTerm_first_eq R f

lemma full_first_zero (R : Chart) (w : Index R.n→ℝ) :
    fderiv ℝ (fullHamiltonian R w) 0=
      fderiv ℝ (WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained) 0 := by
  have he : fderiv ℝ (fullHamiltonian R w) 0=
      fderiv ℝ (completedHamiltonian R.n R.β R.α R.cutoff R.retained) 0 := by
    unfold fullHamiltonian completedHamiltonian
    rw [fderiv_fun_sum (fun f _=>(term_smooth R w f).differentiable (by norm_num) 0),
      fderiv_fun_sum (fun f _=>(completedTerm_smooth R.n R.β R.α R.cutoff_pos
        (R.cutoff_le.trans completionRadius_le) R.retained f).differentiable (by norm_num) 0)]
    exact sum_congr rfl (fun f _=>term_first_zero R w f)
  exact he.trans ((completedHamiltonian_germ R.n R.β R.α R.cutoff_pos R.retained).fderiv_eq)

lemma full_origin_force (R : Chart) (w : Index R.n→ℝ) (A : Tangent R.n) :
    |fderiv ℝ (fullHamiltonian R w) 0 A|≤
      (18*R.β*(R.p/Real.sqrt R.β))*(∑i,‖A i‖) := by
  rw [full_first_zero]
  exact logHamiltonian_force_bound R.n (by linarith [R.coupling]) (by linarith [R.width_lower])
    (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) R.retained R.curvature A

lemma full_hessian_force (R : Chart) (w : Index R.n→ℝ) (hw : ∀f,|w f|≤1)
    {θ : ℝ} (hθ : 0≤θ) (B E : Tangent R.n) (hE : ∀i,‖E i‖≤θ)
    (i : RootIndex R.n) (u : Vector) :
    |fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B E (Pi.single i u)|≤
      R.β*rowConstant*θ*‖u‖ := by
  let D:=fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B
  have he : D E (Pi.single i u)=∑k : RootIndex R.n,D (Pi.single k (E k)) (Pi.single i u) := by
    conv_lhs => rw [←Finset.univ_sum_single E]
    rw [map_sum]
    simp only [_root_.sum_apply]
  rw [he]
  calc
    _≤∑k : RootIndex R.n,|D (Pi.single k (E k)) (Pi.single i u)|:=abs_sum_le_sum_abs _ _
    _≤∑k : RootIndex R.n,majorant R.n R.β k i*‖E k‖*‖u‖:=
      sum_le_sum (fun k _=>full_hessian_entry R w hw B k i (E k) u)
    _≤∑k : RootIndex R.n,majorant R.n R.β k i*θ*‖u‖:=by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE k) (majorant_nonneg R.n (by linarith [R.coupling]) k i)) (norm_nonneg u)
    _=((∑k : RootIndex R.n,majorant R.n R.β k i)*θ)*‖u‖:=by rw [sum_mul,sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (majorant_column R.n (by linarith [R.coupling]) i) hθ) (norm_nonneg u)

lemma full_force_at (R : Chart) (w : Index R.n→ℝ) (hw : ∀f,|w f|≤1)
    (E : Tangent R.n) (hE : ∀i,‖E i‖≤R.p/Real.sqrt R.β)
    (i : RootIndex R.n) (u : Vector) :
    |fderiv ℝ (fullHamiltonian R w) E (Pi.single i u)|≤
      (18+rowConstant)*R.β*(R.p/Real.sqrt R.β)*‖u‖ := by
  let F:=fullHamiltonian R w
  let f (t : ℝ):=fderiv ℝ F (t • E) (Pi.single i u)
  let df (t : ℝ):=fderiv ℝ (fderiv ℝ F) (t • E) E (Pi.single i u)
  have hF : ContDiff ℝ 2 F:=(fullHamiltonian_smooth R w).of_le (by norm_num)
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have hh:=((hF.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) (t • E)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const E)
    simpa only [f,df,id_eq,one_smul,Function.comp_apply,ContinuousLinearMap.map_zero,add_zero] using hh.clm_apply (hasDerivAt_const t (Pi.single i u))
  have hb (t : ℝ) (_ht : t∈Ico (0:ℝ) 1) : ‖df t‖≤R.β*rowConstant*(R.p/Real.sqrt R.β)*‖u‖:=by
    rw [Real.norm_eq_abs]
    exact full_hessian_force R w hw (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)) (t • E) E hE i u
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _=>(hd t).hasDerivWithinAt) hb
  have hz:=full_origin_force R w (Pi.single i u)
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

namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)

lemma mixed_hessian (B A C : R.region→Vector) :
    fderiv ℝ (fderiv ℝ P.hamiltonian) B A C=
      fderiv ℝ (fderiv ℝ (fullHamiltonian R P.weights)) (freezeCoordinates R.region R.exterior B)
        (insertCoordinates R.region A) (insertCoordinates R.region C) := by
  change fderiv ℝ (fderiv ℝ (fun y : R.region→Vector=>fullHamiltonian R P.weights
    (insertCoordinates R.region y+(fun i=>if i∈R.region then 0 else R.exterior i)))) B A C=_
  exact hessian_comp_affine_apply_on_open _ _ _ isOpen_univ
    ((fullHamiltonian_smooth R P.weights).of_le (by norm_num)).contDiffOn B A C (mem_univ _)

lemma insert_scale (s : RootIndex R.n→ℝ) (A : R.region→Vector) :
    insertCoordinates R.region (scale (fun i : R.region=>s i.val) A)=
      scale s (insertCoordinates R.region A) := by
  ext i
  by_cases hi : i∈R.region <;> simp [insertCoordinates_apply,scale,hi]

lemma weighted_hessian (B A : R.region→Vector) (o : RootIndex R.n) :
    (R.β*centerGap/4)*mass (scale (fun i : R.region=>weights R.n o i.val) A)≤
      fderiv ℝ (fderiv ℝ P.hamiltonian) B A
        (scale (fun i : R.region=>(weights R.n o i.val)^2) A) := by
  rw [mixed_hessian]
  rw [insert_scale (R:=R) (fun i=>(weights R.n o i)^2) A]
  have hh:=full_weighted_hessian R P.weights P.bounded (freezeCoordinates R.region R.exterior B)
    (insertCoordinates R.region A) o
  rw [←insert_scale (R:=R) (weights R.n o) A] at hh
  simpa only [mass,sum_norm_sq_insertCoordinates] using hh

lemma weight_mass (o : RootIndex R.n) : (∑i : R.region,(weights R.n o i.val)^2)≤weightMass := by
  have h : (∑i : R.region,(weights R.n o i.val)^2)≤∑i : RootIndex R.n,(weights R.n o i)^2 := by
    rw [Finset.sum_coe_sort R.region (fun i=>(weights R.n o i)^2)]
    exact sum_le_univ_sum_of_nonneg (fun _=>sq_nonneg _)
  exact h.trans (weights_mass R.n o)

lemma first_derivative (B A : R.region→Vector) :
    fderiv ℝ P.hamiltonian B A=
      fderiv ℝ (fullHamiltonian R P.weights) (freezeCoordinates R.region R.exterior B)
        (insertCoordinates R.region A) := by
  change fderiv ℝ (fullHamiltonian R P.weights ∘ freezeCoordinates R.region R.exterior) B A=_
  rw [fderiv_comp B ((fullHamiltonian_smooth R P.weights).differentiable (by norm_num) _)
    ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).differentiable (by norm_num) B)]
  have he : fderiv ℝ (freezeCoordinates R.region R.exterior) B=insertCoordinates R.region := by
    unfold freezeCoordinates
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  rw [ContinuousLinearMap.comp_apply,he]

lemma insert_single (i : R.region) (u : Vector) :
    insertCoordinates R.region (Pi.single i u)=Pi.single i.val u := by
  ext k
  by_cases hki : k=i.val
  · subst k
    simp [insertCoordinates_apply,i.property]
  · by_cases hk : k∈R.region
    · have hne : (⟨k,hk⟩ : R.region)≠i:=fun h=>hki (congrArg Subtype.val h)
      simp [insertCoordinates_apply,hk,Pi.single_eq_of_ne hne,Pi.single_eq_of_ne hki]
    · simp [insertCoordinates_apply,hk,Pi.single_eq_of_ne hki]

lemma origin_force_coordinate
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (i : R.region) (u : Vector) :
    |fderiv ℝ P.hamiltonian 0 (Pi.single i u)|≤
      (18+rowConstant)*R.β*(R.p/Real.sqrt R.β)*‖u‖ := by
  rw [first_derivative,insert_single]
  apply full_force_at R P.weights P.bounded
  intro k
  rw [freezeCoordinates_apply]
  split_ifs with hk
  · simpa only [Pi.zero_apply,norm_zero] using div_nonneg R.thermal_nonneg (Real.sqrt_nonneg R.β)
  · exact hext k hk

lemma origin_force_weighted
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (s : R.region→ℝ) (A : R.region→Vector) :
    |fderiv ℝ P.hamiltonian 0 (scale (fun i=>(s i)^2) A)|≤
      ((18+rowConstant)*R.β*(R.p/Real.sqrt R.β))*(∑i,(s i)^2*‖A i‖) := by
  rw [←ContinuousLinearMap.sum_comp_single]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h:=origin_force_coordinate P hext i (scale (fun i=>(s i)^2) A i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s i)),mul_assoc,mul_left_comm,mul_comm] using h

end Profile


def centerCoefficient : ℝ := (4*(18+rowConstant)/centerGap)*Real.sqrt weightMass
lemma centerCoefficient_pos : 0<centerCoefficient := by
  unfold centerCoefficient
  positivity [rowConstant_pos,centerGap_pos,weightMass_pos]

namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)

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
    (show 0<R.β*centerGap/4 by positivity [centerGap_pos]) hs hgrad
    (origin_force_weighted P hext s b) hstat
  have hself : s o=1:=by simp [s,weights]
  have hsingle : ‖b o‖^2≤mass (scale s b) := by
    have h:=single_le_sum (fun i (_ : i∈(univ : Finset R.region))=>sq_nonneg ‖scale s b i‖) (mem_univ o)
    simpa only [mass,scale,hself,one_smul] using h
  have hl:=mul_le_mul_of_nonneg_left hsingle (sq_nonneg (R.β*centerGap/4))
  have hu:=mul_le_mul_of_nonneg_left (weight_mass (R:=R) o.val)
    (sq_nonneg ((18+rowConstant)*R.β*(R.p/Real.sqrt R.β)))
  have hh:=(hl.trans (hmass.trans hu))
  have hc : (R.β*centerGap/4)^2*(centerCoefficient*(R.p/Real.sqrt R.β))^2=
      ((18+rowConstant)*R.β*(R.p/Real.sqrt R.β))^2*weightMass := by
    unfold centerCoefficient
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt weightMass_pos.le]
    ring
  rw [←hc] at hh
  have h0 : 0≤centerCoefficient*(R.p/Real.sqrt R.β):=by
    positivity [centerCoefficient_pos,R.thermal_nonneg]
  have hle : ‖b o‖^2≤(centerCoefficient*(R.p/Real.sqrt R.β))^2:=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos (by positivity [centerGap_pos] : 0<R.β*centerGap/4))).mp hh
  exact (sq_le_sq₀ (norm_nonneg _) h0).mp hle

end Profile
def momentCoefficient (k : ℕ) : ℝ := CompactGibbsPolynomialMoments.budget (3*weightMass) k*(4/centerGap)^k
lemma momentCoefficient_nonneg (k : ℕ) : 0≤momentCoefficient k := by
  unfold momentCoefficient
  positivity [budget_nonneg (by positivity [weightMass_pos] : 0≤3*weightMass) k,centerGap_pos]

namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)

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
    (show 0<R.β*centerGap/4 by positivity [centerGap_pos]) P.hamiltonian
    (fun A _=>P.smooth.contDiffAt.of_le (by norm_num)) b hb hmin s hs hs1 o hself
    (fun B _ A=>weighted_hessian P B A o.val) k
  rw [volume_restrict_closedBall_eq_ball _ R.radius_pos.ne'] at h
  have hD : dimension (δ:=Fin 3) s≤3*weightMass := by
    simpa only [dimension,Fintype.card_fin,Nat.cast_ofNat,s] using
      mul_le_mul_of_nonneg_left (weight_mass (R:=R) o.val) (show (0:ℝ)≤3 by norm_num)
  have hc:=div_le_div_of_nonneg_right (budget_mono (dimension_nonneg _) hD k)
    (pow_nonneg (show 0≤R.β*centerGap/4 by positivity [centerGap_pos]) k)
  apply h.trans (hc.trans_eq _)
  unfold momentCoefficient
  simp only [div_pow,mul_pow]
  field_simp [hβ.ne',centerGap_pos.ne']

end Profile

private lemma sixth_add_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x+y‖^6≤64*(‖x‖^6+‖y‖^6) := by
  simpa only [show (2:ℝ)^6=64 by norm_num] using
    CompactGibbsPolynomialMoments.norm_add_pow_le x y 6

private lemma pi_sixth_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (A : ι→E) : ‖A‖^6≤∑i,‖A i‖^6 :=
  CompactGibbsPolynomialMoments.pi_norm_pow_le_sum A 6 (by norm_num)

def sixthCoefficient : ℝ := 1+64*(momentCoefficient 3+centerCoefficient^6)
lemma sixthCoefficient_one : 1≤sixthCoefficient := by
  unfold sixthCoefficient
  exact le_add_of_nonneg_right (by positivity [momentCoefficient_nonneg 3,centerCoefficient_pos])
lemma sixthCoefficient_pos : 0<sixthCoefficient := lt_of_lt_of_le (by norm_num) sixthCoefficient_one

namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)

theorem coordinate_sixth
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (o : R.region) :
    (∫A,‖A o‖^6 ∂P.law)≤sixthCoefficient*(1+R.p)^6/R.β^3 := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hK:=isCompact_closedBall (0 : R.region→Vector) R.r
  obtain ⟨b,hb,hmin⟩:=hK.exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩
    P.smooth.continuous.continuousOn
  have hbball : ‖b‖≤R.r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hbloc:=minimum_bound P hext b hbball hmin o
  have hcenter:=centered_moment P b hbball hmin o 3
  let μ:=P.law
  have := P.probability
  have hT : Integrable (fun A : R.region→Vector=>‖A o-b o‖^6) μ:=by
    dsimp only [μ,WilsonRegularComparison.Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (by fun_prop) hK 1).integrable le_rfl
  have hi : (∫A,‖A o‖^6 ∂μ)≤64*((∫A,‖A o-b o‖^6 ∂μ)+‖b o‖^6) := by
    have hc : (∫_A : R.region→Vector,‖b o‖^6 ∂μ)=‖b o‖^6:=by simp [μ]
    rw [←hc,←integral_add hT (integrable_const _),←integral_const_mul]
    have hA : Integrable (fun A : R.region→Vector=>‖A o‖^6) μ:=by
      dsimp only [μ,WilsonRegularComparison.Profile.law]
      rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
      exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _ (by fun_prop) hK 1).integrable le_rfl
    apply integral_mono hA ((hT.add (integrable_const _)).const_mul _)
    intro A
    change ‖A o‖^6≤64*(‖A o-b o‖^6+‖b o‖^6)
    simpa only [sub_add_cancel] using sixth_add_bound (A o-b o) (b o)
  have hb6:=pow_le_pow_left₀ (norm_nonneg (b o)) hbloc 6
  have hsqrt : (Real.sqrt R.β)^6=R.β^3:=by
    rw [show (6:ℕ)=2*3 by norm_num,pow_mul,Real.sq_sqrt hβ.le]
  rw [mul_pow,div_pow,hsqrt] at hb6
  have hboth : (∫A,‖A o‖^6 ∂μ)≤64*(momentCoefficient 3+centerCoefficient^6*R.p^6)/R.β^3 := by
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hcenter hb6) (show (0:ℝ)≤64 by norm_num)
    exact hi.trans (by convert! hh using 1;ring)
  have hp1 : 1≤(1+R.p)^6:=one_le_pow₀ (by linarith [R.thermal_nonneg])
  have hpp : R.p^6≤(1+R.p)^6:=pow_le_pow_left₀ R.thermal_nonneg (by linarith) 6
  apply hboth.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hβ.le 3)
  unfold sixthCoefficient
  have h1:=mul_le_mul_of_nonneg_left hp1 (momentCoefficient_nonneg 3)
  have h2:=mul_le_mul_of_nonneg_left hpp (pow_nonneg centerCoefficient_pos.le 6)
  nlinarith only [h1,h2,pow_nonneg (show 0≤1+R.p by linarith [R.thermal_nonneg]) 6]

theorem frozen_sixth
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (o : RootIndex R.n) :
    (∫A,‖freezeCoordinates R.region R.exterior A o‖^6 ∂P.law)≤
      sixthCoefficient*(1+R.p)^6/R.β^3 := by
  have := P.probability
  by_cases ho : o∈R.region
  · simpa only [freezeCoordinates_apply,dite_eq_left ho] using coordinate_sixth P hext ⟨o,ho⟩
  · have he : (fun A : R.region→Vector=>‖freezeCoordinates R.region R.exterior A o‖^6)=
        fun _=>‖R.exterior o‖^6:=by ext A;simp only [freezeCoordinates_apply,dite_eq_right ho]
    rw [he]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hext o ho) 6
    rw [div_pow,show (Real.sqrt R.β)^6=R.β^3 by
      rw [show (6:ℕ)=2*3 by norm_num,pow_mul,Real.sq_sqrt (show 0≤R.β by linarith [R.coupling])]] at hh
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity [R.coupling])
    have hp:=pow_le_pow_left₀ R.thermal_nonneg (show R.p≤1+R.p by linarith) 6
    exact hp.trans (le_mul_of_one_le_left (pow_nonneg (by linarith [R.thermal_nonneg]) 6) sixthCoefficient_one)

end Profile

lemma regularTerm_local_cubic (R : Chart) (f : Index R.n) (A : Tangent R.n) :
    |regularTerm R.n R.β R.α R.cutoff R.retained f A|≤
      R.β*localThirdBudget*‖restriction R.n f A‖^3 := by
  let x:=restriction R.n f A
  by_cases hx : ‖x‖≤R.cutoff
  · have hh:=remainder_jets (localTerm R.n R.β R.α R.retained f) (norm_nonneg x)
      (by positivity [localThirdBudget_pos,R.coupling] : 0≤R.β*localThirdBudget)
      (fun y hy=>localTerm_smooth R.n R.β R.α R.retained f y
        ((hy.trans hx).trans_lt (R.cutoff_le.trans_lt (completionRadius_le.trans_lt (by norm_num : (1/132:ℝ)<1)))))
      (fun y hy=>localTerm_third R.n R.coupling (by linarith [R.width_lower]) R.width_upper
        ((R.cutoff_le.trans completionRadius_le).trans (by norm_num)) R.retained f y (hy.trans hx))
      le_rfl 0 (by norm_num)
    have hχ : |productCutoff R.cutoff x|≤1:=by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero] using
        productCutoff_jets R.cutoff_pos x 0 (by norm_num)
    change |productCutoff R.cutoff x*remainder (localTerm R.n R.β R.α R.retained f) x|≤_
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hχ).trans
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.sub_zero] using hh
  · change |productCutoff R.cutoff x*remainder (localTerm R.n R.β R.α R.retained f) x|≤_
    rw [productCutoff_zero R.cutoff_pos x (lt_of_not_ge hx),zero_mul,abs_zero]
    positivity [R.coupling,localThirdBudget_pos]

def remainderCoefficient : ℝ := 33*localThirdBudget^2*sixthCoefficient
lemma remainderCoefficient_pos : 0<remainderCoefficient := by
  unfold remainderCoefficient
  positivity [localThirdBudget_pos,sixthCoefficient_pos]
def varianceBudget (R : Chart) : ℝ := remainderCoefficient*(1+R.p)^6/R.β
lemma varianceBudget_pos (R : Chart) : 0<varianceBudget R := by
  unfold varianceBudget
  have hp : 0<1+R.p:=by linarith [R.thermal_nonneg]
  have hβ : 0<R.β:=by linarith [R.coupling]
  positivity [remainderCoefficient_pos]

namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)

theorem regularTerm_square_mean
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (f : Index R.n) :
    (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂P.law)≤varianceBudget R := by
  let μ:=P.law
  have hK:=isCompact_closedBall (0 : R.region→Vector) R.r
  have hi (i : support R.n f) : Integrable (fun A : R.region→Vector=>
      ‖freezeCoordinates R.region R.exterior A i.val‖^6) μ:=by
    dsimp only [μ,WilsonRegularComparison.Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (by exact ((continuous_apply i.val).comp (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous).norm.pow 6)
      hK 1).integrable le_rfl
  have hsum : Integrable (fun A : R.region→Vector=>∑i : support R.n f,
      ‖freezeCoordinates R.region R.exterior A i.val‖^6) μ:=integrable_finsetSum _ (fun i _=>hi i)
  have hR : Integrable (fun A=> (regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2) μ:=by
    dsimp only [μ,WilsonRegularComparison.Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (((regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le)
        R.retained f).continuous.comp (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous).pow 2)
      hK 1).integrable le_rfl
  have hh : (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂μ)≤
      (R.β*localThirdBudget)^2*(∫A,∑i : support R.n f,
        ‖freezeCoordinates R.region R.exterior A i.val‖^6 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono hR (hsum.const_mul _)
    intro A
    change (regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2≤_
    have hh:=(sq_le_sq₀ (abs_nonneg _)
      (by positivity [R.coupling,localThirdBudget_pos] : 0≤R.β*localThirdBudget*
        ‖restriction R.n f (freezeCoordinates R.region R.exterior A)‖^3)).mpr
          (regularTerm_local_cubic R f (freezeCoordinates R.region R.exterior A))
    rw [sq_abs,mul_pow,←pow_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pi_sixth_le_sum
      (restriction R.n f (freezeCoordinates R.region R.exterior A))) (sq_nonneg _))
  rw [integral_finsetSum _ (fun i _=>hi i)] at hh
  have hmoment : (∑i : support R.n f,∫A,‖freezeCoordinates R.region R.exterior A i.val‖^6 ∂μ)≤
      33*(sixthCoefficient*(1+R.p)^6/R.β^3) := by
    calc
      _≤∑_i : support R.n f,sixthCoefficient*(1+R.p)^6/R.β^3:=
        sum_le_sum (fun i _=>frozen_sixth P hext i.val)
      _=(Fintype.card (support R.n f):ℝ)*(sixthCoefficient*(1+R.p)^6/R.β^3):=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show Fintype.card (support R.n f)≤33 by simpa only [Fintype.card_coe] using support_card R.n f))
        (by positivity [sixthCoefficient_pos,R.coupling])
  apply hh.trans
  have h:=mul_le_mul_of_nonneg_left hmoment (sq_nonneg (R.β*localThirdBudget))
  convert! h using 1
  unfold varianceBudget remainderCoefficient
  field_simp [show R.β≠0 by linarith [R.coupling]]

theorem mark_variance
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (f : Index R.n) :
    _root_.ProbabilityTheory.variance (P.mark f) P.system.law≤varianceBudget R := by
  have := P.system.probability
  have hh:=regularTerm_square_mean P hext f
  have he : (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂P.law)=
      ∫A,(P.mark f A)^2 ∂P.system.law := by
    symm
    exact P.measurePreserving.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
      (fun A : R.region→Vector=>(regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior A))^2)
  rw [he] at hh
  exact (_root_.ProbabilityTheory.variance_le_expectation_sq (P.mark f).continuous.aestronglyMeasurable).trans hh

end Profile



namespace Profile
variable {R : Chart} (P : WilsonRegularComparison.Profile R)
variable (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
include hext

lemma sum_abs_covariance_mark_le (l : Link 4 R.n) (F : C(P.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    {A : ℝ} (hA : 0≤A) (hVF : variance F P.system.law≤A) :
    (∑f : Index R.n,|covariance F (P.mark f) P.system.law|) ≤
      comparisonConstant*Real.sqrt (A*varianceBudget R) := by
  have := P.system.probability
  let C := Real.sqrt (A*varianceBudget R)*Real.exp (updateRate/2)
  have hC : 0≤C := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  let a := fun i : RootIndex R.n => Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0≤a i := Real.exp_nonneg _
  have hf (f : Index R.n) : |covariance F (P.mark f) P.system.law|≤C*∑i∈support R.n f,a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [P.mark_zero_of_empty f he];simp [he]
    · exact (P.covariance_decay l (origin R.n 0 i) F (P.mark f) hF (P.mark_depends f i hi)
        hA (varianceBudget_pos R).le hVF (mark_variance P hext f)).trans
        (mul_le_mul_of_nonneg_left (single_le_sum (fun j _=>ha j) hi) hC)
  have hs := support_sum R.n a ha
  have hv := sum_exp_origins (show 0<2*WilsonRegularCovariance.spatialRate by
    positivity [WilsonRegularCovariance.spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] at hv
  calc
    _ ≤ ∑f : Index R.n,C*∑i∈support R.n f,a i := sum_le_sum (fun f _=>hf f)
    _ ≤ C*(68*∑i,a i) := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hs hC
    _ ≤ C*(68*(49*exponentialVolumeBound 4 (2*WilsonRegularCovariance.spatialRate))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hC
    _ = _ := by dsimp only [C,comparisonConstant];ring

lemma sum_abs_covariance_mark_mark (f : Index R.n) :
    (∑g : Index R.n,|covariance (P.mark f) (P.mark g) P.system.law|) ≤
      comparisonConstant*varianceBudget R := by
  rcases (support R.n f).eq_empty_or_nonempty with hf | ⟨i,hi⟩
  · rw [P.mark_zero_of_empty f hf]
    simpa using mul_nonneg comparisonConstant_nonneg (varianceBudget_pos R).le
  · have h:=sum_abs_covariance_mark_le P hext (origin R.n 0 i) (P.mark f) (P.mark_depends f i hi)
      (varianceBudget_pos R).le (mark_variance P hext f)
    simpa only [←pow_two,Real.sqrt_sq (varianceBudget_pos R).le] using h

lemma covariance_total_patch_compact (I : Finset (Index R.n)) :
    |covariance (fun B=>∑f : Index R.n,P.mark f B) (fun B=>∑f∈I,P.mark f B) P.system.law| ≤
      comparisonConstant*varianceBudget R*I.card := by
  have := P.system.probability
  rw [covariance_comm,covariance_fun_sum_fun_sum'
    (fun f _=>P.system.memLp (P.mark f) 2) (fun f _=>P.system.memLp (P.mark f) 2)]
  calc
    _ ≤ ∑f∈I,|∑g : Index R.n,covariance (P.mark f) (P.mark g) P.system.law| := abs_sum_le_sum_abs _ _
    _ ≤ ∑f∈I,comparisonConstant*varianceBudget R := sum_le_sum (fun f _=>
      (abs_sum_le_sum_abs _ _).trans (sum_abs_covariance_mark_mark P hext f))
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

end Profile

lemma Profile.covariance_total_patch {R : Chart} (P : WilsonRegularComparison.Profile R)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (I : Finset (Index R.n)) :
    |covariance (patch R univ) (patch R I) P.law| ≤
      comparisonConstant*varianceBudget R*I.card := by
  rw [←P.measurePreserving.map_eq]
  rw [covariance_map ((patch_smooth R univ).continuous.aestronglyMeasurable)
    ((patch_smooth R I).continuous.aestronglyMeasurable) P.measurePreserving.measurable.aemeasurable]
  exact Profile.covariance_total_patch_compact P hext I

variable (R : Chart)

theorem sourceCost_comparison
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (I : Finset (Index R.n)) :
    |GibbsSpatialComparison.sourceCost R.r R.hamiltonian (patch R I)-
      GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (patch R I)| ≤
      comparisonConstant*varianceBudget R*I.card := by
  let H := (zeroProfile R).hamiltonian
  let T := patch R univ
  let F := patch R I
  have hH : ContDiff ℝ 2 H := (zeroProfile R).smooth.of_le (by norm_num)
  have hT : ContDiff ℝ 2 T := (patch_smooth R univ).of_le (by norm_num)
  have hF : ContDiff ℝ 2 F := (patch_smooth R I).of_le (by norm_num)
  let g : (ℝ×ℝ)→ℝ := fun p => GibbsSpatialComparison.freeEnergy R.r
    (GibbsSpatialComparison.perturbedHamiltonian H T F p)
  have hg : ContDiff ℝ 2 g := GibbsSpatialComparison.contDiff_freeEnergy_perturbedHamiltonian
    R.radius_pos H T F hH hT hF
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |fderiv ℝ (fderiv ℝ g) (s,t) (1,0) (0,1)| ≤
        comparisonConstant*varianceBudget R*I.card := by
    rw [GibbsSpatialComparison.hessian_freeEnergy_perturbedHamiltonian R.radius_pos H T F hH hT hF]
    have he := rectangle_hamiltonian R I hs ht
    change (rectangle R I hs ht).hamiltonian=GibbsSpatialComparison.perturbedHamiltonian H T F (s,t) at he
    rw [←he]
    exact Profile.covariance_total_patch (rectangle R I hs ht) hext I
  have h:=abs_four_point_increment_le g (0,0) (1,0) (0,1)
    (fun s hs t ht=>hg.contDiffAt) (by
      intro s hs t ht
      simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,zero_add,add_zero] using hb s hs t ht)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  change |g (1,1)-g (1,0)-g (0,1)+g (0,0)|≤_ at h
  have he00 : GibbsSpatialComparison.perturbedHamiltonian H T F (0,0)=H := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he01 : GibbsSpatialComparison.perturbedHamiltonian H T F (0,1)=H-F := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he10 : GibbsSpatialComparison.perturbedHamiltonian H T F (1,0)=H+T := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he11 : GibbsSpatialComparison.perturbedHamiltonian H T F (1,1)=H+T-F := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  dsimp only [g] at h
  rw [he00,he01,he10,he11] at h
  have he : |GibbsSpatialComparison.sourceCost R.r (H+T) F-GibbsSpatialComparison.sourceCost R.r H F|=
      |GibbsSpatialComparison.freeEnergy R.r (H+T-F)-GibbsSpatialComparison.freeEnergy R.r (H+T)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H| := by
    unfold GibbsSpatialComparison.sourceCost
    rw [show (GibbsSpatialComparison.freeEnergy R.r (H+T)-GibbsSpatialComparison.freeEnergy R.r (H+T-F))-
      (GibbsSpatialComparison.freeEnergy R.r H-GibbsSpatialComparison.freeEnergy R.r (H-F))=
      -(GibbsSpatialComparison.freeEnergy R.r (H+T-F)-GibbsSpatialComparison.freeEnergy R.r (H+T)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H) by ring,abs_neg]
  rw [←he] at h
  simpa only [H,T,F,oneProfile_add R] using h

/-- Both probability normalizers are retained. The quadratic reference keeps
its full constant and linear terms, so the source mean is not discarded. -/
theorem normalized_source_comparison
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (I : Finset (Index R.n)) :
    |Real.log (∫B,Real.exp (patch R I B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R I B) ∂(zeroProfile R).law)| ≤
      comparisonConstant*varianceBudget R*I.card := by
  have h := sourceCost_comparison R hext I
  rw [GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos R.hamiltonian (patch R I)
      R.smooth.continuous (patch_smooth R I).continuous,
    GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos (zeroProfile R).hamiltonian (patch R I)
      (zeroProfile R).smooth.continuous (patch_smooth R I).continuous] at h
  exact h

def comparisonCoefficient : ℝ := comparisonConstant*remainderCoefficient
lemma comparisonCoefficient_nonneg : 0≤comparisonCoefficient :=
  mul_nonneg comparisonConstant_nonneg remainderCoefficient_pos.le

theorem fixed_chart_source_comparison
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (I : Finset (Index R.n)) :
    |Real.log (∫B,Real.exp (patch R I B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R I B) ∂(zeroProfile R).law)|≤
      comparisonCoefficient*(1+R.p)^6*I.card/R.β := by
  have hh:=normalized_source_comparison R hext I
  convert! hh using 1
  unfold comparisonCoefficient varianceBudget
  ring

def actualPatch (I : Finset (Index R.n)) (A : R.region→Vector) : ℝ :=
  ∑f∈I,WilsonThermalRemainders.factorRemainder R.n R.β R.α R.retained f
    (freezeCoordinates R.region R.exterior A)

lemma actualPatch_eq_patch (I : Finset (Index R.n)) (hr : R.r≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (A : R.region→Vector) (hA : ‖A‖≤R.r) : actualPatch R I A=patch R I A := by
  have hn:=norm_freezeCoordinates_le R.region R.exterior A (by linarith [R.cutoff_pos])
    (hA.trans hr) hext
  unfold actualPatch patch
  apply sum_congr rfl
  intro f _
  change remainder (localTerm R.n R.β R.α R.retained f)
    (restriction R.n f (freezeCoordinates R.region R.exterior A))=
    productCutoff R.cutoff (restriction R.n f (freezeCoordinates R.region R.exterior A))*_
  rw [productCutoff_one R.cutoff_pos _
    ((restriction_norm R.n f (freezeCoordinates R.region R.exterior A)).trans hn),one_mul]

lemma integral_actualPatch_eq (I : Finset (Index R.n)) (hr : R.r≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (H : (R.region→Vector)→ℝ) :
    (∫A,Real.exp (actualPatch R I A) ∂((volume.restrict (Metric.ball 0 R.r)).tilted (fun A=>-H A)))=
      ∫A,Real.exp (patch R I A) ∂((volume.restrict (Metric.ball 0 R.r)).tilted (fun A=>-H A)) := by
  apply integral_congr_ae
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
  rw [actualPatch_eq_patch R I hr hext A
    ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<R.r).le)]

theorem primitive_source_comparison
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (hr : R.r≤R.cutoff/2) (hthermal : R.p/Real.sqrt R.β≤R.cutoff/2)
    (I : Finset (Index R.n)) :
    |Real.log (∫A,Real.exp (actualPatch R I A)
      ∂((volume.restrict (Metric.ball 0 R.r)).tilted
        (fun A=>-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
          (freezeCoordinates R.region R.exterior A))))-
      Real.log (∫A,Real.exp (actualPatch R I A) ∂(zeroProfile R).law)|≤
      comparisonCoefficient*(1+R.p)^6*I.card/R.β := by
  have hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2:=fun i hi=>(hext i hi).trans hthermal
  rw [←R.law_eq_primitive hr hb]
  have h1 : (∫A,Real.exp (actualPatch R I A) ∂R.law)=∫A,Real.exp (patch R I A) ∂R.law:=
    integral_actualPatch_eq R I hr hb R.hamiltonian
  have h0 : (∫A,Real.exp (actualPatch R I A) ∂(zeroProfile R).law)=
      ∫A,Real.exp (patch R I A) ∂(zeroProfile R).law:=
    integral_actualPatch_eq R I hr hb (zeroProfile R).hamiltonian
  rw [h1,h0]
  exact fixed_chart_source_comparison R hext I

theorem fixed_chart_patch_comparison
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (T : Finset (RootIndex R.n)) :
    |Real.log (∫B,Real.exp (patch R (touching R T) B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R (touching R T) B) ∂(zeroProfile R).law)|≤
      (68*comparisonCoefficient)*(1+R.p)^6*T.card/R.β := by
  have hh:=fixed_chart_source_comparison R hext (touching R T)
  apply hh.trans
  have hb:=mul_le_mul_of_nonneg_left
    (show ((touching R T).card:ℝ)≤68*T.card by exact_mod_cast touching_card R T)
    (show 0≤comparisonCoefficient*(1+R.p)^6/R.β by
      positivity [comparisonCoefficient_nonneg,R.coupling])
  convert! hb using 1 <;> ring

def fixedThreshold (p : ℝ) : ℝ := max 1 (max (thermalThreshold 4 p)
  ((2*p/completionRadius)^2))

lemma fixedThreshold_margin {p β : ℝ} (hp : 0≤p) (hβ : fixedThreshold p≤β) :
    p/Real.sqrt β≤completionRadius/2 := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0<β:=by linarith only [hβ1]
  have hs : (2*p/completionRadius)^2≤β:=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hh : 2*p/completionRadius≤Real.sqrt β:=
    (Real.le_sqrt (by positivity [completionRadius_pos]) hβ0.le).mpr hs
  have hc:=(div_le_iff₀ completionRadius_pos).mp hh
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [show p/Real.sqrt β*2=(2*p)/Real.sqrt β by ring]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr (by nlinarith only [hc])

def fixedChart {p β α : ℝ} (hp : 0≤p) (hβ : fixedThreshold p≤β)
    (hα4 : 4≤α) (hα8 : α≤8) (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector) : Chart where
  n:=n
  β:=β
  α:=α
  p:=p
  retained:=V
  coupling:=(le_max_left _ _).trans hβ
  width_lower:=hα4
  width_upper:=hα8
  thermal_nonneg:=hp
  thermal:=(le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  curvature:=hV
  cutoff:=completionRadius
  cutoff_pos:=completionRadius_pos
  cutoff_le:=le_rfl
  r:=completionRadius/2
  radius_pos:=by positivity [completionRadius_pos]
  region:=S
  exterior:=ξ

theorem fixed_primitive_source_comparison {p β α : ℝ} (hp : 0≤p)
    (hβ : fixedThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector)
    (hext : ∀i∉S,‖ξ i‖≤p/Real.sqrt β) (I : Finset (Index n)) :
    let R:=fixedChart hp hβ hα4 hα8 n V hV S ξ
    |Real.log (∫A,Real.exp (actualPatch R I A)
      ∂((volume.restrict (Metric.ball 0 (completionRadius/2))).tilted
        (fun A=>-WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))))-
      Real.log (∫A,Real.exp (actualPatch R I A) ∂(zeroProfile R).law)|≤
      comparisonCoefficient*(1+p)^6*I.card/β := by
  exact primitive_source_comparison (fixedChart hp hβ hα4 hα8 n V hV S ξ)
    hext le_rfl (fixedThreshold_margin hp hβ) I

end Mettapedia.QuantumTheory.YangMills.WilsonRegularThermalComparison
