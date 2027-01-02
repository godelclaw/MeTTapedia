/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceLocality
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
/-!
# Contact terms of the constructed Wilson conditional reference

The physical Wilson contact and the pair second-action contacts are explicit
bilinear forms. Differentiated connectors contribute both mixed terms and their
product. Each has a volume- and reference-index-independent spatial row bound
proportional to the actual fine plaquette curvature. One supported-pair matrix
estimate pays the connector length and support multiplicity for both families.

The based chord and its mixed local derivative bound are shared with reference
coercivity. Coincident coordinates and all local rotation frames are included.
These estimates concern the constructed reference, not a current generated law.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Metric WithLp
open scoped Classical Quaternion InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceContacts
open WilsonConditionalReferenceCoercivity
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedResolvent SU2WilsonAveragedConditionalLocality SU2WilsonAveragedRegional
open WilsonCurvatureTransport WilsonConditionalSources WilsonConditionalThird
open WilsonConditionalReferenceLocality WilsonConditionalCenter WilsonConditionalReference
open WilsonKineticLocality WilsonKineticReference
open Mettapedia.ProbabilityTheory.LocalConvexity

/-! ## Physical Wilson contacts -/

lemma physicalChord_depends (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (p : Plaquette 4 (doubleIndex n)) :
    _root_.DependsOn (physicalChord n V p) {i | i∈factorSupport n 0 (.inl p)} := by
  classical
  intro X Y h
  have he : (fun a : Fin 4=>rootedChart n V X (linkAt p a))=
      (fun a : Fin 4=>rootedChart n V Y (linkAt p a)) := by
    funext a
    change rootedSection n V (fun i=>expChart (X i)) (linkAt p a)=
      rootedSection n V (fun i=>expChart (Y i)) (linkAt p a)
    apply rootedSection_depends
    intro i hi
    apply congrArg expChart
    apply h i
    simp only [factorSupport,fineSupport,finestSupport,Finset.mem_biUnion]
    exact ⟨linkAt p a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,hi⟩
  exact congrArg (fun f : Fin 4 → SU2=>quaternion (holonomy f)-1) he

lemma physicalChord_second_norm (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (physicalChord n V p) B‖≤144 := by
  have hc : ContDiffAt ℝ 2 (fun X : Tangent n => quaternion (holonomy (fun a => rootedChart n V X (linkAt p a)))) B :=
    by
      have hh : ContDiffAt ℝ 2 (fun X : Tangent n=>physicalChord n V p X+1) B :=
        ((contDiff_physicalChord n V p).add (contDiff_const (c:=(1:ℍ)))).contDiffAt.of_le (by simp)
      simpa only [physicalChord,sub_add_cancel] using hh
  have he : physicalChord n V p=(fun X : Tangent n => quaternion (holonomy (fun a => rootedChart n V X (linkAt p a))))-(fun _ => (1:ℍ)) := rfl
  rw [he,iteratedFDeriv_sub_apply hc contDiffAt_const,iteratedFDeriv_const_of_ne (by norm_num : (2:ℕ)≠0),Pi.zero_apply,sub_zero]
  simpa only [show (12:ℝ)^2=144 by norm_num] using rooted_plaquette_jet_bound n V B hB p 2

attribute [local irreducible] projectSupport factorSupport physicalChord in
lemma physicalChord_second_local (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (physicalChord n V p) B ![A,A]‖≤
      144*∑ i∈factorSupport n 0 (.inl p),‖A i‖^2 := by
  let S : Finset (RootIndex n) := factorSupport n 0 (.inl p)
  let P : Tangent n →L[ℝ] Tangent n := projectSupport n S
  let F : Tangent n → ℍ := physicalChord n V p
  have he : F=F ∘ P := by
    funext X
    apply physicalChord_depends n V p
    intro i hi
    change i∈S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 2 F B=(iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _=iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 2 f B) he
      _=_ := P.iteratedFDeriv_comp_right (contDiff_physicalChord n V p) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := @ContinuousMultilinearMap.le_opNorm ℝ (Fin 2)
    (fun _ : Fin 2 => Tangent n) ℍ inferInstance
    (fun _ => (inferInstance : NormedAddCommGroup (Tangent n)).toSeminormedAddCommGroup)
    (fun _ => inferInstance)
    Quaternion.instNormedAddCommGroupReal.toSeminormedAddCommGroup
    inferInstance inferInstance
    (iteratedFDeriv ℝ 2 F (P B)) (fun i : Fin 2 => P (![A,A] i))
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp := projectSupport_square n S A
  rw [sq] at hp
  exact hh.trans (mul_le_mul (physicalChord_second_norm n V (P B) hPB p) hp (by positivity) (by norm_num))

def physicalContact (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n) :
    Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  ∑ p : Plaquette 4 (doubleIndex n),
    fderiv ℝ (fderiv ℝ (fun X : Tangent n => ⟪physicalChord n V p B,physicalChord n V p X⟫_ℝ)) B

lemma physicalContact_apply (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n) :
    physicalContact n V B A C=∑ p : Plaquette 4 (doubleIndex n),
      ⟪physicalChord n V p B,fderiv ℝ (fderiv ℝ (physicalChord n V p)) B A C⟫_ℝ := by
  unfold physicalContact
  simp only [_root_.sum_apply]
  apply sum_congr rfl
  intro p _
  let L : ℍ →L[ℝ] ℝ := innerSL ℝ (physicalChord n V p B)
  have hh := L.iteratedFDeriv_comp_left (x:=B) (f:=physicalChord n V p)
    ((contDiff_physicalChord n V p).contDiffAt.of_le (by simp : (2:ℕ∞ω)≤ω)) le_rfl
  have he := congrArg (fun K : (Tangent n) [×2]→L[ℝ] ℝ => K ![A,C]) hh
  change fderiv ℝ (fderiv ℝ (L ∘ physicalChord n V p)) B A C=_
  rw [show (fderiv ℝ (fderiv ℝ (L ∘ physicalChord n V p)) B A C)=
      iteratedFDeriv ℝ 2 (L ∘ physicalChord n V p) B ![A,C] by
        simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]]
  rw [hh]
  change ⟪physicalChord n V p B,iteratedFDeriv ℝ 2 (physicalChord n V p) B ![A,C]⟫_ℝ=_
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]

lemma physicalContact_symmetric (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n) :
    physicalContact n V B A C=physicalContact n V B C A := by
  unfold physicalContact
  simp only [_root_.sum_apply]
  apply sum_congr rfl
  intro p _
  have hc : ContDiffAt ℝ 2 (fun X : Tangent n => ⟪physicalChord n V p B,physicalChord n V p X⟫_ℝ) B :=
    (contDiff_const.inner ℝ (contDiff_physicalChord n V p)).contDiffAt.of_le (by simp)
  exact (hc.isSymmSndFDerivAt (by norm_num)).eq A C

lemma physicalContact_bound (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ) :
    |physicalContact n V B A A|≤9648*θ*mass A := by
  rw [physicalContact_apply]
  calc
    _≤∑ p : Plaquette 4 (doubleIndex n),|⟪physicalChord n V p B,
      fderiv ℝ (fderiv ℝ (physicalChord n V p)) B A A⟫_ℝ| := abs_sum_le_sum_abs _ _
    _≤∑ p : Plaquette 4 (doubleIndex n),θ*(144*∑ i∈factorSupport n 0 (.inl p),‖A i‖^2) := by
      apply sum_le_sum
      intro p _
      apply (abs_real_inner_le_norm _ _).trans
      have hh := physicalChord_second_local n V B A hB p
      simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
      exact mul_le_mul (hF p) hh (norm_nonneg _) hθ
    _=144*θ*(∑ p : Plaquette 4 (doubleIndex n),∑ i∈factorSupport n 0 (.inl p),‖A i‖^2) := by simp only [mul_sum];ring
    _≤144*θ*(67*mass A) := by
      have hh := selected_support_sum_le n univ (fun i=>‖A i‖^2) (fun i=>sq_nonneg ‖A i‖)
      simpa only [mass] using mul_le_mul_of_nonneg_left hh (show 0≤144*θ by positivity)
    _=_ := by ring

lemma physicalContact_range (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (i k : RootIndex n) (hd : 4<dist (rootOrigin n i) (rootOrigin n k)) (u v : Vector) :
    physicalContact n V B (Pi.single i u) (Pi.single k v)=0 := by
  unfold physicalContact
  simp only [_root_.sum_apply]
  apply sum_eq_zero
  intro p _
  let F (X : Tangent n) := ⟪physicalChord n V p B,physicalChord n V p X⟫_ℝ
  have hdep : _root_.DependsOn F {j | j∈factorSupport n 0 (.inl p)} := by
    intro X Y h
    exact congrArg (fun q : ℍ=>⟪physicalChord n V p B,q⟫_ℝ) (physicalChord_depends n V p h)
  have hc : ContDiffAt ℝ 2 F B := (contDiff_const.inner ℝ (contDiff_physicalChord n V p)).contDiffAt.of_le (by simp)
  rcases factor_separates n i k hd (.inl p) with hi | hk
  · rw [(hc.isSymmSndFDerivAt (by norm_num)).eq]
    exact hessian_single_eq_zero_of_dependsOn hdep hi u B (Pi.single k v) hc
  · exact hessian_single_eq_zero_of_dependsOn hdep hk v B (Pi.single i u) hc

open SU2WilsonAveragedGaussianAnalytic

def physicalContactMatrix (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  bilinearMatrix n (physicalContact n V B) e

lemma physicalContactMatrix_hermitian (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) : (physicalContactMatrix n V B e).IsHermitian :=
  bilinearMatrix_hermitian n _ (physicalContact_symmetric n V B) e

lemma physicalContactMatrix_entry_bound (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖physicalContactMatrix n V B e ia ka‖≤
      if dist (rootOrigin n ia.1) (rootOrigin n ka.1)≤4 then 2*9648*θ else 0 := by
  simp only [physicalContactMatrix,bilinearMatrix,Complex.norm_real,Real.norm_eq_abs]
  split_ifs with hd
  · have hh := bilinear_single_bound (physicalContact n V B)
      (show 0≤9648*θ by positivity) (physicalContact_symmetric n V B)
      (fun A=>physicalContact_bound n V B A hB hθ hF) ia.1 ka.1
      (e ia.1 (unitFrame ia.2)) (e ka.1 (unitFrame ka.2))
    simpa only [LinearIsometryEquiv.norm_map,unitFrame_norm,mul_one,mul_assoc] using hh
  · rw [physicalContact_range n V B ia.1 ka.1 (lt_of_not_ge hd),abs_zero]

def physicalContactRowBudget : ℝ :=
  294*9648*Real.exp (4*(precisionRowRate+1))*exponentialVolumeBound 4 1

lemma physicalContactMatrix_weighted_row (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖physicalContactMatrix n V B e ia ka‖)≤physicalContactRowBudget*θ := by
  have hC : 0≤2*9648*θ := by positivity
  have ht (ka : RootIndex n×Fin 3) :
      Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
        ‖physicalContactMatrix n V B e ia ka‖≤
      (2*9648*θ*Real.exp (4*(precisionRowRate+1)))*
        Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
    have h := mul_le_mul_of_nonneg_left
      (physicalContactMatrix_entry_bound n V B hB hθ hF e ia ka)
      (Real.exp_pos (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))).le
    apply h.trans
    split_ifs with hd
    · have he : Real.exp (precisionRowRate*dist (rootOrigin n ia.1) (rootOrigin n ka.1))≤
          Real.exp (4*(precisionRowRate+1))*Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hd (show 0≤precisionRowRate+1 by positivity [precisionRowRate_pos])
        nlinarith only [hh]
      exact (mul_le_mul_of_nonneg_right he hC).trans_eq (by ring)
    · simp only [mul_zero]
      positivity
  have hm : (∑ ka : RootIndex n×Fin 3,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)))≤
      147*exponentialVolumeBound 4 1 := by
    have h := root_weight_sum n ia.1 (by norm_num : (0:ℝ)<1)
    simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,←Finset.mul_sum]
    change 3*(∑ k : RootIndex n,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n k)))≤_
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3 by norm_num)
    convert! hh using 1
    · simp only [rootOrigin,neg_mul,one_mul]
    · ring
  calc
    _≤∑ ka : RootIndex n×Fin 3,
      (2*9648*θ*Real.exp (4*(precisionRowRate+1)))*
        Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1)) := sum_le_sum (fun ka _ => ht ka)
    _=(2*9648*θ*Real.exp (4*(precisionRowRate+1)))*
        (∑ ka : RootIndex n×Fin 3,Real.exp (-dist (rootOrigin n ia.1) (rootOrigin n ka.1))) := by rw [mul_sum]
    _≤(2*9648*θ*Real.exp (4*(precisionRowRate+1)))*
        (147*exponentialVolumeBound 4 1) := mul_le_mul_of_nonneg_left hm (by positivity)
    _=_ := by unfold physicalContactRowBudget;ring

open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedHessian

lemma finePlaquetteMark_eq_chord_inner (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (p : Plaquette 4 (doubleIndex n)) (X : Tangent n) :
    finePlaquetteMark n 0 V p X=(1/2:ℝ)*⟪physicalChord n V p X,physicalChord n V p X⟫_ℝ := by
  let u := holonomy (fun a=>rootedChart n V X (linkAt p a))
  have hh := WilsonKineticCompletion.inner_chord u u
  simp only [mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one,sub_zero] at hh
  change SU2WilsonBlockIntegration.potential u=(1/2:ℝ)*⟪WilsonKineticCompletion.chord u,WilsonKineticCompletion.chord u⟫_ℝ
  linarith only [hh]

lemma finePlaquetteMark_hessian_contact (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    fderiv ℝ (fderiv ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X)) B A A=
      ‖fderiv ℝ (physicalChord n V p) B A‖^2+
        ⟪physicalChord n V p B,fderiv ℝ (fderiv ℝ (physicalChord n V p)) B A A⟫_ℝ := by
  let f (t : ℝ) := physicalChord n V p (B+t • A)
  have hc : ContDiff ℝ 2 (physicalChord n V p) := (contDiff_physicalChord n V p).of_le (by simp)
  have hfc : ContDiff ℝ 2 f := hc.comp (contDiff_const.add (contDiff_id.smul_const A))
  have hd : deriv f 0=fderiv ℝ (physicalChord n V p) B A := by
    have hr : HasDerivAt (fun t : ℝ=>B+t • A) A 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const A).const_add B
    have hh : HasFDerivAt (physicalChord n V p) (fderiv ℝ (physicalChord n V p) B) (B+(0:ℝ) • A) := by
      simpa only [zero_smul,add_zero] using ((hc.differentiable (by norm_num)).differentiableAt (x:=B)).hasFDerivAt
    exact (hh.comp_hasDerivAt 0 hr).deriv
  have hdd : deriv (deriv f) 0=fderiv ℝ (fderiv ℝ (physicalChord n V p)) B A A :=
    deriv2_ray_at hc.contDiffAt A
  have hp := deriv2_ray_at (((contDiff_finePlaquetteMark n 0 V p).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt (x:=B)) A
  rw [←hp]
  have he : (fun t : ℝ=>finePlaquetteMark n 0 V p (B+t • A))=
      (fun t=>(1/2:ℝ)*⟪f t,f t⟫_ℝ) := funext (fun t=>finePlaquetteMark_eq_chord_inner n V p (B+t • A))
  rw [he,deriv2_const_mul,(hasDerivAt_deriv_inner hfc hfc).deriv,hd,hdd]
  simp only [f,zero_smul,add_zero,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ (physicalChord n V p)) B A A)]
  ring

lemma selectedEnergy_hessian_contact (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (selectedEnergy n V univ)) B A A=
      physicalDerivativeMass n V B A+physicalContact n V B A A := by
  rw [hessian_selectedEnergy,physicalContact_apply]
  simp only [finePlaquetteMark_hessian_contact,sum_add_distrib]
  rfl

/-! ## Shared support and weighted-row estimates -/

lemma pairRootSupport_diameter (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (i k : RootIndex n)
    (hi : i∈pairRootSupport n p y z) (hk : k∈pairRootSupport n p y z) :
    dist (rootOrigin n i) (rootOrigin n k)≤
      4*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)) := by
  have h1 := pairRootSupport_distance_le n p y z i hi
  have h2 := pairRootSupport_distance_le n p y z k hk
  change dist (rootOrigin n i) (projectLink n 1 (p.1,(0:Fin 4)))≤_ at h1
  change dist (rootOrigin n k) (projectLink n 1 (p.1,(0:Fin 4)))≤_ at h2
  have ht := dist_triangle (rootOrigin n i) (projectLink n 1 (p.1,(0:Fin 4))) (rootOrigin n k)
  rw [dist_comm (projectLink n 1 (p.1,(0:Fin 4)))] at ht
  linarith only [h1,h2,ht]

lemma pair_matrix_weighted_entry (n j : ℕ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (M : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ)
    {θ η : ℝ} (hθ : 0≤θ) (hη : 0≤η)
    (hM : ∀ ia ka : RootIndex n×Fin 3,‖M ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 else 0)
    (ia ka : RootIndex n×Fin 3) :
    Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*‖M ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*lengthWeightedMajorant (4*η) j p y z 2 else 0 := by
  have hh := mul_le_mul_of_nonneg_left (hM ia ka)
    (Real.exp_pos (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))).le
  apply hh.trans
  split_ifs with hi
  · have hd := mul_le_mul_of_nonneg_left (pairRootSupport_diameter n p y z ia.1 ka.1 hi.1 hi.2) hη
    have he := Real.exp_le_exp.mpr hd
    have hM : 0≤(9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hθ) (WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _)
    exact (mul_le_mul_of_nonneg_right he hM).trans_eq (by
      unfold lengthWeightedMajorant
      rw [show η*(4*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)))=
        (4*η)*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)) by ring]
      ring)
  · simp only [mul_zero,le_refl]

lemma pair_matrix_weighted_row (n j : ℕ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (M : Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ)
    {θ η : ℝ} (hθ : 0≤θ) (hη : 0≤η)
    (hM : ∀ ia ka : RootIndex n×Fin 3,‖M ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 else 0)
    (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*‖M ia ka‖)≤
      if ia.1∈pairRootSupport n p y z then
        (27*θ)*lengthWeightedMajorant (4*η) j p y z 3 else 0 := by
  have hh := sum_le_sum (fun ka (_ : ka∈(univ:Finset (RootIndex n×Fin 3)))=>
    pair_matrix_weighted_entry n j p y z M hθ hη hM ia ka)
  apply hh.trans
  have he : (∑ ka : RootIndex n×Fin 3,
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*lengthWeightedMajorant (4*η) j p y z 2 else 0)=
      if ia.1∈pairRootSupport n p y z then
        (27*θ)*(lengthWeightedMajorant (4*η) j p y z 2*(pairRootSupport n p y z).card) else 0 := by
    by_cases hi : ia.1∈pairRootSupport n p y z
    · rw [Fintype.sum_prod_type]
      simp only [hi,true_and,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,ite_true]
      simp only [mul_ite,mul_zero]
      rw [Finset.sum_ite_mem]
      simp only [Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
      ring
    · simp [hi]
  rw [he]
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hθ)
    have hcard : ((pairRootSupport n p y z).card:ℝ)≤(pairEdges p y z).card := by
      exact_mod_cast pairRootSupport_card_le n p y z
    exact (mul_le_mul_of_nonneg_left hcard (lengthWeightedMajorant_nonneg _ _ _ _ _ _)).trans
      (lengthWeightedMajorant_mul_card_le (4*η) j p y z 2)
  · exact le_refl _

private lemma weighted_sum_rows {ι κ τ : Type*} [Fintype κ]
    (s : Finset τ) (A : τ → ι → κ → ℂ) (i : ι) (w : κ → ℝ) (hw : ∀ k,0≤w k) :
    (∑ k,w k*‖∑ f∈s,A f i k‖)≤∑ f∈s,∑ k,w k*‖A f i k‖ := by
  calc
    _≤∑ k,w k*(∑ f∈s,‖A f i k‖) := sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw k))
    _=∑ k,∑ f∈s,w k*‖A f i k‖ := by simp only [mul_sum]
    _=_ := sum_comm

def pairActionContactRowBudget : ℝ :=
  162*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 4

lemma pair_matrices_weighted_row (n j : ℕ)
    (M : Plaquette 4 (doubleIndex n) → Site 4 (doubleIndex n) → Site 4 (doubleIndex n) →
      Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ)
    {θ η : ℝ} (hθ : 0≤θ) (hη : 0≤η) (hηsmall : η≤factorDecayRate/256)
    (hM : ∀ p y z ia ka,‖M p y z ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 else 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),M p y z ia ka‖)≤
        pairActionContactRowBudget*θ := by
  let w (ka : RootIndex n×Fin 3) := Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))
  have hw (ka : RootIndex n×Fin 3) : 0≤w ka := (Real.exp_pos _).le
  have hrow (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
      (∑ ka : RootIndex n×Fin 3,w ka*‖M p y z ia ka‖)≤
        if ia.1∈pairRootSupport n p y z then (27*θ)*lengthWeightedMajorant (4*η) j p y z 3 else 0 :=
    pair_matrix_weighted_row n j p y z (M p y z) hθ hη (hM p y z) ia
  have hsum : (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      if ia.1∈pairRootSupport n p y z then lengthWeightedMajorant (4*η) j p y z 3 else 0)≤
        6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 4 := by
    have hh := selected_pair_support_sum_of_incidence n T
      (fun p y z=>lengthWeightedMajorant (4*η) j p y z 3)
      (fun _ _ _=>lengthWeightedMajorant_nonneg _ _ _ _ _ _)
      (fun i=>if ia.1=i then (1:ℝ) else 0) (fun i=>by split_ifs <;> norm_num)
      (fun edge=>lengthWeighted_incidence_le (doubleIndex n) j edge 3 (by linarith only [hηsmall]))
    simpa only [Finset.sum_ite_eq,mem_univ,ite_true,mul_ite,mul_one,mul_zero] using hh
  calc
    _≤∑ p∈T,∑ ka : RootIndex n×Fin 3,w ka*‖∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),M p y z ia ka‖ :=
      weighted_sum_rows T (fun p ia ka=>∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),M p y z ia ka) ia w hw
    _≤∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ ka : RootIndex n×Fin 3,w ka*‖∑ z : Site 4 (doubleIndex n),M p y z ia ka‖ :=
      sum_le_sum (fun p _=>weighted_sum_rows univ (fun y ia ka=>∑ z : Site 4 (doubleIndex n),M p y z ia ka) ia w hw)
    _≤∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),∑ ka : RootIndex n×Fin 3,w ka*‖M p y z ia ka‖ :=
      sum_le_sum (fun p _=>sum_le_sum (fun y _=>weighted_sum_rows univ (fun z=>M p y z) ia w hw))
    _≤∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      if ia.1∈pairRootSupport n p y z then (27*θ)*lengthWeightedMajorant (4*η) j p y z 3 else 0 :=
      sum_le_sum (fun p _=>sum_le_sum (fun y _=>sum_le_sum (fun z _=>hrow p y z)))
    _=(27*θ)*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      if ia.1∈pairRootSupport n p y z then lengthWeightedMajorant (4*η) j p y z 3 else 0) := by
        simp only [mul_sum,mul_ite,mul_zero]
    _≤(27*θ)*(6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 4) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hθ)
    _=_ := by unfold pairActionContactRowBudget;ring

/-! ## Pair second-action contacts -/

lemma basedChord_norm (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    {θ : ℝ} (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) :
    ‖basedChord n V p y B‖≤θ := by
  unfold basedChord
  rw [basedPlaquette,WilsonKineticCompletion.conjugate_chord,(SU2WilsonAveragedKernel.frame _ _).norm_map]
  exact hF (y,p.2)

def pairedSecond (n : ℕ) (f : Tangent n → ℍ) (B : Tangent n) (q : ℍ) :
    Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Tangent n) ℍ ℝ) (innerSL ℝ q)).comp
    (fderiv ℝ (fderiv ℝ f) B)

@[simp] lemma pairedSecond_apply (n : ℕ) (f : Tangent n → ℍ) (B A C : Tangent n) (q : ℍ) :
    pairedSecond n f B q A C=⟪q,fderiv ℝ (fderiv ℝ f) B A C⟫_ℝ := rfl

lemma pairedSecond_symmetric (n : ℕ) (f : Tangent n → ℍ) (B : Tangent n) (q : ℍ)
    (hf : ContDiffAt ℝ 2 f B) (A C : Tangent n) :
    pairedSecond n f B q A C=pairedSecond n f B q C A := by
  simp only [pairedSecond_apply]
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq A C]

def pairActionContact (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  ((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z) •
    (pairedSecond n (basedChord n V p y) B (basedChord n V p z B)+
      pairedSecond n (basedChord n V p z) B (basedChord n V p y B))

lemma pairActionContact_apply (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    pairActionContact n j V B p y z A C=
      ((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z)*
        (⟪basedChord n V p z B,fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A C⟫_ℝ+
          ⟪basedChord n V p y B,fderiv ℝ (fderiv ℝ (basedChord n V p z)) B A C⟫_ℝ) := by
  simp only [pairActionContact, smul_apply, _root_.add_apply, smul_eq_mul, pairedSecond_apply]

lemma pairActionContact_symmetric (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    pairActionContact n j V B p y z A C=pairActionContact n j V B p y z C A := by
  rw [pairActionContact_apply,pairActionContact_apply]
  have hy : ContDiffAt ℝ 2 (basedChord n V p y) B := ((contDiff_basedChord n V p.1 (y,p.2)).of_le (by simp)).contDiffAt
  have hz : ContDiffAt ℝ 2 (basedChord n V p z) B := ((contDiff_basedChord n V p.1 (z,p.2)).of_le (by simp)).contDiffAt
  rw [(hy.isSymmSndFDerivAt (by norm_num)).eq A C,(hz.isSymmSndFDerivAt (by norm_num)).eq A C]

lemma pairActionContact_local (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |pairActionContact n j V B p y z A C|≤
      (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*
        ‖projectSupport n (pairRootSupport n p y z) A‖*‖projectSupport n (pairRootSupport n p y z) C‖ := by
  let a : ℝ := 2*(connectorLength p.1 y:ℝ)+4
  let b : ℝ := 2*(connectorLength p.1 z:ℝ)+4
  let M : ℝ := ‖projectSupport n (pairRootSupport n p y z) A‖*‖projectSupport n (pairRootSupport n p y z) C‖
  have ha : 0≤a := by dsimp only [a];positivity
  have hb : 0≤b := by dsimp only [b];positivity
  have hM : 0≤M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hy : ‖fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A C‖≤18*a^2*M := by
    simpa only [M,a,mul_assoc] using basedChord_hessian_mixed n V B A C hB p y z
  have hz : ‖fderiv ℝ (fderiv ℝ (basedChord n V p z)) B A C‖≤18*b^2*M := by
    simpa only [M,b,pairRootSupport_swap n p z y,mul_assoc] using basedChord_hessian_mixed n V B A C hB p z y
  have hy0 := basedChord_norm n V B hF p y
  have hz0 := basedChord_norm n V B hF p z
  let I : ℝ := ⟪basedChord n V p z B,fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A C⟫_ℝ+
    ⟪basedChord n V p y B,fderiv ℝ (fderiv ℝ (basedChord n V p z)) B A C⟫_ℝ
  have hI : |I|≤18*θ*(a^2+b^2)*M := by
    have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hz0 hy (norm_nonneg _) hθ)
    have h2 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hy0 hz (norm_nonneg _) hθ)
    exact (abs_add_le _ _).trans (by nlinarith only [h1,h2])
  have hp : a^2+b^2≤(a+b)^2 := by nlinarith only [mul_nonneg ha hb]
  have hI' : |I|≤18*θ*(a+b)^2*M := hI.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hM)
  rw [pairActionContact_apply]
  change |((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z)*I|≤_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _≤|WilsonKineticResponse.pairCoefficient j p y z| *|I| := by
      nlinarith only [mul_nonneg (abs_nonneg (WilsonKineticResponse.pairCoefficient j p y z)) (abs_nonneg I)]
    _≤(‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z‖)*(18*θ*(a+b)^2*M) :=
      mul_le_mul (WilsonKineticResponse.abs_pairCoefficient_le j p y z) hI' (abs_nonneg I) (by positivity)
    _=_ := by dsimp only [WilsonKineticResponse.pairJetMajorant,a,b,M];ring

lemma pairActionContact_single (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (i k : RootIndex n) (u v : Vector) :
    |pairActionContact n j V B p y z (Pi.single i u) (Pi.single k v)|≤
      if i∈pairRootSupport n p y z ∧ k∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*‖u‖*‖v‖ else 0 := by
  have hh := pairActionContact_local n j V B (Pi.single i u) (Pi.single k v) hB hθ hF p y z
  rw [WilsonBoundaryScoreForcing.projectSupport_single,WilsonBoundaryScoreForcing.projectSupport_single] at hh
  by_cases hi : i∈pairRootSupport n p y z <;> by_cases hk : k∈pairRootSupport n p y z
  all_goals simpa only [hi,hk,and_self,and_false,false_and,ite_true,ite_false,Pi.norm_single,norm_zero,mul_zero,zero_mul] using hh

lemma pairActionContact_matrix_entry (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖bilinearMatrix n (pairActionContact n j V B p y z) e ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 else 0 := by
  have hh := pairActionContact_single n j V B hB hθ hF p y z ia.1 ka.1
    (e ia.1 (unitFrame ia.2)) (e ka.1 (unitFrame ka.2))
  simpa only [bilinearMatrix,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map,unitFrame_norm,mul_one] using hh

def pairActionContacts (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),pairActionContact n j V B p y z

lemma pairActionContacts_symmetric (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    pairActionContacts n j V B T A C=pairActionContacts n j V B T C A := by
  simp only [pairActionContacts,_root_.sum_apply,pairActionContact_symmetric n j V B A C]

def pairActionContactsMatrix (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  bilinearMatrix n (pairActionContacts n j V B T) e

lemma pairActionContactsMatrix_hermitian (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    (pairActionContactsMatrix n j V B T e).IsHermitian :=
  bilinearMatrix_hermitian n _ (fun A C=>pairActionContacts_symmetric n j V B A C T) e

lemma pairActionContactsMatrix_entry (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (ia ka : RootIndex n×Fin 3) :
    pairActionContactsMatrix n j V B T e ia ka=
      ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        bilinearMatrix n (pairActionContact n j V B p y z) e ia ka := by
  simp only [pairActionContactsMatrix,bilinearMatrix,pairActionContacts,_root_.sum_apply,Complex.ofReal_sum]

lemma pairActionContactsMatrix_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ η : ℝ} (hθ : 0≤θ) (hη : 0≤η) (hηsmall : η≤factorDecayRate/256)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖pairActionContactsMatrix n j V B T e ia ka‖)≤pairActionContactRowBudget*θ := by
  simp_rw [pairActionContactsMatrix_entry]
  exact pair_matrices_weighted_row n j
    (fun p y z=>bilinearMatrix n (pairActionContact n j V B p y z) e)
    hθ hη hηsmall (fun p y z ia ka=>pairActionContact_matrix_entry n j V B hB hθ hF p y z e ia ka) T ia

lemma basedChord_ray_deriv (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) :
    deriv (fun t : ℝ=>basedChord n V p y (B+t • A)) 0=fderiv ℝ (basedChord n V p y) B A := by
  have hc : DifferentiableAt ℝ (basedChord n V p y) B :=
    ((contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp)).differentiableAt
  have ht : HasDerivAt (fun t : ℝ=>B+t • A) A 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const A).const_add B
  have hf : HasFDerivAt (basedChord n V p y) (fderiv ℝ (basedChord n V p y) B) (B+(0:ℝ) • A) := by
    simpa only [zero_smul,add_zero] using hc.hasFDerivAt
  exact (hf.comp_hasDerivAt 0 ht).deriv

lemma pairTerm_hessian_contact (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    fderiv ℝ (fderiv ℝ (fun X : Tangent n=>WilsonKineticResponse.pairTerm j p y z (rootedChart n V X))) B A A=
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪fderiv ℝ (basedChord n V p y) B A,fderiv ℝ (basedChord n V p z) B A⟫_ℝ+
      pairActionContact n j V B p y z A A := by
  let f (t : ℝ) := basedChord n V p y (B+t • A)
  let g (t : ℝ) := basedChord n V p z (B+t • A)
  have hcf : ContDiff ℝ 2 (basedChord n V p y) := (contDiff_basedChord n V p.1 (y,p.2)).of_le (by simp)
  have hcg : ContDiff ℝ 2 (basedChord n V p z) := (contDiff_basedChord n V p.1 (z,p.2)).of_le (by simp)
  have hf : ContDiff ℝ 2 f := hcf.comp (contDiff_const.add (contDiff_id.smul_const A))
  have hg : ContDiff ℝ 2 g := hcg.comp (contDiff_const.add (contDiff_id.smul_const A))
  have hdf : deriv f 0=fderiv ℝ (basedChord n V p y) B A := basedChord_ray_deriv n V B A p y
  have hdg : deriv g 0=fderiv ℝ (basedChord n V p z) B A := basedChord_ray_deriv n V B A p z
  have hddf : deriv (deriv f) 0=fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A A := deriv2_ray_at hcf.contDiffAt A
  have hddg : deriv (deriv g) 0=fderiv ℝ (fderiv ℝ (basedChord n V p z)) B A A := deriv2_ray_at hcg.contDiffAt A
  have hp := deriv2_ray_at (((contDiff_pairTerm n j V p y z).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt (x:=B)) A
  rw [←hp]
  change deriv (deriv (fun t : ℝ=>((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z)*⟪f t,g t⟫_ℝ)) 0=_
  rw [deriv2_const_mul,(hasDerivAt_deriv_inner hf hg).deriv,hdf,hdg,hddf,hddg,pairActionContact_apply]
  simp only [f,g,zero_smul,add_zero]
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A A)]
  ring

lemma pairDerivative_gram (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    (∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪fderiv ℝ (basedChord n V p y) B A,fderiv ℝ (basedChord n V p z) B A⟫_ℝ)=
      ∑ b : Bool,‖fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A‖^2 := by
  let L (y : Site 4 (doubleIndex n)) (b : Bool) : ℝ := factorCoefficient n j p b y
  have hd (b : Bool) : fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A=
      ∑ y : Site 4 (doubleIndex n),L y b • fderiv ℝ (basedChord n V p y) B A := by
    have hh : HasFDerivAt (fun X : Tangent n=>row j (rootedChart n V X) p b)
        (∑ y : Site 4 (doubleIndex n),L y b • fderiv ℝ (basedChord n V p y) B) B := by
      apply HasFDerivAt.fun_sum
      intro y _
      exact (((contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul (L y b)
    have he := congrArg (fun D : Tangent n →L[ℝ] ℍ=>D A) hh.fderiv
    simpa only [_root_.sum_apply,smul_apply] using he
  have hg := Mettapedia.Analysis.IsometricGramCertificate.form_gram L
    (fun y=>fderiv ℝ (basedChord n V p y) B A)
  simp only [Mettapedia.Analysis.IsometricGramCertificate.form,Fintype.sum_bool,L,factorCoefficient,
    Bool.false_eq_true,ite_false,ite_true] at hg
  simp only [hd,Fintype.sum_bool,L,factorCoefficient,Bool.false_eq_true,ite_false,ite_true]
  convert hg using 1
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  unfold WilsonKineticResponse.pairCoefficient
  ring

lemma pairEnergy_hessian_contact (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (pairEnergy n j V T)) B A A=
      (∑ p∈T,∑ b : Bool,‖fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A‖^2)+
        pairActionContacts n j V B T A A := by
  have hh := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,A]) (iteratedFDeriv_pairEnergy n j V T B 2)
  simp only [_root_.sum_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    pairTerm_hessian_contact,sum_add_distrib] at hh
  rw [hh]
  simp only [pairDerivative_gram,pairActionContacts,_root_.sum_apply]

/-! ## Differentiated connector corrections -/

lemma physicalChord_norm_derivative (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    ‖fderiv ℝ (physicalChord n V p) B A‖≤4*‖A‖ := by
  rw [physicalDerivative_eq_blocks]
  calc
    _≤∑ i : RootIndex n,‖physicalBlock n V B p i (A i)‖ := norm_sum_le _ _
    _≤∑ i : RootIndex n,‖physicalBlock n V B p i‖*‖A i‖ := sum_le_sum (fun _ _=>ContinuousLinearMap.le_opNorm _ _)
    _≤∑ i : RootIndex n,‖physicalBlock n V B p i‖*‖A‖ :=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (norm_le_pi_norm A i) (ContinuousLinearMap.opNorm_nonneg (physicalBlock n V B p i)))
    _=(∑ i : RootIndex n,‖physicalBlock n V B p i‖)*‖A‖ := by rw [sum_mul]
    _≤4*‖A‖ := mul_le_mul_of_nonneg_right (physicalBlock_row n V B p) (norm_nonneg _)

lemma physicalChord_pair_depends (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (X Y : Tangent n) (h : ∀ i∈pairRootSupport n p y z,X i=Y i) :
    physicalChord n V (y,p.2) X=physicalChord n V (y,p.2) Y := by
  have he : (fun a : Fin 4=>rootedChart n V X (linkAt (y,p.2) a))=
      (fun a : Fin 4=>rootedChart n V Y (linkAt (y,p.2) a)) := by
    funext a
    apply rootedSection_depends
    intro i hi
    apply congrArg expChart
    apply h i
    exact mem_biUnion.mpr ⟨linkAt (y,p.2) a,
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)),hi⟩
  exact congrArg (fun f : Fin 4 → SU2=>quaternion (holonomy f)-1) he

private lemma first_projection (n : ℕ) (S : Finset (RootIndex n)) (F : Tangent n → ℍ)
    (hc : Differentiable ℝ F) (hdep : ∀ X Y : Tangent n,(∀ i∈S,X i=Y i)→F X=F Y)
    (B : Tangent n) :
    fderiv ℝ F B=(fderiv ℝ F (projectSupport n S B)).comp (projectSupport n S) := by
  let P := projectSupport n S
  have he : F=F ∘ P := by
    funext X
    apply hdep
    intro i hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  calc
    _=fderiv ℝ (F ∘ P) B := congrArg (fun f=>fderiv ℝ f B) he
    _=_ := by rw [fderiv_comp B (hc.differentiableAt) P.differentiableAt,P.fderiv]

lemma transportedDerivative_pair_bound (n : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖transportedDerivative n V B A p.1 (y,p.2)‖≤
      4*‖projectSupport n (pairRootSupport n p y z) A‖ := by
  rw [transportedDerivative_norm]
  have hd := first_projection n (pairRootSupport n p y z) (physicalChord n V (y,p.2))
    ((contDiff_physicalChord n V (y,p.2)).differentiable (by simp))
    (physicalChord_pair_depends n V p y z) B
  rw [hd,ContinuousLinearMap.comp_apply]
  exact physicalChord_norm_derivative n V _ _ (y,p.2)

lemma basedChord_first_local (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖fderiv ℝ (basedChord n V p y) B A‖≤
      (6*(2*(connectorLength p.1 y:ℝ)+4))*‖projectSupport n (pairRootSupport n p y z) A‖ := by
  let P := projectSupport n (pairRootSupport n p y z)
  have hd := first_projection n (pairRootSupport n p y z) (basedChord n V p y)
    ((contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp))
    (basedChord_root_depends n V p y z) B
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hh := WilsonConditionalReference.basedChord_response n V (P B) hPB p.1 (y,p.2) 1
  rw [norm_iteratedFDeriv_one] at hh
  have hh' : ‖fderiv ℝ (basedChord n V p y) (P B)‖≤6*(2*(connectorLength p.1 y:ℝ)+4) := by
    exact hh.trans_eq (by ring)
  rw [hd,ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hh' (norm_nonneg _))

def transportedL (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) : Tangent n →L[ℝ] ℍ :=
  (SU2WilsonAveragedKernel.frame (WilsonKineticReference.connector (rootedChart n V B) p.1 y)
    (WilsonKineticReference.connector (rootedChart n V B) p.1 y)).toContinuousLinearMap.comp
      (fderiv ℝ (physicalChord n V (y,p.2)) B)

lemma transportedL_apply (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) :
    transportedL n V B p y A=transportedDerivative n V B A p.1 (y,p.2) := by
  change SU2WilsonAveragedKernel.frame
      (WilsonKineticReference.connector (rootedChart n V B) p.1 y)
      (WilsonKineticReference.connector (rootedChart n V B) p.1 y)
      (fderiv ℝ (physicalChord n V (y,p.2)) B A)=_
  rw [SU2WilsonAveragedKernel.frame_apply,SU2WilsonAveragedLinearization.quaternion_inv_star]
  rfl

def connectorL (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) : Tangent n →L[ℝ] ℍ :=
  fderiv ℝ (basedChord n V p y) B-transportedL n V B p y

lemma connectorL_apply (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) :
    connectorL n V B p y A=connectorContact n V B A p.1 (y,p.2) := by
  rw [connectorL,_root_.sub_apply,transportedL_apply]
  have hh := basedChord_fderiv n V B A p.1 (y,p.2)
  change fderiv ℝ (basedChord n V p y) B A=_ at hh
  rw [hh,add_sub_cancel_left]

def connectorPair (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  WilsonKineticResponse.pairCoefficient j p y z •
    ((innerSL ℝ).bilinearComp (fderiv ℝ (basedChord n V p y) B) (fderiv ℝ (basedChord n V p z) B)-
      (innerSL ℝ).bilinearComp (transportedL n V B p y) (transportedL n V B p z))

lemma connectorPair_apply (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    connectorPair n j V B p y z A C=WilsonKineticResponse.pairCoefficient j p y z*
      (⟪fderiv ℝ (basedChord n V p y) B A,fderiv ℝ (basedChord n V p z) B C⟫_ℝ-
        ⟪transportedL n V B p y A,transportedL n V B p z C⟫_ℝ) := by
  simp only [connectorPair, smul_apply, _root_.sub_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

lemma connectorPair_three_terms (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    connectorPair n j V B p y z A C=WilsonKineticResponse.pairCoefficient j p y z*
      (⟪connectorL n V B p y A,transportedL n V B p z C⟫_ℝ+
        ⟪transportedL n V B p y A,connectorL n V B p z C⟫_ℝ+
          ⟪connectorL n V B p y A,connectorL n V B p z C⟫_ℝ) := by
  rw [connectorPair_apply]
  have hy : fderiv ℝ (basedChord n V p y) B A=transportedL n V B p y A+connectorL n V B p y A := by simp [connectorL]
  have hz : fderiv ℝ (basedChord n V p z) B C=transportedL n V B p z C+connectorL n V B p z C := by simp [connectorL]
  rw [hy,hz,inner_add_left,inner_add_right,inner_add_right]
  ring

lemma connectorPair_local (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |connectorPair n j V B p y z A C|≤
      (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*
        ‖projectSupport n (pairRootSupport n p y z) A‖*‖projectSupport n (pairRootSupport n p y z) C‖ := by
  let a : ℝ := 2*(connectorLength p.1 y:ℝ)+4
  let b : ℝ := 2*(connectorLength p.1 z:ℝ)+4
  let PA := ‖projectSupport n (pairRootSupport n p y z) A‖
  let PC := ‖projectSupport n (pairRootSupport n p y z) C‖
  have hy := connectorContact_pair_norm n V B A hB hθ hF p y z
  have hz := connectorContact_pair_norm n V B C hB hθ hF p z y
  rw [←connectorL_apply] at hy hz
  rw [pairRootSupport_swap n p z y] at hz
  have hT := transportedDerivative_pair_bound n V B A p y z
  rw [←transportedL_apply] at hT
  have hD : ‖fderiv ℝ (basedChord n V p z) B C‖≤6*b*PC := by
    simpa only [b,PC,pairRootSupport_swap n p z y] using basedChord_first_local n V B C hB p z y
  have he : ⟪fderiv ℝ (basedChord n V p y) B A,fderiv ℝ (basedChord n V p z) B C⟫_ℝ-
      ⟪transportedL n V B p y A,transportedL n V B p z C⟫_ℝ=
        ⟪connectorL n V B p y A,fderiv ℝ (basedChord n V p z) B C⟫_ℝ+
          ⟪transportedL n V B p y A,connectorL n V B p z C⟫_ℝ := by
    simp only [connectorL,_root_.sub_apply,inner_sub_left,inner_sub_right]
    ring
  have hI : |⟪fderiv ℝ (basedChord n V p y) B A,fderiv ℝ (basedChord n V p z) B C⟫_ℝ-
      ⟪transportedL n V B p y A,transportedL n V B p z C⟫_ℝ|≤
        θ*(36*(connectorLength p.1 y:ℝ)*b+24*(connectorLength p.1 z:ℝ))*PA*PC := by
    rw [he]
    have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hy hD (norm_nonneg _) (by positivity))
    have h2 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hT hz (norm_nonneg _) (by positivity))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [PA,PC];ring))
  have hpoly : 36*(connectorLength p.1 y:ℝ)*b+24*(connectorLength p.1 z:ℝ)≤18*(a+b)^2 := by
    dsimp only [a,b]
    have hpos : 0≤72*(connectorLength p.1 y:ℝ)^2+72*(connectorLength p.1 z:ℝ)^2+
        72*(connectorLength p.1 y:ℝ)*(connectorLength p.1 z:ℝ)+432*(connectorLength p.1 y:ℝ)+
        552*(connectorLength p.1 z:ℝ)+1152 := by positivity
    nlinarith only [hpos]
  rw [connectorPair_apply,abs_mul]
  apply (mul_le_mul (WilsonKineticResponse.abs_pairCoefficient_le j p y z)
    (hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly hθ) (norm_nonneg _)) (norm_nonneg _))) (abs_nonneg _) (by positivity)).trans_eq
  dsimp only [WilsonKineticResponse.pairJetMajorant,a,b,PA,PC]
  ring

lemma connectorPair_single (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (i k : RootIndex n) (u v : Vector) :
    |connectorPair n j V B p y z (Pi.single i u) (Pi.single k v)|≤
      if i∈pairRootSupport n p y z ∧ k∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*‖u‖*‖v‖ else 0 := by
  have hh := connectorPair_local n j V B (Pi.single i u) (Pi.single k v) hB hθ hF p y z
  rw [WilsonBoundaryScoreForcing.projectSupport_single,WilsonBoundaryScoreForcing.projectSupport_single] at hh
  by_cases hi : i∈pairRootSupport n p y z <;> by_cases hk : k∈pairRootSupport n p y z
  all_goals simpa only [hi,hk,and_self,and_false,false_and,ite_true,ite_false,Pi.norm_single,norm_zero,mul_zero,zero_mul] using hh

lemma connectorPair_matrix_entry (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia ka : RootIndex n×Fin 3) :
    ‖bilinearMatrix n (connectorPair n j V B p y z) e ia ka‖≤
      if ia.1∈pairRootSupport n p y z ∧ ka.1∈pairRootSupport n p y z then
        (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2 else 0 := by
  have hh := connectorPair_single n j V B hB hθ hF p y z ia.1 ka.1
    (e ia.1 (unitFrame ia.2)) (e ka.1 (unitFrame ka.2))
  simpa only [bilinearMatrix,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map,unitFrame_norm,mul_one] using hh

def connectorPairs (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : Tangent n →L[ℝ] Tangent n →L[ℝ] ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),connectorPair n j V B p y z

lemma connectorPair_swap (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    connectorPair n j V B p y z A C=connectorPair n j V B p z y C A := by
  rw [connectorPair_apply,connectorPair_apply]
  rw [real_inner_comm (fderiv ℝ (basedChord n V p y) B A),
    real_inner_comm (transportedL n V B p y A)]
  unfold WilsonKineticResponse.pairCoefficient
  ring

lemma connectorPairs_symmetric (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    connectorPairs n j V B T A C=connectorPairs n j V B T C A := by
  simp only [connectorPairs,_root_.sum_apply]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  exact connectorPair_swap n j V B A C p z y

def connectorPairsMatrix (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    Matrix (RootIndex n×Fin 3) (RootIndex n×Fin 3) ℂ :=
  bilinearMatrix n (connectorPairs n j V B T) e

lemma connectorPairsMatrix_hermitian (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) :
    (connectorPairsMatrix n j V B T e).IsHermitian :=
  bilinearMatrix_hermitian n _ (fun A C=>connectorPairs_symmetric n j V B A C T) e

lemma connectorPairsMatrix_entry (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector)
    (ia ka : RootIndex n×Fin 3) :
    connectorPairsMatrix n j V B T e ia ka=
      ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        bilinearMatrix n (connectorPair n j V B p y z) e ia ka := by
  simp only [connectorPairsMatrix,bilinearMatrix,connectorPairs,_root_.sum_apply,Complex.ofReal_sum]

lemma connectorPairsMatrix_weighted_row (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ η : ℝ} (hθ : 0≤θ) (hη : 0≤η) (hηsmall : η≤factorDecayRate/256)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (e : RootIndex n → Vector ≃ₗᵢ[ℝ] Vector) (ia : RootIndex n×Fin 3) :
    (∑ ka : RootIndex n×Fin 3,Real.exp (η*dist (rootOrigin n ia.1) (rootOrigin n ka.1))*
      ‖connectorPairsMatrix n j V B T e ia ka‖)≤pairActionContactRowBudget*θ := by
  simp_rw [connectorPairsMatrix_entry]
  exact pair_matrices_weighted_row n j
    (fun p y z=>bilinearMatrix n (connectorPair n j V B p y z) e)
    hθ hη hηsmall (fun p y z ia ka=>connectorPair_matrix_entry n j V B hB hθ hF p y z e ia ka) T ia

lemma transported_pair_gram (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) :
    (∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪transportedL n V B p y A,transportedL n V B p z A⟫_ℝ)=
      ∑ b : Bool,‖transportedRow n j V B A p b‖^2 := by
  let L (y : Site 4 (doubleIndex n)) (b : Bool) : ℝ := factorCoefficient n j p b y
  have hg := Mettapedia.Analysis.IsometricGramCertificate.form_gram L
    (fun y=>transportedL n V B p y A)
  simp only [Mettapedia.Analysis.IsometricGramCertificate.form,Fintype.sum_bool,L,factorCoefficient,
    Bool.false_eq_true,ite_false,ite_true] at hg
  simp only [Fintype.sum_bool,transportedRow,factorCoefficient,Bool.false_eq_true,ite_false,ite_true]
  simp_rw [←transportedL_apply]
  convert hg using 1
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  unfold WilsonKineticResponse.pairCoefficient
  ring

lemma connectorPairs_quadratic (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    connectorPairs n j V B T A A=
      (∑ p∈T,∑ b : Bool,‖fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A‖^2)-
        (∑ p∈T,∑ b : Bool,‖transportedRow n j V B A p b‖^2) := by
  simp only [connectorPairs,_root_.sum_apply,connectorPair_apply,mul_sub,sum_sub_distrib,
    pairDerivative_gram,transported_pair_gram]

lemma pairEnergy_hessian_transported (n j : ℕ) (V : SU2WilsonAveragedBlock.Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (pairEnergy n j V T)) B A A=
      (∑ p∈T,∑ b : Bool,‖transportedRow n j V B A p b‖^2)+
        pairActionContacts n j V B T A A+connectorPairs n j V B T A A := by
  rw [pairEnergy_hessian_contact,connectorPairs_quadratic]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceContacts
