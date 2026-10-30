/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSources
import Mettapedia.QuantumTheory.YangMills.WilsonCycleSecondResponse

/-!
# Self-bounding Wilson sources in the actual conditional law

For a selected sum F of the primitive fine Wilson plaquette energies,
`(D F(B)[A])^2 <= 48 * F(B) * mass(A)` at every rooted chart point B.
The retained field is arbitrary. The proof uses the global quaternion
chord bound for the SU(2) exponential, the ordered four-link holonomy,
and the six plaquettes incident to a physical link in four dimensions.
No support cardinality, volume or number of colour coordinates enters
this constant.

Under the actual positive physical source tilt, the normalized conditional
law on the unchanged fixed chart satisfies

`Var(F_P) <= 96 / (beta * centerGap) * E(F_P)`.

The source set T and tested set P may differ. The kernel's field-dependent
normalizer and logarithmic Haar Jacobian remain in the Hamiltonian.
The hypotheses are `4 <= alpha <= 8`, regular retained plaquette chords
at most `p / sqrt beta`, `beta >= 4 * thermalThreshold 4 p`, and
`0 <= t <= sourceRate`. These thresholds precede the spatial volume and
retained background. The stronger temperature threshold pays convexity
on the enclosing coordinate box needed for the existing variance theorem;
it does not shrink the normalized chart.

This is a primitive one-step regular-chart estimate. Convexity for actual
generated actions, normalized bad-region reconstruction and interfaces,
and the unconditioned signed marginal reserve remain separate obligations.
No gap for the forward Wilson law, spatial decay, or repeated nonlinear
integration theorem is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceVariance
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional
open SU2WilsonBlockIntegration SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedCurvature WilsonConditionalKinetic WilsonConditionalCenter
open WilsonConditionalSources WilsonCycleResponse WilsonCycleSecondResponse
open WilsonFlatKineticElimination (rootJet)
open WilsonConditionalCoercivity
open Mettapedia.ProbabilityTheory.LocalConvexity

lemma rootCoordinateL_norm (n : ℕ) (e : Link 4 (doubleIndex n)) (A : Tangent n) :
    ‖rootCoordinateL n e A‖=rootedAmplitude n (fun i=>‖A i‖) e := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  all_goals simp only [rootCoordinateL_apply,rootJet,rootedExtension,rootedAmplitude,
    Equiv.symm_apply_apply]
  · simp only [vectorL.map_zero,norm_zero]
  · simp only [vectorL_imaginary]
  · split_ifs
    · simp only [vectorL.map_zero,norm_zero]
    · simp only [vectorL_imaginary]

lemma rootCoordinateL_mass (n : ℕ) (A : Tangent n) :
    (∑ e : Link 4 (doubleIndex n),‖rootCoordinateL n e A‖^2)=mass A := by
  simp only [rootCoordinateL_norm]
  exact rootedAmplitude_mass n (fun i=>‖A i‖)

lemma rootedChart_chord_le (n : ℕ) (V : Field n) (X Y : Tangent n)
    (e : Link 4 (doubleIndex n)) :
    ‖quaternion (rootedChart n V X e)-quaternion (rootedChart n V Y e)‖≤
      ‖rootCoordinateL n e (X-Y)‖ := by
  rw [rootedChart_word_form,rootedChart_word_form]
  simp only [quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]
  simpa only [map_sub] using expChart_chord_global (rootCoordinateL n e X) (rootCoordinateL n e Y)

lemma plaquette_chord_le (n : ℕ) (V : Field n) (X Y : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) :
    ‖quaternion (holonomy (fun i=>rootedChart n V X (linkAt p i)))-
      quaternion (holonomy (fun i=>rootedChart n V Y (linkAt p i)))‖≤
      ∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) (X-Y)‖ := by
  have h := norm_product4_sub_le
    (oriented (fun i=>quaternion (rootedChart n V X (linkAt p i))))
    (oriented (fun i=>quaternion (rootedChart n V Y (linkAt p i))))
    (fun i=>by rw [norm_oriented,norm_quaternion])
    (fun i=>by rw [norm_oriented,norm_quaternion])
  rw [product4_oriented,product4_oriented] at h
  simp only [norm_oriented_sub] at h
  exact h.trans (Finset.sum_le_sum (fun i _=>rootedChart_chord_le n V X Y (linkAt p i)))

lemma plaquette_speed_le (n : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) :
    ‖deriv (fun t : ℝ=>quaternion (holonomy (fun i=>rootedChart n V (B+t • A) (linkAt p i)))) 0‖≤
      ∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖ := by
  let c : NNReal := ⟨∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖,
    Finset.sum_nonneg (fun i _=>norm_nonneg _)⟩
  have hl : LipschitzWith c (fun t : ℝ=>quaternion (holonomy
      (fun i=>rootedChart n V (B+t • A) (linkAt p i)))) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm,dist_eq_norm]
    have he : (B+t • A)-(B+s • A)=(t-s) • A := by module
    calc
      _≤∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) ((B+t • A)-(B+s • A))‖ :=
        plaquette_chord_le n V _ _ p
      _=c*‖t-s‖ := by
        simp only [he,map_smul,norm_smul,←Finset.mul_sum]
        change ‖t-s‖*(∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖)=_
        exact mul_comm _ _
  exact norm_deriv_le_of_lipschitz hl


local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

private lemma potential_derivative_bound {f : ℝ → SU2}
    (hf : ContDiff ℝ 2 (fun t=>quaternion (f t))) {a : ℝ}
    (h : ‖deriv (fun t=>quaternion (f t)) 0‖≤a) :
    |deriv (fun t=>potential (f t)) 0|≤‖quaternion (f 0)-1‖*a := by
  have hu := unit_first_inner hf (fun t=>norm_quaternion _)
  have hd := (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)
  have he := (realCLM.hasFDerivAt.comp_hasDerivAt 0 hd).const_sub 1
  have he' : HasDerivAt (fun t=>potential (f t))
      (-(deriv (fun t=>quaternion (f t)) 0).re) 0 := by
    convert! he using 1
    · funext t
      simp only [Thermal.potential_eq,scalar_eq_quaternion_re,Function.comp_apply,realCLM_apply]
  have hi := abs_real_inner_le_norm (quaternion (f 0)-1)
    (deriv (fun t=>quaternion (f t)) 0)
  rw [inner_sub_left,hu,inner_one,zero_sub] at hi
  rw [he'.deriv]
  exact hi.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma finePlaquetteMark_first_bound (n : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) :
    |fderiv ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X) B A|≤
      ‖quaternion (holonomy (fun i=>rootedChart n V B (linkAt p i)))-1‖*
        ∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖ := by
  let U (t : ℝ) := rootedChart n V (B+t • A)
  have hU (i : Fin 4) : ContDiff ℝ 2 (fun t=>quaternion (U t (linkAt p i))) := by
    have he : (fun t=>quaternion (U t (linkAt p i)))=
        fun t=>quaternion (expChart (rootCoordinateL n (linkAt p i) (B+t • A)))*
          quaternion (referenceLift V (linkAt p i)) := by
      funext t
      dsimp only [U]
      rw [rootedChart_word_form,quaternion_mul]
    rw [he]
    apply ContDiff.mul _ contDiff_const
    exact (contDiff_quaternion_expChart.comp
      ((rootCoordinateL n (linkAt p i)).contDiff.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))).of_le (by simp)
  have hQ : ContDiff ℝ 2 (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) := by
    simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
    exact (((hU 0).mul (hU 1)).mul
      ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU 2))).mul
        ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU 3))
  have hh := potential_derivative_bound hQ (plaquette_speed_le n V B A p)
  have hr : HasDerivAt (fun t : ℝ=>B+t • A) A 0 := by
    convert! (hasDerivAt_const 0 B).add ((hasDerivAt_id (0:ℝ)).smul_const A) using 1; simp
  have hF : DifferentiableAt ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X) B :=
    ((contDiff_finePlaquetteMark n 0 V p).differentiable (by simp)).differentiableAt
  have hF' : HasFDerivAt (fun X : Tangent n=>finePlaquetteMark n 0 V p X)
      (fderiv ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X) B) ((fun t : ℝ=>B+t • A) 0) := by
    simpa only [zero_smul,add_zero] using hF.hasFDerivAt
  have hd := hF'.comp_hasDerivAt 0 hr
  have heq : (fun t : ℝ=>finePlaquetteMark n 0 V p (B+t • A))=
      (fun t=>potential (holonomy (fun i=>U t (linkAt p i)))) := rfl
  change HasDerivAt (fun t=>finePlaquetteMark n 0 V p (B+t • A)) _ 0 at hd
  rw [heq] at hd
  rw [hd.deriv] at hh
  simpa only [U,zero_smul,add_zero] using hh

lemma selectedEnergy_nonneg (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) : 0≤selectedEnergy n V T B := by
  exact Finset.sum_nonneg (fun p _=>(potential_bounds _).1)

lemma selectedEnergy_gradient_square (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    (fderiv ℝ (selectedEnergy n V T) B A)^2≤48*selectedEnergy n V T B*mass A := by
  let a (p : Plaquette 4 (doubleIndex n)) :=
    ‖quaternion (holonomy (fun i=>rootedChart n V B (linkAt p i)))-1‖
  let b (p : Plaquette 4 (doubleIndex n)) := ∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖
  have hc (p : Plaquette 4 (doubleIndex n)) :
      DifferentiableAt ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X) B :=
    ((contDiff_finePlaquetteMark n 0 V p).differentiable (by simp)).differentiableAt
  have he : fderiv ℝ (selectedEnergy n V T) B A=
      ∑ p ∈ T,fderiv ℝ (fun X : Tangent n=>finePlaquetteMark n 0 V p X) B A := by
    unfold selectedEnergy
    rw [fderiv_fun_sum (fun p (_ : p∈T)=>hc p)]
    simp only [_root_.sum_apply]
  have hb : |fderiv ℝ (selectedEnergy n V T) B A|≤∑ p ∈ T,a p*b p := by
    rw [he]
    exact (abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun p _=>finePlaquetteMark_first_bound n V B A p))
  have hbs : (∑ p ∈ T,b p^2)≤24*mass A := by
    calc
      _≤∑ p ∈ T,4*(∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖^2) := by
        apply Finset.sum_le_sum
        intro p _
        simpa only [b,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin 4=>‖rootCoordinateL n (linkAt p i) A‖)
      _≤∑ p : Plaquette 4 (doubleIndex n),4*(∑ i : Fin 4,‖rootCoordinateL n (linkAt p i) A‖^2) :=
        Finset.sum_le_univ_sum_of_nonneg (fun p=>by positivity)
      _=24*mass A := by
        rw [←Finset.mul_sum,sum_linkAt_total (fun e=>‖rootCoordinateL n e A‖^2),rootCoordinateL_mass]
        ring
  have has : (∑ p ∈ T,a p^2)=2*selectedEnergy n V T B := by
    simp only [a,norm_quaternion_sub_one_sq,←Finset.mul_sum]
    rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T a b
  rw [has] at hCS
  have hs0 : 0≤∑ p ∈ T,a p*b p := by
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _=>norm_nonneg _))
  have hsquare := (sq_le_sq₀ (abs_nonneg _) hs0).mpr hb
  rw [sq_abs] at hsquare
  have hc := mul_le_mul_of_nonneg_left hbs (mul_nonneg (by norm_num : (0:ℝ)≤2) (selectedEnergy_nonneg n V T B))
  nlinarith only [hsquare,hCS,hc]


lemma selectedEnergy_gradient_basis_square (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) :
    (∑ i : RootIndex n × Fin 3,
      (fderiv ℝ (selectedEnergy n V T) B
        (Mettapedia.ProbabilityTheory.LogConcave.blockCoordinates (Pi.single i 1)))^2)≤
      48*selectedEnergy n V T B :=
  Mettapedia.ProbabilityTheory.LogConcave.sum_blockBasis_sq_le_of_apply_sq_le _
    (mul_nonneg (by norm_num) (selectedEnergy_nonneg n V T B))
    (fun A=>selectedEnergy_gradient_square n V T B A)

lemma twice_calibratedRadius_lt : 2*calibratedRadius<(1/66:ℝ) := by
  have hk : kineticRate 4≤1 := by
    rw [kineticRate]
    apply (div_le_one (by positivity)).mpr
    norm_num
    nlinarith only [Real.pi_gt_three]
  have hr := (le_div_iff₀ (by norm_num : (0:ℝ)<36*16777216)).mp
    (show calibratedRadius≤kineticRate 4/(36*16777216) from min_le_right _ _)
  linarith only [hr,hk]

lemma twice_calibratedRadius_le : 2*calibratedRadius≤(1/66:ℝ) := twice_calibratedRadius_lt.le

/-- The stronger temperature threshold pays the surrounding coordinate
box required by the product-ball variance theorem, without shrinking the
actual normalized conditional chart. -/
lemma hamiltonian_enlarged_chart_lower (n : ℕ) {α β p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 0<β)
    (hlarge : 4*thermalThreshold 4 p≤β) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤2*calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) :
    (β*centerGap)*mass A≤fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A A := by
  have hk := kineticRate_pos (by norm_num : (0:ℝ)<4)
  have hka := kineticRate_four_le hα4
  have hr0 := calibratedRadius_pos
  have hr := (le_div_iff₀ (by norm_num : (0:ℝ)<36*16777216)).mp
    (show calibratedRadius≤kineticRate 4/(36*16777216) from min_le_right _ _)
  have hαr := mul_le_mul_of_nonneg_left hα8 hr0.le
  have hR : 16777216*(1+α)*(2*calibratedRadius)≤kineticRate 4/2 := by
    nlinarith only [hr,hαr]
  have hsq : (1728*p/kineticRate 4)^2≤β := by
    have hh := (mul_le_mul_of_nonneg_left
      (le_max_left ((864*p/kineticRate 4)^2)
        (4*(4194304+64*Real.exp 2)/kineticRate 4)) (by norm_num : (0:ℝ)≤4)).trans hlarge
    convert! hh using 1; ring
  have hs := Real.sqrt_pos.mpr hβ
  have hs2 := Real.sq_sqrt hβ.le
  have hroot : 1728*p/kineticRate 4≤Real.sqrt β := by
    nlinarith only [hsq,hs2,hs,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1728) hp) hk.le,
      sq_nonneg (1728*p/kineticRate 4+Real.sqrt β)]
  have hcurv : 216*(p/Real.sqrt β)≤kineticRate 4/8 := by
    have hh := (div_le_iff₀ hk).mp hroot
    have hmul : 1728*p/Real.sqrt β≤kineticRate 4 :=
      (div_le_iff₀ hs).mpr (by nlinarith only [hh])
    have he : 1728*p/Real.sqrt β=8*(216*(p/Real.sqrt β)) := by ring
    rw [he] at hmul
    linarith only [hmul]
  have hbase : 4194304+64*Real.exp 2≤β*kineticRate 4/8 := by
    have hh := (mul_le_mul_of_nonneg_left
      (le_max_right ((864*p/kineticRate 4)^2)
        (4*(4194304+64*Real.exp 2)/kineticRate 4)) (by norm_num : (0:ℝ)≤4)).trans hlarge
    have hh' := (div_le_iff₀ hk).mp (show 16*(4194304+64*Real.exp 2)/kineticRate 4≤β by
      convert! hh using 1; ring)
    nlinarith only [hh',show 0<4194304+64*Real.exp 2 by positivity]
  have hraw := logHamiltonian_second_lower (by linarith only [hα4]) hβ.le n V B A
    (div_nonneg hp hs.le) (mul_nonneg (by norm_num) calibratedRadius_pos.le : 0≤2*calibratedRadius)
    twice_calibratedRadius_le hB hV
  have he := deriv2_ray_at (contDiffAt_hamiltonian n β α V B
    (mul_nonneg (by norm_num) calibratedRadius_pos.le : 0≤2*calibratedRadius) twice_calibratedRadius_le hB) A
  change _≤deriv (deriv (fun t : ℝ=>hamiltonian n β α V (B+t • A))) 0 at hraw
  rw [he] at hraw
  have hC : β*centerGap≤
      β*(kineticRate α-216*(p/Real.sqrt β)-16777216*(1+α)*(2*calibratedRadius))-
        (4194304+64*Real.exp 2) := by
    have h1 := mul_le_mul_of_nonneg_left hka hβ.le
    have h2 := mul_le_mul_of_nonneg_left hcurv hβ.le
    have h3 := mul_le_mul_of_nonneg_left hR hβ.le
    rw [centerGap]
    nlinarith only [h1,h2,h3,hbase]
  have hm : 0≤mass A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hC hm).trans (by
    simpa only [mass,SU2HaarLaplace.coordinateMass] using hraw)

lemma sourceHamiltonian_enlarged_chart_lower (n : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 0<β)
    (hlarge : 4*thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤2*calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (β*centerGap/2)*mass A≤fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B A A := by
  have hH := contDiffAt_hamiltonian n β α V B (mul_nonneg (by norm_num) calibratedRadius_pos.le : 0≤2*calibratedRadius)
    twice_calibratedRadius_le hB
  have hF : ContDiffAt ℝ 2 (selectedEnergy n V T) B :=
    ((contDiff_selectedEnergy n V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt
  have heq : sourceHamiltonian n β α V T t=
      hamiltonian n β α V-(fun X : Tangent n=>(t*β) • selectedEnergy n V T X) := rfl
  have he : fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B A A=
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A A-
        t*β*fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A A := by
    rw [heq]
    have hh := iteratedFDeriv_sub_apply hH (hF.const_smul (t*β))
    rw [iteratedFDeriv_const_smul_apply' (a:=t*β) hF] at hh
    have hc := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,A]) hh
    simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hc
  rw [he]
  have hb := hamiltonian_enlarged_chart_lower n hα4 hα8 hp hβ hlarge V B A hB hV
  have hsmall (i : RootIndex n) : ‖B i‖≤1 := (hB i).trans (twice_calibratedRadius_le.trans (by norm_num))
  have hf := (abs_le.mp (selectedEnergy_hessian_bound n V T B A hsmall)).2
  have hload : t*9648≤centerGap/4 := by
    have hC : (9648:ℝ)≤sourceCurvatureBudget := by
      unfold sourceCurvatureBudget
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num) centerRate_pos.le) rowBudget_pos.le)
    exact (mul_le_mul_of_nonneg_left hC ht0).trans
      ((mul_le_mul_of_nonneg_right ht sourceCurvatureBudget_pos.le).trans sourceRate_budget)
  have hm : 0≤mass A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hf (mul_nonneg ht0 hβ.le)
  have hl := mul_le_mul_of_nonneg_right hload (mul_nonneg hβ.le hm)
  have hp0 := mul_nonneg (mul_nonneg hβ.le centerGap_pos.le) hm
  nlinarith only [hb,hh,hl,hp0]


/-- Self-bounding physical-source variance under the actual normalized
regular conditional law, including its soft-kernel normalizer and Haar
Jacobian. The tested set need not be the set defining the tilt. -/
theorem source_selectedEnergy_variance_le (p : ℝ) (hp : 0≤p) {β α t : ℝ}
    (hβ : 0<β) (hlarge : 4*thermalThreshold 4 p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (ht0 : 0≤t) (ht : t≤sourceRate) (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T P : Finset (Plaquette 4 (doubleIndex n))) :
    _root_.ProbabilityTheory.variance (selectedEnergy n V P)
      ((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X=>-sourceHamiltonian n β α V T t X))≤
      (96/(β*centerGap))*(∫ X : Tangent n,selectedEnergy n V P X
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X=>-sourceHamiltonian n β α V T t X))) := by
  let H := sourceHamiltonian n β α V T t
  let F := selectedEnergy n V P
  have hH (X : Tangent n) (hX : ‖X‖<(1/66:ℝ)) : ContDiffAt ℝ 2 H X :=
    contDiffAt_sourceHamiltonian n β α V T t X (by norm_num : (0:ℝ)≤1/66) le_rfl
      (fun i=>(norm_le_pi_norm X i).trans hX.le)
  have hF : ContDiff ℝ 2 F := (contDiff_selectedEnergy n V P).of_le (by simp)
  have hh := Mettapedia.ProbabilityTheory.LogConcave.euclideanBlock_variance_le
    calibratedRadius_pos twice_calibratedRadius_lt H F (fun X=>48*F X) hH hF
    (contDiff_const.mul hF) (div_pos (mul_pos hβ centerGap_pos) (by norm_num : (0:ℝ)<2))
    (fun X hX A=>by
      exact sourceHamiltonian_enlarged_chart_lower n hα4 hα8 hp hβ hlarge ht0 ht V X A
        (fun i=>(norm_le_pi_norm X i).trans hX) hV T)
    (fun X _=>selectedEnergy_gradient_basis_square n V P X)
  rw [←Mettapedia.ProbabilityTheory.LogConcave.volume_restrict_closedBall_eq_ball
    (0 : Tangent n) calibratedRadius_pos.ne',integral_const_mul] at hh
  convert! hh using 1
  field_simp [hβ.ne',centerGap_pos.ne']
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceVariance
