import Mettapedia.Analysis.IsometricGramCertificate
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReserve
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference

/-!
# Coercivity of the constructed positive reference on a fixed regular chart

The exact squared nonlocal reference rows have a nonnegative Gram term.
Only their curvature contacts are charged to the negative Hessian budget.
Their depth-independent incidence estimates combine with the covariant
Wilson reserve, the full normalized integration kernel and the exact Haar
chart cost. One positive radius, curvature threshold and coupling floor
then give a counting-mass gap uniformly in volume and reference depth.
Selected reference sources up to one sixty-fourth retain a positive gap:
the reference coefficient is reduced, the kernel parameter is unchanged,
and the complementary positive energy is kept exactly.

These Hamiltonians contain the explicitly defined positive reference.
Matching the complete generated kinetic and winding terms, the fixed spatial
weight, sourced local partition ratios and normalized bad-region
reconstruction require further estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceCoercivity
open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian WilsonKineticReference
open WilsonConditionalReference WilsonKineticLocality WilsonConditionalThird
open SU2WilsonAveragedRegional

/-- The actual based plaquette chord in the rooted chart. -/
def basedChord (n : Nat) (V : Link 4 n → SU2)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) (X : Tangent n) : ℍ :=
  WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V X) p.1 (y,p.2))

theorem basedChord_root_depends (n : Nat) (V : Link 4 n → SU2)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n))
    (X Y : Tangent n) (h : ∀ i∈pairRootSupport n p y z,X i=Y i) :
    basedChord n V p y X=basedChord n V p y Y := by
  apply congrArg WilsonKineticCompletion.chord
  apply basedPlaquette_depends
  intro e he
  apply rootedSection_depends
  intro i hi
  exact congrArg expChart (h i (mem_biUnion.mpr ⟨e,mem_union_left _ he,hi⟩))

lemma basedChord_hessian_mixed (n : ℕ) (V : SU2WilsonAveragedBlock.Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖fderiv ℝ (fderiv ℝ (basedChord n V p y)) B A C‖≤
      (18*(2*(connectorLength p.1 y:ℝ)+4)^2)*
        ‖projectSupport n (pairRootSupport n p y z) A‖*‖projectSupport n (pairRootSupport n p y z) C‖ := by
  let S : Finset (RootIndex n) := pairRootSupport n p y z
  let P : Tangent n →L[ℝ] Tangent n := projectSupport n S
  let F : Tangent n → ℍ := basedChord n V p y
  have he : F=F ∘ P := by
    funext X
    apply basedChord_root_depends n V p y z
    intro i hi
    change i∈S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hc : ContDiff ℝ ω F := contDiff_basedChord n V p.1 (y,p.2)
  have hd : iteratedFDeriv ℝ 2 F B=
      (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _=iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun f=>iteratedFDeriv ℝ 2 f B) he
      _=_ := P.iteratedFDeriv_comp_right hc B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound : ‖iteratedFDeriv ℝ 2 F (P B)‖≤18*(2*(connectorLength p.1 y:ℝ)+4)^2 := by
    have h := WilsonConditionalReference.basedChord_response n V (P B) hPB p.1 (y,p.2) 2
    norm_num only [show (3:ℝ)^2=9 by norm_num] at h
    exact h.trans_eq (by ring)
  change ‖fderiv ℝ (fderiv ℝ F) B A C‖≤_
  rw [show fderiv ℝ (fderiv ℝ F) B A C=iteratedFDeriv ℝ 2 F B ![A,C] by
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]]
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := @ContinuousMultilinearMap.le_opNorm ℝ (Fin 2)
    (fun _ : Fin 2=>Tangent n) ℍ inferInstance
    (fun _=>(inferInstance : NormedAddCommGroup (Tangent n)).toSeminormedAddCommGroup)
    (fun _=>inferInstance) Quaternion.instNormedAddCommGroupReal.toSeminormedAddCommGroup
    inferInstance inferInstance (iteratedFDeriv ℝ 2 F (P B)) (fun i : Fin 2=>P (![A,C] i))
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hbound (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))

private theorem basedChord_hessian_local (n : Nat) (V : Link 4 n → SU2) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖iteratedFDeriv ℝ 2 (basedChord n V p y) B ![A,A]‖≤
      (18*(2*(connectorLength p.1 y:ℝ)+4)^2)*(∑ i∈pairRootSupport n p y z,‖A i‖^2) := by
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  calc
    _≤(18*(2*(connectorLength p.1 y:ℝ)+4)^2)*
      (‖projectSupport n (pairRootSupport n p y z) A‖*‖projectSupport n (pairRootSupport n p y z) A‖) := by
        simpa only [mul_assoc] using basedChord_hessian_mixed n V B A A hB p y z
    _≤_ := mul_le_mul_of_nonneg_left (by simpa only [←sq] using projectSupport_square n (pairRootSupport n p y z) A) (by positivity)

theorem pairRootSupport_swap (n : Nat) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) : pairRootSupport n p y z=pairRootSupport n p z y := by
  unfold pairRootSupport pairEdges
  rw [Finset.union_comm]

private def chordCurve (n : Nat) (V : Link 4 n → SU2) (p : Plaquette 4 (doubleIndex n))
    (y : Site 4 (doubleIndex n)) (B A : Tangent n) (t : ℝ) : ℍ := basedChord n V p y (B+t • A)

private theorem chordCurve_second_local (n : Nat) (V : Link 4 n → SU2)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    ‖deriv (deriv (chordCurve n V p y B A)) 0‖≤
      (18*(2*(connectorLength p.1 y:ℝ)+4)^2)*(∑ i∈pairRootSupport n p y z,‖A i‖^2) := by
  have hc : ContDiffAt ℝ 2 (basedChord n V p y) B :=
    ((contDiff_basedChord n V p.1 (y,p.2)).of_le (by simp)).contDiffAt
  have he := deriv2_ray_at hc A
  rw [show chordCurve n V p y B A=(fun t => basedChord n V p y (B+t • A)) from rfl,he]
  have h := basedChord_hessian_local n V B A hB p y z
  simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using h

private def pairContact (n j : Nat) (V : Link 4 n → SU2) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) : ℝ :=
  (1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z*
    (⟪deriv (deriv (chordCurve n V p y B A)) 0,chordCurve n V p z B A 0⟫_ℝ+
      ⟪chordCurve n V p y B A 0,deriv (deriv (chordCurve n V p z B A)) 0⟫_ℝ)

private theorem pairContact_bound (n j : Nat) (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt q i)))-1‖≤θ) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |pairContact n j V B A p y z|≤
      (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2) := by
  let a : ℝ := 2*(connectorLength p.1 y:ℝ)+4
  let b : ℝ := 2*(connectorLength p.1 z:ℝ)+4
  let M : ℝ := ∑ i∈pairRootSupport n p y z,‖A i‖^2
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hM : 0≤M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hy : ‖deriv (deriv (chordCurve n V p y B A)) 0‖≤18*a^2*M :=
    chordCurve_second_local n V p y z B A hB
  have hz : ‖deriv (deriv (chordCurve n V p z B A)) 0‖≤18*b^2*M := by
    simpa only [pairRootSupport_swap n p z y] using chordCurve_second_local n V p z y B A hB
  have hy0 : ‖chordCurve n V p y B A 0‖≤θ := by
    change ‖WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V (B+(0:ℝ) • A)) p.1 (y,p.2))‖≤θ
    rw [zero_smul,add_zero,basedPlaquette,WilsonKineticCompletion.conjugate_chord,
      (SU2WilsonAveragedKernel.frame _ _).norm_map]
    exact hF (y,p.2)
  have hz0 : ‖chordCurve n V p z B A 0‖≤θ := by
    change ‖WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V (B+(0:ℝ) • A)) p.1 (z,p.2))‖≤θ
    rw [zero_smul,add_zero,basedPlaquette,WilsonKineticCompletion.conjugate_chord,
      (SU2WilsonAveragedKernel.frame _ _).norm_map]
    exact hF (z,p.2)
  let I : ℝ := ⟪deriv (deriv (chordCurve n V p y B A)) 0,chordCurve n V p z B A 0⟫_ℝ+
    ⟪chordCurve n V p y B A 0,deriv (deriv (chordCurve n V p z B A)) 0⟫_ℝ
  have hI : |I|≤18*θ*(a^2+b^2)*M := by
    have h1 := (abs_real_inner_le_norm (deriv (deriv (chordCurve n V p y B A)) 0)
      (chordCurve n V p z B A 0)).trans (mul_le_mul hy hz0 (norm_nonneg _) (by positivity))
    have h2 := (abs_real_inner_le_norm (chordCurve n V p y B A 0)
      (deriv (deriv (chordCurve n V p z B A)) 0)).trans
        (mul_le_mul hy0 hz (norm_nonneg _) hθ)
    exact (abs_add_le _ _).trans (by nlinarith only [h1,h2])
  have hp : a^2+b^2≤(a+b)^2 := by nlinarith only [mul_nonneg ha hb]
  have hI' : |I|≤18*θ*(a+b)^2*M := hI.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hM)
  change |(1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z*I|≤_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _≤|WilsonKineticResponse.pairCoefficient j p y z| * |I| := by
      nlinarith only [mul_nonneg (abs_nonneg (WilsonKineticResponse.pairCoefficient j p y z)) (abs_nonneg I)]
    _≤(‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z‖)*(18*θ*(a+b)^2*M) :=
      mul_le_mul (WilsonKineticResponse.abs_pairCoefficient_le j p y z) hI'
        (abs_nonneg I) (by positivity)
    _=_ := by dsimp only [WilsonKineticResponse.pairJetMajorant,a,b,M];ring

private theorem sum_pairContact_bound (n j : Nat) (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt q i)))-1‖≤θ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),|pairContact n j V B A p y z|)≤
      (54*θ*WilsonKineticResponse.pairResponseBudget 3)*SU2HaarLaplace.coordinateMass A := by
  calc
    _≤∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      (9*θ)*WilsonKineticResponse.pairJetMajorant j p y z 2*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact pairContact_bound n j V B A hB hθ hF p y z
    _=(9*θ)*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑ i∈pairRootSupport n p y z,‖A i‖^2)) := by
      simp only [Finset.mul_sum,mul_assoc]
    _≤(9*θ)*((6*WilsonKineticResponse.pairResponseBudget 3)*(∑ i : RootIndex n,‖A i‖^2)) :=
      mul_le_mul_of_nonneg_left (selected_pair_support_sum_le n j T (fun i => ‖A i‖^2)
        (fun _ => sq_nonneg _)) (by positivity)
    _=_ := by rw [SU2HaarLaplace.coordinateMass];ring

private theorem pairCoefficient_gram_nonneg (n j : Nat) (p : Plaquette 4 (doubleIndex n))
    (v : Site 4 (doubleIndex n) → ℍ) :
    0≤∑ y,∑ z,WilsonKineticResponse.pairCoefficient j p y z*⟪v y,v z⟫_ℝ := by
  let L (y : Site 4 (doubleIndex n)) (b : Fin 2) : ℝ :=
    ![(factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re,
      (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im] b
  have h : 0≤Mettapedia.Analysis.IsometricGramCertificate.form
      (fun y z => ∑ b : Fin 2,L y b*L z b) v := by
    rw [Mettapedia.Analysis.IsometricGramCertificate.form_gram]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simpa only [Mettapedia.Analysis.IsometricGramCertificate.form,Fin.sum_univ_two,L,
    Matrix.cons_val_zero,Matrix.cons_val_one,WilsonKineticResponse.pairCoefficient] using h

private theorem contDiff_chordCurve (n : Nat) (V : Link 4 n → SU2)
    (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) (B A : Tangent n) :
    ContDiff ℝ 2 (chordCurve n V p y B A) :=
  ((contDiff_basedChord n V p.1 (y,p.2)).of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul_const A))

private theorem pairTerm_second (n j : Nat) (V : Link 4 n → SU2) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    deriv (deriv (fun t : ℝ => WilsonKineticResponse.pairTerm j p y z (rootedChart n V (B+t • A)))) 0=
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪deriv (chordCurve n V p y B A) 0,deriv (chordCurve n V p z B A) 0⟫_ℝ+
      pairContact n j V B A p y z := by
  have hi := SU2WilsonAveragedHessian.hasDerivAt_deriv_inner
    (contDiff_chordCurve n V p y B A) (contDiff_chordCurve n V p z B A)
  change deriv (deriv (fun t : ℝ => ((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z)*
    ⟪chordCurve n V p y B A t,chordCurve n V p z B A t⟫_ℝ)) 0=_
  rw [deriv2_const_mul,hi.deriv]
  unfold pairContact
  ring

private theorem ray_second_eq_iterated {n : Nat} {F : Tangent n → ℝ}
    (hc : ContDiff ℝ 2 F) (B A : Tangent n) :
    deriv (deriv (fun t : ℝ => F (B+t • A))) 0=iteratedFDeriv ℝ 2 F B ![A,A] := by
  have h := deriv2_ray_at (B:=B) hc.contDiffAt A
  simpa only [zero_add,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using h

private theorem pairEnergy_second_split (n j : Nat) (V : Link 4 n → SU2)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    deriv (deriv (fun t : ℝ => pairEnergy n j V T (B+t • A))) 0=
      (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairCoefficient j p y z*
          ⟪deriv (chordCurve n V p y B A) 0,deriv (chordCurve n V p z B A) 0⟫_ℝ)+
      (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),pairContact n j V B A p y z) := by
  have ht (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
      iteratedFDeriv ℝ 2 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z
        (rootedChart n V X)) B ![A,A]=
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪deriv (chordCurve n V p y B A) 0,deriv (chordCurve n V p z B A) 0⟫_ℝ+
      pairContact n j V B A p y z := by
    rw [←ray_second_eq_iterated ((contDiff_pairTerm n j V p y z).of_le (by simp)) B A]
    exact pairTerm_second n j V B A p y z
  rw [ray_second_eq_iterated ((contDiff_pairEnergy n j V T).of_le (by simp)) B A,
    iteratedFDeriv_pairEnergy]
  simp only [_root_.sum_apply,ht,Finset.sum_add_distrib]

/-- The Hessian of the exact nonlocal pair energy is the Gram of the
actual differentiated rows, up to curvature-small second-action contacts. -/
theorem pairEnergy_second_gram_error (n j : Nat) (V : Link 4 n → SU2)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt q i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |deriv (deriv (fun t : ℝ => pairEnergy n j V T (B+t • A))) 0-
      ∑ p∈T,∑ b : Bool,
        ‖fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A‖^2|≤
      (54*θ*WilsonKineticResponse.pairResponseBudget 3)*SU2HaarLaplace.coordinateMass A := by
  have hcurve (p : Plaquette 4 (doubleIndex n)) (y : Site 4 (doubleIndex n)) :
      deriv (chordCurve n V p y B A) 0=fderiv ℝ (basedChord n V p y) B A := by
    have hc0 : ContDiff ℝ ω (basedChord n V p y) := contDiff_basedChord n V p.1 (y,p.2)
    have hc : DifferentiableAt ℝ (basedChord n V p y) B :=
      (hc0.differentiable (by simp)).differentiableAt
    have ht : HasDerivAt (fun t : ℝ => B+t • A) A 0 := by
      convert! ((hasDerivAt_id (0:ℝ)).smul_const A).const_add B using 1; simp
    have hf : HasFDerivAt (basedChord n V p y) (fderiv ℝ (basedChord n V p y) B)
        (B+(0:ℝ) • A) := by simpa only [zero_smul,add_zero] using hc.hasFDerivAt
    exact (hf.comp_hasDerivAt 0 ht).deriv
  have hgram (p : Plaquette 4 (doubleIndex n)) :
      (∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairCoefficient j p y z*
          ⟪deriv (chordCurve n V p y B A) 0,deriv (chordCurve n V p z B A) 0⟫_ℝ)=
        ∑ b : Bool,‖fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A‖^2 := by
    let L (y : Site 4 (doubleIndex n)) (b : Bool) : ℝ :=
      if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
      else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re
    have hd (b : Bool) : fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A=
        ∑ y : Site 4 (doubleIndex n), L y b • deriv (chordCurve n V p y B A) 0 := by
      have hh : HasFDerivAt (fun X : Tangent n => row j (rootedChart n V X) p b)
          (∑ y : Site 4 (doubleIndex n),L y b • fderiv ℝ (basedChord n V p y) B) B := by
        apply HasFDerivAt.fun_sum
        intro y _
        exact (((contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul (L y b)
      have he := congrArg (fun D : Tangent n →L[ℝ] ℍ => D A) hh.fderiv
      simpa only [_root_.sum_apply,smul_apply,hcurve] using he
    have hg := Mettapedia.Analysis.IsometricGramCertificate.form_gram L
      (fun y => deriv (chordCurve n V p y B A) 0)
    simp only [Mettapedia.Analysis.IsometricGramCertificate.form,Fintype.sum_bool,L,
      Bool.false_eq_true,ite_false,ite_true] at hg
    simp only [hd,Fintype.sum_bool,L,Bool.false_eq_true,ite_false,ite_true]
    convert hg using 1
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    unfold WilsonKineticResponse.pairCoefficient
    ring
  rw [pairEnergy_second_split]
  simp_rw [hgram]
  rw [add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun p (_ : p∈T) => ?_)).trans (sum_pairContact_bound n j V B A hB hθ hF T)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)

/-- The exact squared reference rows lose only curvature-small contacts. -/
theorem pairEnergy_second_lower (n j : Nat) (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt q i)))-1‖≤θ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    -(54*θ*WilsonKineticResponse.pairResponseBudget 3)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => pairEnergy n j V T (B+t • A))) 0 := by
  have hG : 0≤∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairCoefficient j p y z*
        ⟪deriv (chordCurve n V p y B A) 0,deriv (chordCurve n V p z B A) 0⟫_ℝ :=
    Finset.sum_nonneg (fun p _ => pairCoefficient_gram_nonneg n j p
      (fun y => deriv (chordCurve n V p y B A) 0))
  have hC : |∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),pairContact n j V B A p y z|≤
      (54*θ*WilsonKineticResponse.pairResponseBudget 3)*SU2HaarLaplace.coordinateMass A := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun p (_ : p∈T) => ?_)).trans (sum_pairContact_bound n j V B A hB hθ hF T)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
  rw [pairEnergy_second_split]
  linarith only [hG,(abs_le.mp hC).1]

open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory

/-- Every actual fine plaquette chord changes by at most twelve chart radii. -/
theorem fine_curvature_chart (n : Nat) (V : Link 4 n → SU2) {θ r : ℝ}
    (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B : Tangent n) (hB : ∀ i,‖B i‖≤r) (p : Plaquette 4 (doubleIndex n)) :
    ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt p i)))-1‖≤θ+12*r := by
  have h := relative_fixedChart_ray n 0 V B (0:Tangent n) hr hrs hB
  let a := finestAmplitude n 0 (fixedAmplitudes n 0 (fun i => 3*‖(0:Tangent n) i‖))
  have he (e : Link 4 (doubleIndex n)) :
      RelativeUnitCurveJet (fun t => quaternion (rootedChart n V (B+t • (0:Tangent n)) e))
        (fun t => quaternion (rootedChart n V (t • (0:Tangent n)) e)) 0 (a e) (3*r) := by
    exact h.finest e
  have hp := relativeUnitCurveJet_holonomy
    (fun t => rootedChart n V (B+t • (0:Tangent n)))
    (fun t => rootedChart n V (t • (0:Tangent n))) a he p
  have hd : ‖quaternion (holonomy (fun i => rootedChart n V B (linkAt p i)))-
      quaternion (holonomy (fun i => rootedChart n V 0 (linkAt p i)))‖≤12*r := by
    simpa only [zero_smul,add_zero,show (4:ℝ)*(3*r)=12*r by ring] using hp.value
  have h0 : ‖quaternion (holonomy (fun i => rootedChart n V 0 (linkAt p i)))-1‖≤θ := by
    rw [rootedChart_zero]
    exact WilsonConditionalKinetic.fine_reference_chord V hθ hV p
  have hid : quaternion (holonomy (fun i => rootedChart n V B (linkAt p i)))-1=
      (quaternion (holonomy (fun i => rootedChart n V B (linkAt p i)))-
        quaternion (holonomy (fun i => rootedChart n V 0 (linkAt p i))))+
      (quaternion (holonomy (fun i => rootedChart n V 0 (linkAt p i)))-1) := by abel
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hd h0).trans_eq (by ring))

theorem pairEnergy_chart_lower (n j : Nat) (V : Link 4 n → SU2) {θ r : ℝ}
    (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) (T : Finset (Plaquette 4 (doubleIndex n))) :
    -(54*(θ+12*r)*WilsonKineticResponse.pairResponseBudget 3)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => pairEnergy n j V T (B+t • A))) 0 := by
  exact pairEnergy_second_lower n j V B A (fun i => (hB i).trans hrs)
    (by positivity) (fine_curvature_chart n V hθ hr hrs hV B hB) T


open SU2WilsonAveragedHessian SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedLaplace
open SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedStiffness WilsonConditionalReserve

theorem reserveLog_eq_fixed (n : Nat) (β α : ℝ) (V : Link 4 n → SU2) (X : Tangent n) :
    reserveLogHamiltonian n β α V X=fixedLogHamiltonian n 0 (β*wilsonReserve) (α/wilsonReserve) V X := by
  have hscale : (α/wilsonReserve)*(β*wilsonReserve)=α*β := by
    field_simp [wilsonReserve_pos.ne']
  simp only [reserveLogHamiltonian,reserveHamiltonian,fixedLogHamiltonian,fixedChartCost,
    historyCost_zero,jointCost,fixedChart,fixedRootMap,rootedChart,hscale]
  rfl

/-- The complete finite-parameter normalized kernel and Haar cost remain explicit. -/
theorem reserveLog_chart_lower (n : Nat) {β α θ r : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1/66) (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) :
    (β*(uniformConditionalRate 4-312*wilsonReserve*θ-16777216*(wilsonReserve+α)*r)-
      (8388608+192*Real.exp 2))*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => reserveLogHamiltonian n β α V (B+t • A))) 0 := by
  have hα0 : 0≤α/wilsonReserve := div_nonneg (by linarith only [hα]) wilsonReserve_pos.le
  have hb : 0≤β*wilsonReserve := mul_nonneg hβ wilsonReserve_pos.le
  have hs : 0≤(α/wilsonReserve)*(β*wilsonReserve) := mul_nonneg hα0 hb
  have hv := fixedChartAction_hessian_variation hα0 n 0 V B A hr hrs hB
  have heB := fixedLogHamiltonian_second_error n 0 hs V B A hr hrs hB
  have he0 := fixedLogHamiltonian_second_error n 0 hs V (0:Tangent n) A
    (r:=0) (by norm_num) (by norm_num) (by simp)
  simp_rw [←reserveLog_eq_fixed n β α V] at heB he0
  simp only [zero_add] at he0
  have hbase := reserveLogHamiltonian_hessian_lower n hβ hα hθ V hV A
  have hvb := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hb
  have hscale : (β*wilsonReserve)*
      (16777216*(1+α/wilsonReserve)*r*SU2HaarLaplace.coordinateMass A)=
      β*16777216*(wilsonReserve+α)*r*SU2HaarLaplace.coordinateMass A := by
    field_simp [wilsonReserve_pos.ne']
  nlinarith only [hvb,(abs_le.mp heB).1,(abs_le.mp he0).2,hbase,hscale]


open SU2WilsonAveragedNormalizerHessian
open WilsonConditionalCenter

/-- The constructed positive reference with the actual one-step kernel and Haar chart cost. -/
def positiveReferenceHamiltonian (n j : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (X : Tangent n) : ℝ :=
  β*energy j univ (rootedChart n V X)+
    (∑ l : Link 4 n,relativeKernelCost (α*β) (mean (rootedChart n V X) l) (V l))+
    ∑ i : RootIndex n,haarPotential (X i)

theorem positiveReferenceHamiltonian_eq (n j : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (X : Tangent n) :
    positiveReferenceHamiltonian n j β α V X=
      reserveLogHamiltonian n β α V X+β*pairEnergy n j V univ X := by
  have he := congrFun (energy_eq_wilson_add_pairs n j V univ) X
  unfold positiveReferenceHamiltonian reserveLogHamiltonian reserveHamiltonian
  rw [he]
  simp only [Pi.add_apply]
  have hs : WilsonConditionalSources.selectedEnergy n V univ X=
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V X) := by
    simp only [WilsonConditionalSources.selectedEnergy,
      SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    rfl
  rw [hs]
  ring

/-- A response budget fixed before volume, reference depth and retained fields. -/
def pairContactBudget : ℝ := 54*WilsonKineticResponse.pairResponseBudget 3
def curvatureBudget : ℝ := 312*wilsonReserve+pairContactBudget
def chartBudget : ℝ := 16777216*(wilsonReserve+9)+12*pairContactBudget
def chartConstant : ℝ := 8388608+192*Real.exp 2

theorem positiveReferenceHamiltonian_chart_lower (n j : Nat) {β α θ r : ℝ}
    (hβ : 0≤β) (hα : 4≤α) (hαu : α≤9) (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1/66)
    (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) :
    (β*(uniformConditionalRate 4-curvatureBudget*θ-chartBudget*r)-chartConstant)*
      SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))) 0 := by
  have he : (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))=
      (fun t => reserveLogHamiltonian n β α V (B+t • A)+β*pairEnergy n j V univ (B+t • A)) := by
    funext t
    exact positiveReferenceHamiltonian_eq n j β α V (B+t • A)
  have hc : ContDiffAt ℝ 2 (reserveLogHamiltonian n β α V) B := by
    rw [show reserveLogHamiltonian n β α V=hamiltonian n (β*wilsonReserve) (α/wilsonReserve) V from
      funext (reserveLog_eq_fixed n β α V)]
    exact contDiffAt_hamiltonian n (β*wilsonReserve) (α/wilsonReserve) V B hr hrs hB
  have hcr : ContDiffAt ℝ 2 (fun t : ℝ => reserveLogHamiltonian n β α V (B+t • A)) 0 := by
    have hc' : ContDiffAt ℝ 2 (reserveLogHamiltonian n β α V) (B+(0:ℝ) • A) := by simpa using hc
    exact hc'.comp (f := fun t : ℝ => B + t • A) 0 ((contDiff_const.add (contDiff_id.smul_const A)).contDiffAt)
  have hcp : ContDiffAt ℝ 2 (fun t : ℝ => pairEnergy n j V univ (B+t • A)) 0 :=
    (((contDiff_pairEnergy n j V univ).of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul_const A))).contDiffAt
  rw [he,deriv_deriv_add_of_contDiffAt hcr (contDiffAt_const.mul hcp),deriv2_const_mul]
  have hR := reserveLog_chart_lower n hβ hα hθ hr hrs V hV B A hB
  have hP := mul_le_mul_of_nonneg_left
    (pairEnergy_chart_lower n j V hθ hr (hrs.trans (by norm_num)) hV B A hB univ) hβ
  have hm : 0≤SU2HaarLaplace.coordinateMass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcompare : 0≤β*16777216*(9-α)*r*SU2HaarLaplace.coordinateMass A :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ (by norm_num))
      (sub_nonneg.mpr hαu)) hr) hm
  dsimp only [curvatureBudget,chartBudget,chartConstant,pairContactBudget]
  nlinarith only [hR,hP,hcompare]

theorem pairContactBudget_nonneg : 0≤pairContactBudget := by
  unfold pairContactBudget WilsonKineticResponse.pairResponseBudget
  positivity [WilsonKineticResponse.responseOrder_pos 3]

theorem curvatureBudget_pos : 0<curvatureBudget := by
  have h := pairContactBudget_nonneg
  unfold curvatureBudget
  positivity [wilsonReserve_pos]

theorem chartBudget_pos : 0<chartBudget := by
  have h := pairContactBudget_nonneg
  unfold chartBudget
  positivity [wilsonReserve_pos]

theorem chartConstant_pos : 0<chartConstant := by
  unfold chartConstant
  positivity

/-- A single chart radius for every volume and reference depth. -/
def positiveRadius : ℝ := min (1/66) (uniformConditionalRate 4/(4*chartBudget))
def positiveAngle : ℝ := uniformConditionalRate 4/(4*curvatureBudget)
def positiveBetaFloor : ℝ := 4*chartConstant/uniformConditionalRate 4

theorem positiveRadius_pos : 0<positiveRadius := by
  unfold positiveRadius
  exact lt_min (by norm_num) (div_pos (uniformConditionalRate_pos (by norm_num)) (by positivity [chartBudget_pos]))

theorem positiveAngle_pos : 0<positiveAngle := by
  unfold positiveAngle
  exact div_pos (uniformConditionalRate_pos (by norm_num)) (by positivity [curvatureBudget_pos])

theorem positiveBetaFloor_pos : 0<positiveBetaFloor :=
  div_pos (mul_pos (by norm_num) chartConstant_pos) (uniformConditionalRate_pos (by norm_num))

/-- Uniform counting-mass coercivity for the constructed positive reference. -/
theorem positiveReferenceHamiltonian_chart_gap (n j : Nat) {β α θ : ℝ}
    (hβ : positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤9)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle)
    (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤positiveRadius) :
    (β*uniformConditionalRate 4/4)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))) 0 := by
  have hγ : 0<uniformConditionalRate 4 := uniformConditionalRate_pos (by norm_num)
  have hβ0 : 0≤β := positiveBetaFloor_pos.le.trans hβ
  have hr1 : positiveRadius≤1/66 := min_le_left _ _
  have hθg : curvatureBudget*θ≤uniformConditionalRate 4/4 := by
    have hh := (le_div_iff₀ (show 0<4*curvatureBudget by positivity [curvatureBudget_pos])).mp hθu
    nlinarith only [hh]
  have hrg : chartBudget*positiveRadius≤uniformConditionalRate 4/4 := by
    have hh := (le_div_iff₀ (show 0<4*chartBudget by positivity [chartBudget_pos])).mp
      (min_le_right (1/66) (uniformConditionalRate 4/(4*chartBudget)))
    change positiveRadius*(4*chartBudget)≤uniformConditionalRate 4 at hh
    nlinarith only [hh]
  have hβg : chartConstant≤β*uniformConditionalRate 4/4 := by
    have hh := (div_le_iff₀ hγ).mp hβ
    nlinarith only [hh]
  have hc : uniformConditionalRate 4/2≤uniformConditionalRate 4-
      curvatureBudget*θ-chartBudget*positiveRadius := by linarith only [hθg,hrg]
  have hm := mul_le_mul_of_nonneg_left hc hβ0
  have hcoef : β*uniformConditionalRate 4/4≤
      β*(uniformConditionalRate 4-curvatureBudget*θ-chartBudget*positiveRadius)-chartConstant := by
    nlinarith only [hm,hβg]
  exact (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (positiveReferenceHamiltonian_chart_lower n j hβ0 hα hαu hθ positiveRadius_pos.le hr1 V hV B A hB)


open WilsonConditionalKinetic

/-- The negative Wilson contact estimate also holds for every selected anchor set. -/
lemma selectedEnergy_chart_lower (n : Nat) (V : Link 4 n → SU2) {θ r : ℝ}
    (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1/66)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) (T : Finset (Plaquette 4 (doubleIndex n))) :
    -(216*(θ+12*r))*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => WilsonConditionalSources.selectedEnergy n V T (B+t • A))) 0 := by
  let U (t : ℝ) := rootedChart n V (B+t • A)
  let U0 (t : ℝ) := rootedChart n V (t • A)
  let a := rootedAmplitude n (fun i => 3*‖A i‖)
  have h := relative_fixedChart_ray n 0 V B A hr (hrs.trans (by norm_num)) hB
  have he (e : Link 4 (doubleIndex n)) :
      RelativeUnitCurveJet (fun t => quaternion (U t e)) (fun t => quaternion (U0 t e)) 0 (a e) (3*r) :=
    h.finest e
  let f (p : T) (t : ℝ) := SU2WilsonBlockIntegration.potential (holonomy (fun i => U t (linkAt p.val i)))
  have hJ (p : Plaquette 4 (doubleIndex n)) := relativeUnitCurveJet_holonomy U U0 a he p
  have hf (p : T) : ContDiffAt ℝ 2 (f p) 0 :=
    (contDiff_potential _ (hJ p.val).left.smooth).contDiffAt
  have hp (p : T) :
      -(θ+12*r)*(∑ i : Fin 4,a (linkAt p.val i))^2≤deriv (deriv (f p)) 0 := by
    apply potential_second_lower (hJ p.val).left
    simpa only [U,zero_smul,add_zero] using
      fine_curvature_chart n V hθ hr (hrs.trans (by norm_num)) hV B hB p.val
  have hs := Finset.sum_le_sum (fun p (_ : p∈(univ : Finset T)) => hp p)
  have ha : (∑ p : T,(∑ i : Fin 4,a (linkAt p.val i))^2)≤
      216*SU2HaarLaplace.coordinateMass A := by
    calc
      _=∑ p∈T,(∑ i : Fin 4,a (linkAt p i))^2 := by exact Finset.sum_coe_sort (M:=ℝ) T (fun p => (∑ i : Fin 4,a (linkAt p i))^2)
      _≤∑ p : Plaquette 4 (doubleIndex n),(∑ i : Fin 4,a (linkAt p i))^2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _≤∑ p : Plaquette 4 (doubleIndex n),4*∑ i : Fin 4,a (linkAt p i)^2 := by
        apply Finset.sum_le_sum
        intro p _
        simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 4 => a (linkAt p i))
      _=24*MaxwellAveragedGap.mass a := by
        rw [←Finset.mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => a e^2)]
        unfold MaxwellAveragedGap.mass
        ring
      _=_ := by
        rw [rootedAmplitude_mass,SU2HaarLaplace.coordinateMass]
        simp only [mul_pow,show (3:ℝ)^2=9 by norm_num,←Finset.mul_sum]
        ring
  have hid : (fun t : ℝ => WilsonConditionalSources.selectedEnergy n V T (B+t • A))=
      (fun t => ∑ p : T,f p t) := by
    funext t
    exact (Finset.sum_coe_sort T (fun p => SU2WilsonBlockIntegration.potential (holonomy (fun i => U t (linkAt p i))))).symm
  rw [hid,deriv2_sum f hf]
  simp only [←Finset.mul_sum] at hs
  have hh := mul_le_mul_of_nonneg_left ha (show 0≤θ+12*r by positivity)
  nlinarith only [hs,hh]

/-- Every selected positive reference has a curvature-small negative Hessian budget. -/
lemma referenceEnergy_chart_lower (n j : Nat) (V : Link 4 n → SU2) {θ r : ℝ}
    (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1/66)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) (T : Finset (Plaquette 4 (doubleIndex n))) :
    -((216*wilsonReserve+pairContactBudget)*(θ+12*r))*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => energy j T (rootedChart n V (B+t • A)))) 0 := by
  have he : (fun t : ℝ => energy j T (rootedChart n V (B+t • A)))=
      (fun t => wilsonReserve*WilsonConditionalSources.selectedEnergy n V T (B+t • A)+pairEnergy n j V T (B+t • A)) := by
    funext t
    exact congrFun (energy_eq_wilson_add_pairs n j V T) (B+t • A)
  have hw := (WilsonConditionalSources.contDiff_selectedEnergy n V T).of_le (by simp : (2:ℕ∞ω)≤ω)
  have hp := (contDiff_pairEnergy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)
  have hwc : ContDiffAt ℝ 2 (fun t : ℝ => WilsonConditionalSources.selectedEnergy n V T (B+t • A)) 0 :=
    (hw.comp (contDiff_const.add (contDiff_id.smul_const A))).contDiffAt
  have hpc : ContDiffAt ℝ 2 (fun t : ℝ => pairEnergy n j V T (B+t • A)) 0 :=
    (hp.comp (contDiff_const.add (contDiff_id.smul_const A))).contDiffAt
  rw [he,SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt
    (contDiffAt_const.mul hwc) hpc,deriv2_const_mul]
  have hW := mul_le_mul_of_nonneg_left (selectedEnergy_chart_lower n V hθ hr hrs hV B A hB T) wilsonReserve_pos.le
  have hP := pairEnergy_chart_lower n j V hθ hr (hrs.trans (by norm_num)) hV B A hB T
  unfold pairContactBudget
  nlinarith only [hW,hP]


lemma contDiffAt_positiveReferenceHamiltonian (n j : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (B : Tangent n) {r : ℝ} (hr : 0≤r) (hrs : r≤1/66) (hB : ∀ i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (positiveReferenceHamiltonian n j β α V) B := by
  have he : positiveReferenceHamiltonian n j β α V=reserveLogHamiltonian n β α V+
      (fun X => β*pairEnergy n j V univ X) := funext (positiveReferenceHamiltonian_eq n j β α V)
  rw [he]
  have hR : ContDiffAt ℝ 2 (reserveLogHamiltonian n β α V) B := by
    rw [show reserveLogHamiltonian n β α V=WilsonConditionalCenter.hamiltonian n (β*wilsonReserve) (α/wilsonReserve) V from
      funext (reserveLog_eq_fixed n β α V)]
    exact WilsonConditionalCenter.contDiffAt_hamiltonian n (β*wilsonReserve) (α/wilsonReserve) V B hr hrs hB
  exact hR.add (contDiffAt_const.mul (((contDiff_pairEnergy n j V univ).of_le (by simp)).contDiffAt))

/-- The actual selected positive-reference insertion in the declared chart. -/
def positiveSourceHamiltonian (n j : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  positiveReferenceHamiltonian n j β α V X-t*β*energy j T (rootedChart n V X)

/-- Reduce the reference coefficient, retaining the kernel parameter and the complementary energy exactly. -/
lemma positiveSourceHamiltonian_eq (n j : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t : ℝ} (ht : t≠1) (X : Tangent n) :
    positiveSourceHamiltonian n j β α V T t X=
      positiveReferenceHamiltonian n j (β*(1-t)) (α/(1-t)) V X+
        (β*t)*energy j (univ\T) (rootedChart n V X) := by
  have he := Finset.sum_sdiff (s₂:=univ) (f:=fun p => energyTerm j (rootedChart n V X) p) (Finset.subset_univ T)
  change energy j (univ\T) (rootedChart n V X)+energy j T (rootedChart n V X)=
    energy j univ (rootedChart n V X) at he
  have hτ : 1-t≠0 := sub_ne_zero.mpr (Ne.symm ht)
  have hscale : (α/(1-t))*(β*(1-t))=α*β := by field_simp [hτ]
  unfold positiveSourceHamiltonian positiveReferenceHamiltonian
  rw [hscale]
  linear_combination -(β*t)*he

/-- Positivity of the remaining rows gives a fixed interval of source tilts. -/
lemma positiveSourceHamiltonian_chart_gap (n j : Nat) {β α θ t : ℝ}
    (hβ : 2*positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle) (ht0 : 0≤t) (htu : t≤1/64)
    (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤positiveRadius) :
    (β*SU2WilsonAveragedStiffness.uniformConditionalRate 4/8)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun u : ℝ => positiveSourceHamiltonian n j β α V T t (B+u • A))) 0 := by
  let γ := SU2WilsonAveragedStiffness.uniformConditionalRate 4
  have hγ : 0<γ := SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num)
  have hβ0 : 0≤β := by linarith only [hβ,positiveBetaFloor_pos]
  have hτ : 0<1-t := by linarith only [htu]
  have hαl : 4≤α/(1-t) := (le_div_iff₀ hτ).mpr (by nlinarith only [hα,ht0])
  have hαr : α/(1-t)≤9 := (div_le_iff₀ hτ).mpr (by linarith only [hαu,htu])
  have hβt : positiveBetaFloor≤β*(1-t) := by
    have hh := mul_nonneg hβ0 (show 0≤(1-t)-(1/2:ℝ) by linarith only [htu])
    nlinarith only [hβ,hh]
  have hr1 : positiveRadius≤1/66 := min_le_left _ _
  have hpos := contDiffAt_positiveReferenceHamiltonian n j (β*(1-t)) (α/(1-t)) V B positiveRadius_pos.le hr1 hB
  have hpos' : ContDiffAt ℝ 2 (positiveReferenceHamiltonian n j (β*(1-t)) (α/(1-t)) V)
      (B+(0:ℝ) • A) := by simpa using hpos
  have hpcurve : ContDiffAt ℝ 2 (fun u : ℝ => positiveReferenceHamiltonian n j (β*(1-t)) (α/(1-t)) V (B+u • A)) 0 :=
    hpos'.comp (f := fun u : ℝ => B + u • A) 0 ((contDiff_const.add (contDiff_id.smul_const A)).contDiffAt)
  have hEcurve : ContDiffAt ℝ 2 (fun u : ℝ => energy j (univ\T) (rootedChart n V (B+u • A))) 0 :=
    (((contDiff_energy n j V (univ\T)).of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul_const A))).contDiffAt
  have he : (fun u : ℝ => positiveSourceHamiltonian n j β α V T t (B+u • A))=
      (fun u => positiveReferenceHamiltonian n j (β*(1-t)) (α/(1-t)) V (B+u • A)+
        (β*t)*energy j (univ\T) (rootedChart n V (B+u • A))) := by
    funext u
    exact positiveSourceHamiltonian_eq n j β α V T (by linarith only [htu]) _
  rw [he,SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt hpcurve
    (contDiffAt_const.mul hEcurve),deriv2_const_mul]
  have hbase := positiveReferenceHamiltonian_chart_gap n j hβt hαl hαr hθ hθu V hV B A hB
  have hE := mul_le_mul_of_nonneg_left
    (referenceEnergy_chart_lower n j V hθ positiveRadius_pos.le hr1 hV B A hB (univ\T)) (mul_nonneg hβ0 ht0)
  have hθg : curvatureBudget*θ≤γ/4 := by
    have hh := (le_div_iff₀ (show 0<4*curvatureBudget by positivity [curvatureBudget_pos])).mp hθu
    change θ*(4*curvatureBudget)≤γ at hh
    nlinarith only [hh]
  have hrg : chartBudget*positiveRadius≤γ/4 := by
    have hh := (le_div_iff₀ (show 0<4*chartBudget by positivity [chartBudget_pos])).mp
      (min_le_right (1/66) (γ/(4*chartBudget)))
    change positiveRadius*(4*chartBudget)≤γ at hh
    nlinarith only [hh]
  have hcθ : (216*wilsonReserve+pairContactBudget)*θ≤γ/4 := by
    have hh := mul_nonneg (show 0≤(312-216:ℝ)*wilsonReserve by positivity [wilsonReserve_pos]) hθ
    unfold curvatureBudget at hθg
    nlinarith only [hθg,hh]
  have hcr : (12*(216*wilsonReserve+pairContactBudget))*positiveRadius≤γ/4 := by
    have hh : 12*(216*wilsonReserve+pairContactBudget)≤chartBudget := by
      unfold chartBudget
      nlinarith only [wilsonReserve_pos]
    exact (mul_le_mul_of_nonneg_right hh positiveRadius_pos.le).trans hrg
  have hsum : (216*wilsonReserve+pairContactBudget)*(θ+12*positiveRadius)≤γ/2 := by
    nlinarith only [hcθ,hcr]
  have hm : 0≤SU2HaarLaplace.coordinateMass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hloss := mul_le_mul_of_nonneg_right hsum (mul_nonneg (mul_nonneg hβ0 ht0) hm)
  have htbound := mul_le_mul_of_nonneg_right htu (mul_nonneg (mul_nonneg hβ0 hγ.le) hm)
  change (β*(1-t)*γ/4)*SU2HaarLaplace.coordinateMass A≤_ at hbase
  change (β*γ/8)*SU2HaarLaplace.coordinateMass A≤_
  have hgmass : 0≤β*γ*SU2HaarLaplace.coordinateMass A := mul_nonneg (mul_nonneg hβ0 hγ.le) hm
  nlinarith only [hbase,hE,hloss,htbound,hgmass]


/-- The same fixed source rate is contained in the directly proved tilt interval. -/
theorem positiveSourceHamiltonian_frozen_source_gap (n j : Nat) {β α θ t : ℝ}
    (hβ : 2*positiveBetaFloor≤β) (hα : 4≤α) (hαu : α≤8)
    (hθ : 0≤θ) (hθu : θ≤positiveAngle) (ht0 : 0≤t)
    (htu : t≤WilsonKineticResponse.sourceRate) (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤positiveRadius) :
    (β*SU2WilsonAveragedStiffness.uniformConditionalRate 4/8)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun u : ℝ => positiveSourceHamiltonian n j β α V T t (B+u • A))) 0 :=
  positiveSourceHamiltonian_chart_gap n j hβ hα hαu hθ hθu ht0
    (htu.trans (WilsonKineticResponse.sourceRate_le_seed.trans (by norm_num))) V hV T B A hB

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceCoercivity
