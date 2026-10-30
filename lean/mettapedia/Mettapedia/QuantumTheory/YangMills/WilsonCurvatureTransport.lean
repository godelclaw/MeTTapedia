/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvatureSource
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceCoercivity

/-!
# Kinetic control of ordered curvature-source derivatives

Differentiating a transported Wilson plaquette chord retains the physical
curvature derivative and both connector contacts. The contacts carry the
actual curvature and vanish at flat fields. Summable factor coefficients
and actual path incidences give a bound with constants fixed before volume,
reference index, retained background, selected anchors and tangent direction:

`norm(D c_T[A])^2 <= (lambda + 4 K^2) physicalDerivativeMass
  + 432 pairResponseBudget(3) theta^2 mass(A)`.

All three quaternion rows and their scalar components remain present.
A regular retained field and rooted radius r give theta+12r on the fine
plaquettes. A separate counting bound uses the global chord bound two;
it supplies an explicit source constant once an actual conditional gap
has been proved. The source calibration pays the curvature coefficient
without a loss accumulated over integration steps.

These estimates concern the actual nonlinear inserted source. They do not
identify a generated action with the constructed reference, prove its
conditional Hessian lower bound, control a nonzero retained source mean,
or reconstruct the unrestricted Haar law from regular and bad regions.
-/


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureTransport
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonJets
open WilsonConditionalReference WilsonKineticReference WilsonKineticLocality
open SU2WilsonAveragedRegional WilsonConditionalThird
open Mettapedia.ProbabilityTheory.LocalConvexity

private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

section Conjugation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma conjugation_fderiv (T P : E→ℍ) {B : E}
    (hT : DifferentiableAt ℝ T B) (hP : DifferentiableAt ℝ P B) (A : E) :
    fderiv ℝ (fun X=>T X*P X*star (T X)) B A=
      T B*(fderiv ℝ P B A)*star (T B)+
      ((fderiv ℝ T B A)*P B*star (T B)+
        T B*P B*star (fderiv ℝ T B A)) := by
  have hs : HasFDerivAt (fun X=>star (T X))
      (((starL' ℝ : ℍ ≃L[ℝ] ℍ)).toContinuousLinearMap.comp (fderiv ℝ T B)) B :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).toContinuousLinearMap.hasFDerivAt.comp B hT.hasFDerivAt
  have hd := congrArg (fun D : E→L[ℝ] ℍ=>D A)
    (((hT.hasFDerivAt.mul' hP.hasFDerivAt).mul' hs).fderiv)
  change fderiv ℝ (T*P*(fun X=>star (T X))) B A=_
  change _=T B*P B*star (fderiv ℝ T B A)+
    (T B*(fderiv ℝ P B A)+(fderiv ℝ T B A)*P B)*star (T B) at hd
  rw [hd]
  noncomm_ring

lemma conjugation_contact_norm (t p a : ℍ) (ht : ‖t‖=1) :
    ‖a*p*star t+t*p*star a‖≤2*‖p‖*‖a‖ := by
  calc
    _≤‖a*p*star t‖+‖t*p*star a‖:=norm_add_le _ _
    _=2*‖p‖*‖a‖:=by simp only [norm_mul,norm_star,ht];ring

lemma conjugation_fderiv_norm_sq (T P : E→ℍ) {B : E}
    (hT : DifferentiableAt ℝ T B) (hP : DifferentiableAt ℝ P B)
    (ht : ‖T B‖=1) {θ : ℝ} (hθ : 0≤θ) (hPθ : ‖P B‖≤θ) (A : E) :
    ‖fderiv ℝ (fun X=>T X*P X*star (T X)) B A‖^2≤
      2*‖fderiv ℝ P B A‖^2+8*θ^2*‖fderiv ℝ T B A‖^2 := by
  rw [conjugation_fderiv T P hT hP A]
  let a:=T B*(fderiv ℝ P B A)*star (T B)
  let b:=(fderiv ℝ T B A)*P B*star (T B)+T B*P B*star (fderiv ℝ T B A)
  have ha : ‖a‖=‖fderiv ℝ P B A‖:=by simp [a,norm_mul,ht]
  have hb : ‖b‖≤2*θ*‖fderiv ℝ T B A‖:=
    (conjugation_contact_norm _ _ _ ht).trans
      (by gcongr)
  have hs : ‖a+b‖^2≤(‖a‖+‖b‖)^2:=sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (norm_add_le _ _)
  have hb2 : ‖b‖^2≤(2*θ*‖fderiv ℝ T B A‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  change ‖a+b‖^2≤_
  have hab : ‖a+b‖^2≤2*‖a‖^2+2*‖b‖^2:=by
    nlinarith only [hs,sq_nonneg (‖a‖-‖b‖)]
  rw [ha] at hab
  nlinarith only [hab,hb2]

end Conjugation

def physicalChord (n : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (X : Tangent n) : ℍ := quaternion (holonomy (fun i=>rootedChart n V X (linkAt p i)))-1

lemma contDiff_physicalChord (n : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) :
    ContDiff ℝ ω (physicalChord n V p) := by
  unfold physicalChord
  have h (i : Fin 4):=contDiff_quaternion_rootedChart n V (linkAt p i)
  have hs (i : Fin 4) : ContDiff ℝ ω (fun X : Tangent n=>star (quaternion (rootedChart n V X (linkAt p i)))):=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h i)
  simpa only [physicalChord,holonomy,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star] using
    ((((h 0).mul (h 1)).mul (hs 2)).mul (hs 3)).sub
      (contDiff_const (c:=(1:ℍ)))

def rootConnector (n : ℕ) (V : Field n) (x y : Site 4 (doubleIndex n))
    (X : Tangent n) : ℍ := quaternion (WilsonKineticReference.connector (rootedChart n V X) x y)

private lemma root_walk_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤1) (x : Site 4 (doubleIndex n)) (ds : List (Fin 4)) :
    JetBoundAt (fun X : Tangent n=>quaternion (walk (rootedChart n V X) x ds)) B (3*(ds.length:ℝ)):=by
  induction ds generalizing x with
  | nil=>simpa only [walk,quaternion_one,List.length_nil,Nat.cast_zero,mul_zero] using
      (jet_one (E:=Tangent n) (x:=B))
  | cons μ ds ih=>
    have hl : JetBoundAt (fun X : Tangent n=>quaternion (rootedChart n V X (x,μ))) B 3:=
      ⟨contDiff_quaternion_rootedChart n V _,rooted_link_jet_bound n V B hB _⟩
    have hh:=jet_mul (by norm_num : (0:ℝ)≤3) (by positivity : (0:ℝ)≤3*(ds.length:ℝ)) hl (ih (x+step μ))
    simpa only [walk,quaternion_mul,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh

private lemma root_axis_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤1) (x : Site 4 (doubleIndex n)) (μ : Fin 4) (z : ℤ) :
    JetBoundAt (fun X : Tangent n=>quaternion (axisTransport (rootedChart n V X) x μ z)) B (3*(z.natAbs:ℝ)):=by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star,List.length_replicate] using
      jet_star (root_walk_jet n V B hB (x+z • step μ) (List.replicate z.natAbs μ))
  · simpa only [List.length_replicate] using root_walk_jet n V B hB x (List.replicate z.natAbs μ)

lemma rootConnector_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀i,‖B i‖≤1) (x y : Site 4 (doubleIndex n)) :
    JetBoundAt (rootConnector n V x y) B (3*(connectorLength x y:ℝ)):=by
  have h0:=root_axis_jet n V B hB (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs
  have h1:=root_axis_jet n V B hB (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs
  have h2:=root_axis_jet n V B hB (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs
  have h3:=root_axis_jet n V B hB (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs
  have hh:=jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by positivity) (jet_mul (by positivity) (by positivity) h0 h1) h2) h3
  convert hh using 1
  · funext X
    simp only [rootConnector,WilsonKineticReference.connector,quaternion_mul]
  · simp only [connectorLength,Fin.sum_univ_four,Nat.cast_add];ring

lemma contDiff_rootConnector (n : ℕ) (V : Field n) (x y : Site 4 (doubleIndex n)) :
    ContDiff ℝ ω (rootConnector n V x y):=(rootConnector_jet n V 0 (by simp) x y).1

lemma rootConnector_pair_depends (n : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) (X Y : Tangent n)
    (h : ∀i∈pairRootSupport n p y z,X i=Y i) :
    rootConnector n V p.1 y X=rootConnector n V p.1 y Y := by
  apply congrArg quaternion
  apply connector_depends
  intro e he
  apply rootedSection_depends
  intro i hi
  apply congrArg expChart
  exact h i (mem_biUnion.mpr ⟨e,mem_union_left _ (mem_union_left _ he),hi⟩)

lemma rootConnector_pair_bound (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖fderiv ℝ (rootConnector n V p.1 y) B A‖≤
      (3*(connectorLength p.1 y:ℝ))*‖projectSupport n (pairRootSupport n p y z) A‖ := by
  let S:=pairRootSupport n p y z
  let P:=projectSupport n S
  let F:=rootConnector n V p.1 y
  have hc:=contDiff_rootConnector n V p.1 y
  have he : F=F ∘ P := by
    funext X
    apply rootConnector_pair_depends n V p y z
    intro i hi
    simp only [P,S,projectSupport_apply,hi,ite_true]
  have hd : fderiv ℝ F B=(fderiv ℝ F (P B)).comp P := by
    calc
      _=fderiv ℝ (F ∘ P) B:=congrArg (fun f=>fderiv ℝ f B) he
      _=_:=by
        rw [fderiv_comp B ((hc.differentiable (by simp)).differentiableAt) P.differentiableAt,P.fderiv]
  have hPB (i : RootIndex n) : ‖P B i‖≤1:=by
    simp only [P,projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hj:=(rootConnector_jet n V (P B) hPB p.1 y).2 1
  rw [norm_iteratedFDeriv_one,pow_one] at hj
  change ‖fderiv ℝ F B A‖≤_
  rw [hd,ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

def transportedDerivative (n : ℕ) (V : Field n) (B A : Tangent n)
    (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) : ℍ :=
  rootConnector n V x p.1 B*(fderiv ℝ (physicalChord n V p) B A)*
    star (rootConnector n V x p.1 B)

def connectorContact (n : ℕ) (V : Field n) (B A : Tangent n)
    (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) : ℍ :=
  (fderiv ℝ (rootConnector n V x p.1) B A)*physicalChord n V p B*
      star (rootConnector n V x p.1 B)+
    rootConnector n V x p.1 B*physicalChord n V p B*
      star (fderiv ℝ (rootConnector n V x p.1) B A)

lemma basedChord_fderiv (n : ℕ) (V : Field n) (B A : Tangent n)
    (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    fderiv ℝ (fun X : Tangent n=>WilsonKineticCompletion.chord
      (basedPlaquette (rootedChart n V X) x p)) B A=
      transportedDerivative n V B A x p+connectorContact n V B A x p := by
  have he : (fun X : Tangent n=>WilsonKineticCompletion.chord
      (basedPlaquette (rootedChart n V X) x p))=
      (fun X=>rootConnector n V x p.1 X*physicalChord n V p X*star (rootConnector n V x p.1 X)) :=
    funext (fun X=>basedChord_eq (rootedChart n V X) x p)
  rw [he]
  exact conjugation_fderiv _ _
    ((contDiff_rootConnector n V x p.1).differentiable (by simp)).differentiableAt
    ((contDiff_physicalChord n V p).differentiable (by simp)).differentiableAt A

lemma transportedDerivative_norm (n : ℕ) (V : Field n) (B A : Tangent n)
    (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    ‖transportedDerivative n V B A x p‖=‖fderiv ℝ (physicalChord n V p) B A‖ := by
  simp only [transportedDerivative,rootConnector,norm_mul,norm_star,norm_quaternion,one_mul,mul_one]

lemma connectorContact_pair_norm (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖connectorContact n V B A p.1 (y,p.2)‖≤
      6*θ*(connectorLength p.1 y:ℝ)*‖projectSupport n (pairRootSupport n p y z) A‖ := by
  have hh:=conjugation_contact_norm (rootConnector n V p.1 y B)
    (physicalChord n V (y,p.2) B) (fderiv ℝ (rootConnector n V p.1 y) B A)
    (norm_quaternion _)
  change ‖connectorContact n V B A p.1 (y,p.2)‖≤_ at hh
  have hp:=mul_le_mul (mul_le_mul_of_nonneg_left (hF (y,p.2)) (by norm_num : (0:ℝ)≤2))
    (rootConnector_pair_bound n V B A hB p y z) (norm_nonneg _) (by positivity : 0≤2*θ)
  exact hh.trans (hp.trans_eq (by ring))

lemma norm_sum_smul_sq_le {ι : Type*} (s : Finset ι) (c g : ι→ℝ) (v : ι→ℍ)
    (hg : ∀i∈s,0≤g i) (hc : ∀i∈s,|c i|≤g i) :
    ‖∑i∈s,c i • v i‖^2≤(∑i∈s,g i)*(∑i∈s,g i*‖v i‖^2) := by
  have hn : ‖∑i∈s,c i • v i‖≤∑i∈s,g i*‖v i‖:=by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
  have hs:=sum_sq_le_sum_mul_sum_of_sq_le_mul s (f:=g) (g:=fun i=>g i*‖v i‖^2)
    (r:=fun i=>g i*‖v i‖) hg
    (fun i hi=>mul_nonneg (hg i hi) (sq_nonneg _)) (fun _ _=>by ring_nf;exact le_rfl)
  exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun i hi=>mul_nonneg (hg i hi) (norm_nonneg _)))).mpr hn).trans hs

lemma norm_sum_sq_le_double {ι : Type*} (s : Finset ι) (v : ι→ℍ) :
    ‖∑i∈s,v i‖^2≤∑i∈s,∑k∈s,‖v i‖*‖v k‖ := by
  have hh:=((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr (norm_sum_le s v))
  apply hh.trans_eq
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

def factorCoefficient (n j : ℕ) (p : Plaquette 4 (doubleIndex n)) (b : Bool)
    (y : Site 4 (doubleIndex n)) : ℝ :=
  if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re

lemma abs_factorCoefficient_le (n j : ℕ) (p : Plaquette 4 (doubleIndex n)) (b : Bool)
    (y : Site 4 (doubleIndex n)) :
    |factorCoefficient n j p b y|≤‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

def transportedRow (n j : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) : ℍ :=
  ∑y : Site 4 (doubleIndex n),factorCoefficient n j p b y • transportedDerivative n V B A p.1 (y,p.2)

def contactRow (n j : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) : ℍ :=
  ∑y : Site 4 (doubleIndex n),factorCoefficient n j p b y • connectorContact n V B A p.1 (y,p.2)

lemma transportedRow_norm_sq (n j : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    ‖transportedRow n j V B A p b‖^2≤WilsonKineticResponse.kernelBudget*
      ∑y : Site 4 (doubleIndex n),‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖fderiv ℝ (physicalChord n V (y,p.2)) B A‖^2 := by
  have hh:=norm_sum_smul_sq_le univ (factorCoefficient n j p b)
    (fun y=>‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖)
    (fun y=>transportedDerivative n V B A p.1 (y,p.2))
    (fun _ _=>norm_nonneg _) (fun y _=>abs_factorCoefficient_le n j p b y)
  simp only [transportedDerivative_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (WilsonKineticResponse.factorKernel_row_le _ _ _ _ _)
    (sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (sq_nonneg _))))

lemma connectorContact_pair_weighted (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z‖*
      (‖connectorContact n V B A p.1 (y,p.2)‖*‖connectorContact n V B A p.1 (z,p.2)‖)≤
      18*θ^2*WilsonKineticResponse.pairJetMajorant j p y z 2*
        (∑i∈pairRootSupport n p y z,‖A i‖^2) := by
  let S:=pairRootSupport n p y z
  let M:=∑i∈S,‖A i‖^2
  let L:ℝ:=2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)
  have hS : pairRootSupport n p z y=S:=by
    simp only [S,pairRootSupport,pairEdges,Finset.union_comm]
  have hy:=connectorContact_pair_norm n V B A hB hθ hF p y z
  have hz:=connectorContact_pair_norm n V B A hB hθ hF p z y
  rw [hS] at hz
  have hprod:=mul_le_mul hy hz (norm_nonneg _) (by positivity)
  have hp : ‖projectSupport n S A‖^2≤M:=projectSupport_square n S A
  have hL0 : 0≤L:=by dsimp [L];positivity
  have hLy : (connectorLength p.1 y:ℝ)≤L:=by
    dsimp [L];linarith only [Nat.cast_nonneg (α:=ℝ) (connectorLength p.1 y),Nat.cast_nonneg (α:=ℝ) (connectorLength p.1 z)]
  have hLz : (connectorLength p.1 z:ℝ)≤L:=by
    dsimp [L];linarith only [Nat.cast_nonneg (α:=ℝ) (connectorLength p.1 y),Nat.cast_nonneg (α:=ℝ) (connectorLength p.1 z)]
  have hLL : (connectorLength p.1 y:ℝ)*(connectorLength p.1 z:ℝ)≤L^2:=by
    simpa only [pow_two] using mul_le_mul hLy hLz (Nat.cast_nonneg _) hL0
  have hc : ‖connectorContact n V B A p.1 (y,p.2)‖*‖connectorContact n V B A p.1 (z,p.2)‖≤36*θ^2*L^2*M:=by
    calc
      _≤(36*θ^2*((connectorLength p.1 y:ℝ)*(connectorLength p.1 z:ℝ)))*‖projectSupport n S A‖^2:=by
        exact hprod.trans_eq (by dsimp only [S];ring)
      _≤(36*θ^2*L^2)*M:=mul_le_mul (mul_le_mul_of_nonneg_left hLL (by positivity)) hp
        (sq_nonneg _) (by positivity)
  have hh:=mul_le_mul_of_nonneg_left hc
    (mul_nonneg (norm_nonneg (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y))
      (norm_nonneg (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z)))
  exact hh.trans_eq (by unfold WilsonKineticResponse.pairJetMajorant;dsimp only [L,M,S];ring)

lemma contactRow_norm_sq (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    ‖contactRow n j V B A p b‖^2≤18*θ^2*
      ∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairJetMajorant j p y z 2*(∑i∈pairRootSupport n p y z,‖A i‖^2) := by
  have hh:=norm_sum_sq_le_double univ (fun y : Site 4 (doubleIndex n)=>
    factorCoefficient n j p b y • connectorContact n V B A p.1 (y,p.2))
  apply hh.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simp only [norm_smul,Real.norm_eq_abs]
  have hc:=mul_le_mul
    (mul_le_mul (abs_factorCoefficient_le n j p b y) (abs_factorCoefficient_le n j p b z)
      (abs_nonneg _) (norm_nonneg _))
    (le_refl (‖connectorContact n V B A p.1 (y,p.2)‖*‖connectorContact n V B A p.1 (z,p.2)‖))
    (by positivity) (by positivity)
  have he : |factorCoefficient n j p b y| *‖connectorContact n V B A p.1 (y,p.2)‖*
      (|factorCoefficient n j p b z| *‖connectorContact n V B A p.1 (z,p.2)‖)≤
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z‖*
      (‖connectorContact n V B A p.1 (y,p.2)‖*‖connectorContact n V B A p.1 (z,p.2)‖):=by
    calc
      _=|factorCoefficient n j p b y| * |factorCoefficient n j p b z| *
          (‖connectorContact n V B A p.1 (y,p.2)‖*‖connectorContact n V B A p.1 (z,p.2)‖):=by ring
      _≤_:=hc
  exact he.trans ((connectorContact_pair_weighted n j V B A hB hθ hF p y z).trans_eq (by ring))

lemma row_fderiv_split (n j : ℕ) (V : Field n) (B A : Tangent n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A=
      transportedRow n j V B A p b+contactRow n j V B A p b := by
  have hd : HasFDerivAt (fun X : Tangent n=>row j (rootedChart n V X) p b)
      (∑y : Site 4 (doubleIndex n),factorCoefficient n j p b y •
        fderiv ℝ (fun X : Tangent n=>WilsonKineticCompletion.chord
          (basedPlaquette (rootedChart n V X) p.1 (y,p.2))) B) B := by
    apply HasFDerivAt.fun_sum
    intro y _
    exact (((contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul (factorCoefficient n j p b y)
  have hh:=congrArg (fun D : Tangent n→L[ℝ] ℍ=>D A) hd.fderiv
  simp only [_root_.sum_apply,smul_apply] at hh
  rw [hh]
  simp_rw [basedChord_fderiv,smul_add]
  exact Finset.sum_add_distrib

def physicalDerivativeMass (n : ℕ) (V : Field n) (B A : Tangent n) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),‖fderiv ℝ (physicalChord n V p) B A‖^2

lemma physicalDerivativeMass_nonneg (n : ℕ) (V : Field n) (B A : Tangent n) :
    0≤physicalDerivativeMass n V B A:=sum_nonneg (fun _ _=>sq_nonneg _)

lemma kernel_curvature_sum_le (n j : ℕ) (V : Field n) (B A : Tangent n) :
    (∑p : Plaquette 4 (doubleIndex n),∑y : Site 4 (doubleIndex n),
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖fderiv ℝ (physicalChord n V (y,p.2)) B A‖^2)≤
      WilsonKineticResponse.kernelBudget*physicalDerivativeMass n V B A := by
  have hp (pl : Plane 4) :
      (∑x : Site 4 (doubleIndex n),∑y : Site 4 (doubleIndex n),
        ‖factorKernel (doubleIndex n) j pl.1.1 pl.1.2 x y‖*
          ‖fderiv ℝ (physicalChord n V (y,pl)) B A‖^2)≤
        WilsonKineticResponse.kernelBudget*∑y : Site 4 (doubleIndex n),
          ‖fderiv ℝ (physicalChord n V (y,pl)) B A‖^2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (WilsonKineticResponse.factorKernel_column_le _ _ _ _ _) (sq_nonneg _)
  rw [Fintype.sum_prod_type,Finset.sum_comm,physicalDerivativeMass,Fintype.sum_prod_type]
  conv_rhs=>rw [Finset.sum_comm,Finset.mul_sum]
  exact sum_le_sum (fun pl _=>hp pl)

lemma transportedRow_gram_le (n j : ℕ) (V : Field n) (B A : Tangent n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Bool) :
    (∑p∈T,‖transportedRow n j V B A p b‖^2)≤
      WilsonKineticResponse.kernelBudget^2*physicalDerivativeMass n V B A := by
  calc
    _≤∑p∈T,WilsonKineticResponse.kernelBudget*
        ∑y : Site 4 (doubleIndex n),‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
          ‖fderiv ℝ (physicalChord n V (y,p.2)) B A‖^2:=
      sum_le_sum (fun p _=>transportedRow_norm_sq n j V B A p b)
    _≤∑p : Plaquette 4 (doubleIndex n),WilsonKineticResponse.kernelBudget*
        ∑y : Site 4 (doubleIndex n),‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
          ‖fderiv ℝ (physicalChord n V (y,p.2)) B A‖^2:=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>by positivity [WilsonKineticResponse.kernelBudget_nonneg])
    _=WilsonKineticResponse.kernelBudget*(∑p : Plaquette 4 (doubleIndex n),
        ∑y : Site 4 (doubleIndex n),‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
          ‖fderiv ℝ (physicalChord n V (y,p.2)) B A‖^2):=by rw [Finset.mul_sum]
    _≤WilsonKineticResponse.kernelBudget*(WilsonKineticResponse.kernelBudget*physicalDerivativeMass n V B A):=
      mul_le_mul_of_nonneg_left (kernel_curvature_sum_le n j V B A) WilsonKineticResponse.kernelBudget_nonneg
    _=_:=by ring

lemma contactRow_gram_le (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Bool) :
    (∑p∈T,‖contactRow n j V B A p b‖^2)≤
      108*θ^2*WilsonKineticResponse.pairResponseBudget 3*mass A := by
  calc
    _≤∑p∈T,18*θ^2*(∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairJetMajorant j p y z 2*(∑i∈pairRootSupport n p y z,‖A i‖^2)):=
      sum_le_sum (fun p _=>contactRow_norm_sq n j V B A hB hθ hF p b)
    _=(18*θ^2)*(∑p∈T,∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairJetMajorant j p y z 2*(∑i∈pairRootSupport n p y z,‖A i‖^2)):=by rw [Finset.mul_sum]
    _≤(18*θ^2)*((6*WilsonKineticResponse.pairResponseBudget 3)*(∑i : RootIndex n,‖A i‖^2)):=
      mul_le_mul_of_nonneg_left (selected_pair_support_sum_le n j T (fun i=>‖A i‖^2) (fun _=>sq_nonneg _)) (by positivity)
    _=_:=by unfold mass;ring

lemma row_gram_le (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Bool) :
    (∑p∈T,‖fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A‖^2)≤
      2*WilsonKineticResponse.kernelBudget^2*physicalDerivativeMass n V B A+
        216*θ^2*WilsonKineticResponse.pairResponseBudget 3*mass A := by
  have hp (p : Plaquette 4 (doubleIndex n)) :
      ‖fderiv ℝ (fun X : Tangent n=>row j (rootedChart n V X) p b) B A‖^2≤
        2*‖transportedRow n j V B A p b‖^2+2*‖contactRow n j V B A p b‖^2:=by
    rw [row_fderiv_split]
    have hh:=((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le
      (transportedRow n j V B A p b) (contactRow n j V B A p b)))
    nlinarith only [hh,sq_nonneg (‖transportedRow n j V B A p b‖-‖contactRow n j V B A p b‖)]
  have hh:=sum_le_sum (fun p (_ : p∈T)=>hp p)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have hm:=transportedRow_gram_le n j V B A T b
  have he:=contactRow_gram_le n j V B A hB hθ hF T b
  nlinarith only [hh,hm,he]

lemma rootConnector_self (n : ℕ) (V : Field n) (x : Site 4 (doubleIndex n)) (X : Tangent n) :
    rootConnector n V x x X=1:=by
  simp [rootConnector,WilsonKineticReference.connector,axisTransport,walk]

lemma sourceRow_none_eq (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) :
    sourceRow n j V p none=fun X=>Real.sqrt wilsonReserve • physicalChord n V p X:=by
  funext X
  simp only [sourceRow,basedChord_eq]
  have hc : quaternion (WilsonKineticReference.connector (rootedChart n V X) p.1 p.1)=1:=
    rootConnector_self n V p.1 X
  rw [hc,star_one,one_mul,mul_one]
  rfl

lemma sourceRow_none_fderiv_norm_sq (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (B A : Tangent n) :
    ‖fderiv ℝ (sourceRow n j V p none) B A‖^2=
      wilsonReserve*‖fderiv ℝ (physicalChord n V p) B A‖^2 := by
  have hd:=(((contDiff_physicalChord n V p).differentiable (by simp)).differentiableAt.hasFDerivAt (x:=B)).const_smul
    (Real.sqrt wilsonReserve)
  have hh:=congrArg (fun D : Tangent n→L[ℝ] ℍ=>D A) hd.fderiv
  rw [sourceRow_none_eq]
  change ‖fderiv ℝ (Real.sqrt wilsonReserve • physicalChord n V p) B A‖^2=_
  rw [hh]
  simp only [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt wilsonReserve_pos.le]

def sourceCurlBudget : ℝ:=wilsonReserve+4*WilsonKineticResponse.kernelBudget^2

def sourceMassBudget : ℝ:=432*WilsonKineticResponse.pairResponseBudget 3

lemma sourceCurlBudget_pos : 0<sourceCurlBudget:=
  add_pos_of_pos_of_nonneg wilsonReserve_pos (by positivity)

lemma sourceMassBudget_nonneg : 0≤sourceMassBudget:=by
  unfold sourceMassBudget WilsonKineticResponse.pairResponseBudget
  positivity [WilsonKineticResponse.responseOrder_pos 3]

lemma sourceRow_gram_le (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∑p∈T,∑c : Option Bool,‖fderiv ℝ (sourceRow n j V p c) B A‖^2)≤
      sourceCurlBudget*physicalDerivativeMass n V B A+sourceMassBudget*θ^2*mass A := by
  have hn : (∑p∈T,‖fderiv ℝ (sourceRow n j V p none) B A‖^2)≤
      wilsonReserve*physicalDerivativeMass n V B A:=by
    simp_rw [sourceRow_none_fderiv_norm_sq]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>sq_nonneg _)) wilsonReserve_pos.le
  have hb (b : Bool) : (∑p∈T,‖fderiv ℝ (sourceRow n j V p (some b)) B A‖^2)≤
      2*WilsonKineticResponse.kernelBudget^2*physicalDerivativeMass n V B A+
        216*θ^2*WilsonKineticResponse.pairResponseBudget 3*mass A:=row_gram_le n j V B A hB hθ hF T b
  simp_rw [Fintype.sum_option]
  rw [Finset.sum_add_distrib]
  simp_rw [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  have ht:=hb true
  have hf:=hb false
  unfold sourceCurlBudget sourceMassBudget
  nlinarith only [hn,ht,hf]

lemma referenceCurvature_fderiv_apply (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (pc : T×Option Bool) :
    (fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A) pc=
      fderiv ℝ (sourceRow n j V pc.1.val pc.2) B A := by
  have hd:=(PiLp.hasFDerivAt_apply 2 (WilsonCurvatureSource.referenceCurvature n j V T B) pc).comp B
    (((WilsonCurvatureSource.contDiff_referenceCurvature n j V T).differentiable (by simp)).differentiableAt.hasFDerivAt)
  have hh:=congrArg (fun D : Tangent n→L[ℝ] ℍ=>D A) hd.fderiv
  change fderiv ℝ (sourceRow n j V pc.1.val pc.2) B A=
    (fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A) pc at hh
  exact hh.symm

lemma referenceCurvature_fderiv_norm_sq (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2=
      ∑p∈T,∑c : Option Bool,‖fderiv ℝ (sourceRow n j V p c) B A‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp_rw [referenceCurvature_fderiv_apply]
  exact Finset.sum_coe_sort T (fun p=>∑c : Option Bool,‖fderiv ℝ (sourceRow n j V p c) B A‖^2)

theorem referenceCurvature_kinetic_bound (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      sourceCurlBudget*physicalDerivativeMass n V B A+sourceMassBudget*θ^2*mass A := by
  rw [referenceCurvature_fderiv_norm_sq]
  exact sourceRow_gram_le n j V B A hB hθ hF T

lemma physicalChord_speed (n : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n)) (B A : Tangent n) :
    ‖fderiv ℝ (physicalChord n V p) B A‖≤
      ∑i : Fin 4,‖WilsonCycleSecondResponse.rootCoordinateL n (linkAt p i) A‖ := by
  have hF:=((contDiff_physicalChord n V p).differentiable (by simp)).differentiableAt (x:=B)
  have h0 : HasDerivAt (fun t : ℝ=>B+t • A) A 0:=by
    convert! ((hasDerivAt_id (0:ℝ)).smul_const A).const_add B using 1; simp
  have hD : HasDerivAt (fun t : ℝ=>physicalChord n V p (B+t • A))
      (fderiv ℝ (physicalChord n V p) B A) 0:=by
    have hf0 : HasFDerivAt (physicalChord n V p) (fderiv ℝ (physicalChord n V p) B) (B+(0:ℝ) • A):=by
      simpa only [zero_smul,add_zero] using hF.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 h0
  have hh:=WilsonConditionalSourceVariance.plaquette_speed_le n V B A p
  have he : deriv (fun t : ℝ=>physicalChord n V p (B+t • A)) 0=
      deriv (fun t : ℝ=>quaternion (holonomy (fun i=>rootedChart n V (B+t • A) (linkAt p i)))) 0:=by
    simp only [physicalChord,deriv_sub_const]
  rwa [←he,hD.deriv] at hh

lemma physicalDerivativeMass_le (n : ℕ) (V : Field n) (B A : Tangent n) :
    physicalDerivativeMass n V B A≤24*mass A := by
  calc
    _≤∑p : Plaquette 4 (doubleIndex n),4*(∑i : Fin 4,
        ‖WilsonCycleSecondResponse.rootCoordinateL n (linkAt p i) A‖^2):=by
      apply Finset.sum_le_sum
      intro p _
      have hh:=(sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr
        (physicalChord_speed n V p B A)
      apply hh.trans
      simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s:=Finset.univ)
          (f:=fun i : Fin 4=>‖WilsonCycleSecondResponse.rootCoordinateL n (linkAt p i) A‖)
    _=24*mass A:=by
      rw [←Finset.mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>‖WilsonCycleSecondResponse.rootCoordinateL n e A‖^2),
        WilsonConditionalSourceVariance.rootCoordinateL_mass]
      ring

lemma sourceCurlBudget_le : sourceCurlBudget≤4*WilsonKineticResponse.energyUpper:=by
  unfold sourceCurlBudget WilsonKineticResponse.energyUpper
  linarith only [wilsonReserve_pos]

lemma frozen_source_curl_budget : WilsonKineticResponse.sourceRate*sourceCurlBudget≤
    SU2WilsonAveragedStability.localHistoryCoercivity 4/4:=by
  have hh:=mul_le_mul_of_nonneg_left sourceCurlBudget_le WilsonKineticResponse.sourceRate_pos.le
  have hs:=WilsonKineticResponse.sourceRate_mul_upper
  nlinarith only [hh,hs]

def sourceCountingBudget : ℝ:=24*sourceCurlBudget+4*sourceMassBudget

lemma sourceCountingBudget_pos : 0<sourceCountingBudget:=by
  unfold sourceCountingBudget
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) sourceCurlBudget_pos)
    (mul_nonneg (by norm_num) sourceMassBudget_nonneg)

theorem referenceCurvature_counting_bound (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      sourceCountingBudget*mass A := by
  have hh:=referenceCurvature_kinetic_bound n j V B A hB (θ:=2) (by norm_num)
    (fun p=>by
      unfold physicalChord
      exact (norm_sub_le _ _).trans (by simp only [norm_quaternion,norm_one];norm_num)) T
  have hm:=mul_le_mul_of_nonneg_left (physicalDerivativeMass_le n V B A) sourceCurlBudget_pos.le
  unfold sourceCountingBudget
  nlinarith only [hh,hm]

def relativeRate (a b Θ : ℝ) : ℝ:=
  min (a/sourceCurlBudget) (b/(1+sourceMassBudget*Θ^2))

lemma relativeRate_pos {a b Θ : ℝ} (ha : 0<a) (hb : 0<b) : 0<relativeRate a b Θ:=by
  unfold relativeRate
  exact lt_min (div_pos ha sourceCurlBudget_pos) (div_pos hb (by positivity [sourceMassBudget_nonneg]))

lemma relativeRate_curl {a b Θ : ℝ} : relativeRate a b Θ*sourceCurlBudget≤a:=by
  exact (le_div_iff₀ sourceCurlBudget_pos).mp (min_le_left _ _)

lemma relativeRate_mass {a b Θ : ℝ} (ha : 0≤a) (hb : 0≤b) :
    relativeRate a b Θ*(sourceMassBudget*Θ^2)≤b:=by
  have hd : 0<1+sourceMassBudget*Θ^2:=by positivity [sourceMassBudget_nonneg]
  have hh:=(le_div_iff₀ hd).mp (min_le_right (a/sourceCurlBudget) (b/(1+sourceMassBudget*Θ^2)))
  change relativeRate a b Θ*(1+sourceMassBudget*Θ^2)≤b at hh
  have hq : 0≤relativeRate a b Θ:=le_min (div_nonneg ha sourceCurlBudget_pos.le) (div_nonneg hb hd.le)
  nlinarith only [hh,hq]

/-- A fixed kinetic-relative source constant, before volume, reference depth and fields. -/
theorem referenceCurvature_relative {a b Θ : ℝ} (ha : 0<a) (hb : 0<b) (hΘ : 0≤Θ)
    (n j : ℕ) (V : Field n) (B A : Tangent n) (hB : ∀i,‖B i‖≤1)
    (hF : ∀p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤Θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    relativeRate a b Θ*‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      a*physicalDerivativeMass n V B A+b*mass A := by
  have hq:=(relativeRate_pos (Θ:=Θ) ha hb).le
  have hh:=mul_le_mul_of_nonneg_left (referenceCurvature_kinetic_bound n j V B A hB hΘ hF T) hq
  have hc:=mul_le_mul_of_nonneg_right (relativeRate_curl (a:=a) (b:=b) (Θ:=Θ))
    (physicalDerivativeMass_nonneg n V B A)
  have hm:=mul_le_mul_of_nonneg_right (relativeRate_mass (Θ:=Θ) ha.le hb.le) (show 0≤mass A from sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖A i‖))
  nlinarith only [hh,hc,hm]

/-- Retained regularity gives the fine curvature threshold used in the kinetic comparison. -/
theorem referenceCurvature_regular_chart {θ r : ℝ} (hθ : 0≤θ) (hr : 0≤r) (hr1 : r≤1)
    (n j : ℕ) (V : Field n)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤r) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      sourceCurlBudget*physicalDerivativeMass n V B A+sourceMassBudget*(θ+12*r)^2*mass A := by
  exact referenceCurvature_kinetic_bound n j V B A (fun i=>(hB i).trans hr1)
    (by positivity : 0≤θ+12*r)
    (fun p=>WilsonConditionalReferenceCoercivity.fine_curvature_chart n V hθ hr hr1 hV B hB p) T

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureTransport
