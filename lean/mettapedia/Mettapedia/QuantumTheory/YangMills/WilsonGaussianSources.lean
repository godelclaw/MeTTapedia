import Mettapedia.ProbabilityTheory.GaussianQuadraticSources
import Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality

/-!
# Selected reference sources in the actual Wilson Gaussian recursion

The positive nonlinear Wilson reference has three real scalar rows per
selected plaquette and color. Its identity tangent is the actual generated
Schur precision. Selected rows are retained explicitly in the conditional
Gaussian source and its source-dependent minimum shift.

The statements concern the complete quadratic reference. Generated nonlinear
remainders, full Haar bad regions and their interfaces remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonGaussianSources
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedSchur SU2WilsonAveragedStiffness SU2WilsonAveragedConditionalLocality
open WilsonKineticReference WilsonMaxwellBlock
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources

def kineticPrecision (n j : ℕ) : Matrix (Link 4 n) (Link 4 n) ℂ :=
  generatedPrecision n 4 (fun _ _=>1) j
    (maxwellPrecision (scaleIndex n (j+1)) (fun _=>1))

lemma kineticPrecision_real (n j : ℕ) : ∀e f,(kineticPrecision n j e f).im=0 :=
  generatedPrecision_one_real n 4 j _ (maxwellPrecision_one_real _)

lemma kineticPrecision_isHermitian (n j : ℕ) : (kineticPrecision n j).IsHermitian :=
  generatedPrecision_isHermitian n 4 (fun _ _=>1) j _
    (Matrix.isHermitian_conjTranspose_mul_self _)

def curvatureRow {n : ℕ} (p : Plaquette 4 n) : (Link 4 n→ℂ)→ₗ[ℂ]ℂ :=
  (LinearMap.proj p).comp (SU2WilsonAveragedGaussian.curlL (fun _=>1))

lemma curvatureRow_apply {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n→ℂ) :
    curvatureRow p A=WilsonMaxwellBlock.curl A p := by
  simp only [curvatureRow,LinearMap.comp_apply,LinearMap.proj_apply,
    SU2WilsonAveragedGaussian.curlL_apply,WilsonMaxwellBlock.curl,
    WilsonMaxwellBlock.curlAt,MaxwellAveragedBackground.curlAt,one_mul]

def factorRow {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool) :
    (Link 4 n→ℂ)→ₗ[ℂ]ℂ :=
  ∑y : Site 4 n,((if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re : ℝ):ℂ) • curvatureRow (y,p.2)

lemma factorRow_apply {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool) (A : Link 4 n→ℂ) :
    factorRow j p b A=∑y : Site 4 n,
      ((if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re : ℝ):ℂ)*
          WilsonMaxwellBlock.curl A (y,p.2) := by
  simp only [factorRow,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,curvatureRow_apply]

lemma curl_realEmbed {n : ℕ} (A : Link 4 n→ℝ) (p : Plaquette 4 n) :
    WilsonMaxwellBlock.curl (realEmbed A) p=((WilsonMaxwellBlock.curl A p:ℝ):ℂ) := by
  change WilsonMaxwellBlock.curl (fun e=>(A e:ℂ)) p=_
  exact curl_ofReal A p

lemma factorRow_real {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool) (A : Link 4 n→ℝ) :
    factorRow j p b (realEmbed A)=((scalarRow j (WilsonMaxwellBlock.curl A) p b:ℝ):ℂ) := by
  simp only [factorRow_apply,curl_realEmbed,scalarRow,
    Complex.ofReal_sum,Complex.ofReal_mul]

def sourceRow {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (k : Fin 3) : (Link 4 n→ℂ)→ₗ[ℂ]ℂ :=
  if k=0 then (Real.sqrt wilsonReserve:ℂ) • curvatureRow p
  else if k=1 then factorRow j p false else factorRow j p true

def selectedMap {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    (Link 4 n→ℂ)→ₗ[ℂ](T×Fin 3→ℂ) :=
  LinearMap.pi (fun r=>sourceRow j r.1.1 r.2)

def selectedMatrix {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    Matrix (T×Fin 3) (Link 4 n) ℂ := LinearMap.toMatrix' (selectedMap j T)

lemma selectedMatrix_mulVec {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (A : Link 4 n→ℂ) (r : T×Fin 3) :
    (selectedMatrix j T*ᵥA) r=sourceRow j r.1.1 r.2 A := by
  rw [selectedMatrix,LinearMap.toMatrix'_mulVec]
  rfl

lemma sourceRow_real {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (k : Fin 3) (A : Link 4 n→ℝ) :
    sourceRow j p k (realEmbed A)=
      if k=0 then ((Real.sqrt wilsonReserve*WilsonMaxwellBlock.curl A p:ℝ):ℂ)
      else if k=1 then ((scalarRow j (WilsonMaxwellBlock.curl A) p false:ℝ):ℂ)
      else ((scalarRow j (WilsonMaxwellBlock.curl A) p true:ℝ):ℂ) := by
  unfold sourceRow
  split_ifs
  · simp only [LinearMap.smul_apply,smul_eq_mul,curvatureRow_apply,curl_realEmbed,Complex.ofReal_mul]
  · exact factorRow_real j p false A
  · exact factorRow_real j p true A

lemma selectedMatrix_real {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    ∀r e,(selectedMatrix j T r e).im=0 := by
  intro r e
  change (sourceRow j r.1.1 r.2 (Pi.single e (1:ℂ))).im=0
  rw [←realEmbed_single e,sourceRow_real]
  split_ifs <;> rfl

def selectedScalarQuadratic {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (A : Link 4 n→ℝ) : ℝ :=
  ∑p∈T,(wilsonReserve*(WilsonMaxwellBlock.curl A p)^2+
    (scalarRow j (WilsonMaxwellBlock.curl A) p false)^2+
    (scalarRow j (WilsonMaxwellBlock.curl A) p true)^2)

lemma selected_norm_real {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (A : Link 4 n→ℝ) :
    (∑r : T×Fin 3,‖(selectedMatrix j T*ᵥrealEmbed A) r‖^2)=selectedScalarQuadratic j T A := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,selectedMatrix_mulVec,sourceRow_real]
  norm_num only [Fin.isValue,ite_true,ite_false]
  simp only [show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide,ite_false]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt wilsonReserve_pos.le]
  exact Finset.sum_coe_sort (s:=T) (f:=fun p : Plaquette 4 n=>
    wilsonReserve*(WilsonMaxwellBlock.curl A p)^2+
      (scalarRow j (WilsonMaxwellBlock.curl A) p false)^2+
      (scalarRow j (WilsonMaxwellBlock.curl A) p true)^2)

lemma selectedScalarQuadratic_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (A : Link 4 n→ℝ) : selectedScalarQuadratic j T A≤scalarQuadratic j A := by
  unfold selectedScalarQuadratic scalarQuadratic
  exact sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _=>by positivity [wilsonReserve_pos])

lemma selected_norm_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (A : Link 4 n→ℂ) :
    (∑r : T×Fin 3,‖(selectedMatrix j T*ᵥA) r‖^2)≤quadratic (kineticPrecision n j) A := by
  rw [normSquare_real_split _ (selectedMatrix_real j T),selected_norm_real,selected_norm_real,
    quadratic_real_split _ (kineticPrecision_real n j)]
  have hr:=scalarQuadratic_eq_generatedPrecision n j (fun e=>(A e).re)
  have hi:=scalarQuadratic_eq_generatedPrecision n j (fun e=>(A e).im)
  change scalarQuadratic j (fun e=>(A e).re)=quadratic (kineticPrecision n j) (realEmbed (fun e=>(A e).re)) at hr
  change scalarQuadratic j (fun e=>(A e).im)=quadratic (kineticPrecision n j) (realEmbed (fun e=>(A e).im)) at hi
  rw [←hr,←hi]
  exact add_le_add (selectedScalarQuadratic_le j T _) (selectedScalarQuadratic_le j T _)

/-- The selected real rows have the exact three-color Hessian of the
nonlinear positive Wilson reference, including its ordered connectors.
The corresponding quadratic Taylor coefficient is one half of this sum. -/
theorem selected_energy_hessian (n j : ℕ) (T : Finset (Plaquette 4 n))
    (A : Link 4 n→Vector) :
    HasDerivAt (deriv (fun t : ℝ=>energy j T (fun e=>expChart (t • A e))))
      (∑k : Fin 3,∑r : T×Fin 3,
        ‖(selectedMatrix j T*ᵥrealEmbed (fun e=>A e k)) r‖^2) 0 := by
  have hu (e : Link 4 n) : ContDiff ℝ 2 (fun t=>quaternion (expChart (t • A e))) :=
    SU2WilsonAveragedHessian.contDiff_expChart (A e)
  have hd (p : T):=energyTerm_hessian_flat j
    (fun t e=>expChart (t • A e)) hu (by ext e;simp) p.1
  simp only [SU2WilsonAveragedHessian.deriv_holonomy,norm_imaginary] at hd
  have hs:=SU2WilsonAveragedHessian.hasDerivAt_deriv_sum _ _
    (fun p : T=>Filter.Eventually.of_forall (fun t=>
      ((contDiff_energyTerm_curve j _ hu p.1).differentiable (by norm_num)).differentiableAt)) hd
  have hf : (fun t : ℝ=>∑p : T,energyTerm j (fun e=>expChart (t • A e)) p.1)=
      (fun t : ℝ=>energy j T (fun e=>expChart (t • A e))) := by
    funext t
    exact Finset.sum_coe_sort (s:=T) (f:=fun p=>energyTerm j (fun e=>expChart (t • A e)) p)
  rw [hf] at hs
  have he : (∑p : T,(wilsonReserve*‖WilsonMaxwellBlock.curl A p.1‖^2+
      ‖linearRow j (fun q=>imaginary (WilsonMaxwellBlock.curl A q)) p.1 false‖^2+
      ‖linearRow j (fun q=>imaginary (WilsonMaxwellBlock.curl A q)) p.1 true‖^2))=
      ∑k : Fin 3,∑r : T×Fin 3,
        ‖(selectedMatrix j T*ᵥrealEmbed (fun e=>A e k)) r‖^2 := by
    simp_rw [selected_norm_real]
    simp only [selectedScalarQuadratic]
    rw [Finset.sum_comm]
    rw [←Finset.sum_coe_sort (s:=T) (f:=fun p : Plaquette 4 n=>
      ∑k : Fin 3,(wilsonReserve*(WilsonMaxwellBlock.curl (fun e=>A e k) p)^2+
        (scalarRow j (WilsonMaxwellBlock.curl (fun e=>A e k)) p false)^2+
        (scalarRow j (WilsonMaxwellBlock.curl (fun e=>A e k)) p true)^2))]
    apply Finset.sum_congr rfl
    intro p _
    simp_rw [EuclideanSpace.real_norm_sq_eq,linearRow_norm_components,curl_component]
    simp only [Finset.mul_sum,Finset.sum_add_distrib]
  rw [he] at hs
  exact hs


lemma conditional_identity (n j : ℕ) :
    generatedConditional n j 4 (fun _ _=>1)=
      conditionalPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j) := by
  simp only [generatedConditional,kineticPrecision,Circle.coe_one,one_pow]

def rootSource {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Matrix (T×Fin 3) (RootIndex n) ℂ := selectedMatrix j T*extendMatrix n

lemma rootSource_mulVec {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n→ℂ) : rootSource j T*ᵥa=selectedMatrix j T*ᵥSU2WilsonAveragedGaussian.extendL n a := by
  rw [rootSource,←Matrix.mulVec_mulVec,extendMatrix_mulVec]

lemma rootSource_real {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∀r i,(rootSource j T r i).im=0 :=
  real_entries_mul _ _ (selectedMatrix_real j T) (extendMatrix_real n)

lemma rootSource_domination (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n→ℂ) :
    (∑r : T×Fin 3,‖(rootSource j T*ᵥa) r‖^2)≤
      quadratic (generatedConditional n j 4 (fun _ _=>1)) a := by
  rw [rootSource_mulVec,conditional_identity]
  apply (selected_norm_le j T _).trans
  change quadratic (kineticPrecision (doubleIndex n) j) _≤
    quadratic (conditionalPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) a
  rw [conditionalPrecision_quadratic]
  have hp : 0≤MaxwellAveragedBackgroundSoft.mass
      (MaxwellAveragedBackground.block (fun _=>1) (SU2WilsonAveragedGaussian.extendL n a)) :=
    sum_nonneg (fun _ _=>sq_nonneg _)
  linarith only [hp]

def meanLift (n j : ℕ) (V : Link 4 n→ℂ) : RootIndex n→ℂ :=
  stationaryRoot n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j) V

lemma meanLift_real (n j : ℕ) (V : Link 4 n→ℝ) : ∀i,(meanLift n j (realEmbed V) i).im=0 := by
  have hH:=generatedConditional_identity_real n j
  rw [conditional_identity] at hH
  have hQ:=real_entries_conjTranspose _ (rootBlockMatrix_one_real n)
  have hv:=mulVec_im_zero _ hQ (realEmbed V) (fun _=>rfl)
  have hd : ∀i,(((4:ℂ) • ((rootBlockMatrix n (fun _=>1)).conjTranspose*ᵥrealEmbed V)) i).im=0 := by
    intro i
    norm_num [Pi.smul_apply,smul_eq_mul,Complex.mul_im,hv]
  exact mulVec_im_zero _ (real_entries_inv _ hH) _ hd

/-- The exact current conditional quadratic retains its generated coarse
Schur cost, including gauge and harmonic zero modes of the coarse form. -/
theorem conditional_cost_split (n j : ℕ) (V : Link 4 n→ℂ) (a : RootIndex n→ℂ) :
    quadratic (kineticPrecision (doubleIndex n) j) (SU2WilsonAveragedGaussian.extendL n a)+
      4*MaxwellAveragedBackgroundSoft.mass
        (V-MaxwellAveragedBackground.block (fun _=>1) (SU2WilsonAveragedGaussian.extendL n a))=
    quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V+
      quadratic (generatedConditional n j 4 (fun _ _=>1)) (a-meanLift n j V) := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  rw [conditional_identity] at hp
  have h:=penalized_cost_split
    ((extendMatrix n).conjTranspose*kineticPrecision (doubleIndex n) j*extendMatrix n)
    (rootBlockMatrix n (fun _=>1)) 4 hp V a
  rw [restricted_quadratic,extendMatrix_mulVec] at h
  simpa only [conditionalPrecision,eliminatedPrecision,meanLift,stationaryRoot,
    conditional_identity,rootBlockMatrix_mulVec,
    SU2WilsonAveragedGaussian.blockL_apply,MaxwellAveragedBackgroundSoft.mass,Pi.sub_apply] using h

/-- The selected mean source is a produced retained quadratic form. -/
def retainedMeanEnergy (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Link 4 n→ℂ) : ℝ := (∑r : T×Fin 3,‖(rootSource j T*ᵥmeanLift n j V) r‖^2)/2

lemma retainedMeanEnergy_nonneg (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Link 4 n→ℂ) : 0≤retainedMeanEnergy n j T V := by
  unfold retainedMeanEnergy
  positivity

/-- The selected transported mean source is bounded by the actual coarse
Schur energy. It is not replaced by an entropy constant. -/
theorem retainedMeanEnergy_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Link 4 n→ℂ) :
    retainedMeanEnergy n j T V≤
      quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V/2 := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  rw [conditional_identity] at hp
  have h:=stationaryRoot_cost n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j) hp V
  have hs:=selected_norm_le j T (SU2WilsonAveragedGaussian.extendL n (meanLift n j V))
  have hb : 0≤MaxwellAveragedBackgroundSoft.mass
      (V-MaxwellAveragedBackground.block (fun _=>1) (SU2WilsonAveragedGaussian.extendL n (meanLift n j V))) :=
    sum_nonneg (fun _ _=>sq_nonneg _)
  unfold retainedMeanEnergy
  rw [rootSource_mulVec]
  change quadratic (kineticPrecision (doubleIndex n) j) (SU2WilsonAveragedGaussian.extendL n (meanLift n j V))+
    4*MaxwellAveragedBackgroundSoft.mass
      (V-MaxwellAveragedBackground.block (fun _=>1) (SU2WilsonAveragedGaussian.extendL n (meanLift n j V)))=_ at h
  linarith only [hs,h,hb]

def retainedMinimumShift (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (t : ℝ) (V : Link 4 n→ℂ) : ℝ :=
  minimumShift (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t (meanLift n j V)

theorem retainedMinimumShift_bounds (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ) :
    t*retainedMeanEnergy n j T V≤retainedMinimumShift n j T t V ∧
      retainedMinimumShift n j T t V≤t/(1-t)*retainedMeanEnergy n j T V := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have h:=minimumShift_bounds _ _ hp (rootSource_domination n j T) ht ht1 (meanLift n j V)
  simpa only [retainedMeanEnergy,retainedMinimumShift,mul_div_assoc] using h

/-- The exact shifted charged expectation has a row-count entropy bound
uniform in volume, the number of prior eliminations, beta and retained fields. -/
theorem charged_source_entropy (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ) :
    0≤Real.log (∫z : RootIndex n→ℂ,
      Real.exp (t*β*sourceEnergy (rootSource j T) (meanLift n j V) z)
        ∂conditionalGaussianLaw n j β (fun _ _=>1))-β*retainedMinimumShift n j T t V ∧
    Real.log (∫z : RootIndex n→ℂ,
      Real.exp (t*β*sourceEnergy (rootSource j T) (meanLift n j V) z)
        ∂conditionalGaussianLaw n j β (fun _ _=>1))-β*retainedMinimumShift n j T t V≤
      -3*(T.card:ℝ)*Real.log (1-t) := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have h:=sourceEnergy_scaled_entropy _ _ hp (rootSource_domination n j T) hβ ht ht1 (meanLift n j V)
  simpa only [conditionalGaussianLaw,retainedMinimumShift,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,neg_mul,mul_comm (T.card:ℝ) 3] using h


lemma rootSource_fine_domination (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n→ℂ) :
    (∑r : T×Fin 3,‖(rootSource j T*ᵥa) r‖^2)≤
      quadratic ((extendMatrix n).conjTranspose*kineticPrecision (doubleIndex n) j*extendMatrix n) a := by
  rw [restricted_quadratic,extendMatrix_mulVec,rootSource_mulVec]
  exact selected_norm_le j T _

/-- The actual fine precision after inserting the selected source. -/
def sourcedFinePrecision (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (t : ℝ) : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ :=
  tiltedPrecision (kineticPrecision (doubleIndex n) j) (selectedMatrix j T) t

lemma sourcedConditional_identity (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    conditionalPrecision n 4 (fun _=>1) (sourcedFinePrecision n j T t)=
      tiltedPrecision (generatedConditional n j 4 (fun _ _=>1)) (rootSource j T) t := by
  rw [conditional_identity]
  simp only [conditionalPrecision,sourcedFinePrecision,tiltedPrecision,rootSource,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]
  abel

/-- The sourced coarse form is produced by the same elimination map,
with the soft penalty unchanged and the selected fine source inserted. -/
def sourcedCoarsePrecision (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (t : ℝ) : Matrix (Link 4 n) (Link 4 n) ℂ :=
  eliminatedPrecision n 4 (fun _=>1) (sourcedFinePrecision n j T t)

/-- Exact retained source matching, with every off-diagonal coarse term
kept in the difference of the two generated Schur forms. -/
theorem retainedMinimumShift_eq_schur (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ) :
    retainedMinimumShift n j T t V=
      (quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V-
        quadratic (sourcedCoarsePrecision n j T t) V)/2 := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have hT:=tiltedPrecision_posDef _ _ hp (rootSource_domination n j T) ht ht1
  rw [conditional_identity] at hp hT
  have h:=penalized_minimumShift_eq
    ((extendMatrix n).conjTranspose*kineticPrecision (doubleIndex n) j*extendMatrix n)
    (rootBlockMatrix n (fun _=>1)) (rootSource j T) 4 t hp hT V
  unfold retainedMinimumShift meanLift stationaryRoot sourcedCoarsePrecision eliminatedPrecision
  rw [sourcedConditional_identity,conditional_identity]
  simpa only [conditionalPrecision] using h

/-- The exact minimum shift fits the unchanged coarse kinetic rate.
The source is paid by the fine part, leaving the soft penalty intact. -/
theorem retainedMinimumShift_same_rate (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ) :
    retainedMinimumShift n j T t V≤
      t*quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V/2 := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  rw [conditional_identity] at hp
  have h:=penalized_minimumShift_le
    ((extendMatrix n).conjTranspose*kineticPrecision (doubleIndex n) j*extendMatrix n)
    (rootBlockMatrix n (fun _=>1)) (rootSource j T)
    (by norm_num : (0:ℝ)≤4) ht ht1 hp (rootSource_fine_domination n j T) V
  simpa only [retainedMinimumShift,conditional_identity,meanLift,stationaryRoot,
    conditionalPrecision,eliminatedPrecision] using h

/-- Gauge and harmonic null directions of the coarse quadratic form
have no retained minimum price. No counting-metric gap is imposed on them. -/
theorem retainedMinimumShift_zero (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : Link 4 n→ℂ)
    (hV : quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V=0) :
    retainedMinimumShift n j T t V=0 := by
  have hu:=retainedMinimumShift_same_rate n j T ht ht1 V
  have hl:=(retainedMinimumShift_bounds n j T ht ht1 V).1
  rw [hV,mul_zero,zero_div] at hu
  exact le_antisymm hu ((mul_nonneg ht (retainedMeanEnergy_nonneg n j T V)).trans hl)

def neutralMean (n j : ℕ) (V : Link 4 n→ℝ) : RootIndex n→ℝ :=
  fun i=>(meanLift n j (realEmbed V) i).re

lemma neutralMean_embed (n j : ℕ) (V : Link 4 n→ℝ) :
    realEmbed (neutralMean n j V)=meanLift n j (realEmbed V) := by
  funext i
  apply Complex.ext
  · rfl
  · exact (meanLift_real n j V i).symm

/-- The selected fine-reference energy evaluated on the true conditional
Gaussian mean plus innovation, with one neutral and two charged colors. -/
def colorSourceEnergy (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : (Link 4 n→ℝ)×(Link 4 n→ℂ))
    (z : (RootIndex n→ℝ)×(RootIndex n→ℂ)) : ℝ :=
  sourceEnergy (rootSource j T) (realEmbed (neutralMean n j V.1)) (realEmbed z.1)+
    sourceEnergy (rootSource j T) (meanLift n j V.2) z.2

def colorMinimumShift (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (t : ℝ) (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) : ℝ :=
  retainedMinimumShift n j T t (realEmbed V.1)+retainedMinimumShift n j T t V.2

lemma colorSource_moment_split (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β : ℝ} (hβ : 0<β) (t : ℝ) (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    (∫z,Real.exp (t*β*colorSourceEnergy n j T V z)
      ∂conditionalColorGaussianLaw n j β (fun _ _=>1))=
    (∫z : RootIndex n→ℝ,Real.exp (t*β*sourceEnergy (rootSource j T)
        (realEmbed (neutralMean n j V.1)) (realEmbed z))
      ∂conditionalNeutralGaussianLaw n j β)*
    (∫z : RootIndex n→ℂ,Real.exp (t*β*sourceEnergy (rootSource j T) (meanLift n j V.2) z)
      ∂conditionalGaussianLaw n j β (fun _ _=>1)) := by
  let _:=conditionalNeutralGaussian_isProbability n j hβ
  let _:=conditionalGaussian_isProbability n j hβ (fun _ _=>1) (by intros;simp)
  simp only [conditionalColorGaussianLaw,colorSourceEnergy,mul_add,Real.exp_add]
  exact integral_prod_mul (L:=ℝ)
    (fun z : RootIndex n→ℝ=>Real.exp (t*β*sourceEnergy (rootSource j T)
      (realEmbed (neutralMean n j V.1)) (realEmbed z)))
    (fun z : RootIndex n→ℂ=>Real.exp (t*β*sourceEnergy (rootSource j T) (meanLift n j V.2) z))

/-- Selected-source entropy for the actual three-color Gaussian
conditional at every volume and every number of earlier eliminations.
The numerical coefficient is nine halves per selected plaquette. -/
theorem color_source_entropy (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1)
    (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    0≤Real.log (∫z,Real.exp (t*β*colorSourceEnergy n j T V z)
      ∂conditionalColorGaussianLaw n j β (fun _ _=>1))-β*colorMinimumShift n j T t V ∧
    Real.log (∫z,Real.exp (t*β*colorSourceEnergy n j T V z)
      ∂conditionalColorGaussianLaw n j β (fun _ _=>1))-β*colorMinimumShift n j T t V≤
      -(9/2:ℝ)*(T.card:ℝ)*Real.log (1-t) := by
  have hp:=generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (by intros;simp)
  have hr:=sourceEnergy_scaled_real_entropy _ _ hp (generatedConditional_identity_real n j)
    (rootSource_real j T) (rootSource_domination n j T) hβ ht ht1 (neutralMean n j V.1)
  have hc:=sourceEnergy_scaled_entropy _ _ hp (rootSource_domination n j T) hβ ht ht1 (meanLift n j V.2)
  have hpr:=sourceEnergy_scaled_real_moment_pos _ _ hp (generatedConditional_identity_real n j)
    (rootSource_real j T) (rootSource_domination n j T) hβ ht ht1 (neutralMean n j V.1)
  have hpc:=sourceEnergy_scaled_moment_pos _ _ hp (rootSource_domination n j T) hβ ht ht1 (meanLift n j V.2)
  rw [colorSource_moment_split n j T hβ t V]
  simp only [conditionalNeutralGaussianLaw,conditionalGaussianLaw]
  rw [Real.log_mul hpr.ne' hpc.ne']
  simp only [colorMinimumShift,retainedMinimumShift,←neutralMean_embed n j V.1]
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hr hc
  constructor <;> linarith only [hr.1,hr.2,hc.1,hc.2]

/-- The retained minimum remains an explicit quadratic source. Its
all-mode kinetic upper bound uses the same source rate, without transport losses. -/
theorem colorMinimumShift_same_rate (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    colorMinimumShift n j T t V≤
      t*(quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) (realEmbed V.1)+
        quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V.2)/2 := by
  have hr:=retainedMinimumShift_same_rate n j T ht ht1 (realEmbed V.1)
  have hc:=retainedMinimumShift_same_rate n j T ht ht1 V.2
  unfold colorMinimumShift
  linarith only [hr,hc]

/-- The produced three-color retained source is exactly the difference
of the two coarse Schur energies, with their original one-half convention. -/
theorem colorMinimumShift_eq_schur (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    colorMinimumShift n j T t V=
      (quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) (realEmbed V.1)+
        quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V.2-
        (quadratic (sourcedCoarsePrecision n j T t) (realEmbed V.1)+
          quadratic (sourcedCoarsePrecision n j T t) V.2))/2 := by
  unfold colorMinimumShift
  rw [retainedMinimumShift_eq_schur n j T ht ht1,retainedMinimumShift_eq_schur n j T ht ht1]
  ring

/-- The finite-row entropy price is linear in the source rate on its
fixed half interval. -/
lemma entropyPrice_le {t : ℝ} (ht : 0≤t) (ht2 : t≤1/2) :
    -Real.log (1-t)≤2*t := by
  have hp : 0<1-t := by linarith only [ht2]
  have hl:=Real.one_sub_inv_le_log_of_pos hp
  have hi : 1/(1-t)≤1+2*t := (div_le_iff₀ hp).mpr (by nlinarith only [ht,ht2])
  rw [one_div] at hi
  linarith only [hl,hi]

/-- Fresh, same-rate source control for the complete three-color
Gaussian conditional. The coarse energy and selected entropy are explicit;
neither coefficient is transported through previous integration steps. -/
theorem color_source_le_coarse (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht2 : t≤1/2)
    (V : (Link 4 n→ℝ)×(Link 4 n→ℂ)) :
    Real.log (∫z,Real.exp (t*β*colorSourceEnergy n j T V z)
      ∂conditionalColorGaussianLaw n j β (fun _ _=>1))≤
      t*β*(quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) (realEmbed V.1)+
        quadratic (eliminatedPrecision n 4 (fun _=>1) (kineticPrecision (doubleIndex n) j)) V.2)/2+
      9*t*(T.card:ℝ) := by
  have ht1 : t<1 := by linarith only [ht2]
  have he:=(color_source_entropy n j T hβ ht ht1 V).2
  have hm:=mul_le_mul_of_nonneg_left (colorMinimumShift_same_rate n j T ht ht1 V) hβ.le
  have hl:=mul_le_mul_of_nonneg_left (entropyPrice_le ht ht2)
    (by positivity : 0≤(9/2:ℝ)*(T.card:ℝ))
  nlinarith only [he,hm,hl]

#print axioms selected_energy_hessian
#print axioms color_source_entropy
#print axioms retainedMinimumShift_eq_schur
#print axioms retainedMinimumShift_same_rate
#print axioms retainedMinimumShift_zero
#print axioms colorMinimumShift_eq_schur
#print axioms color_source_le_coarse

end Mettapedia.QuantumTheory.YangMills.WilsonGaussianSources
