import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy

/-!
# Color selection under actual full-Haar Wilson fibers

Global conjugation at the identity background forces first color-coordinate
means and mixed-color second moments to vanish. Every complementary Haar
variable is integrated, at arbitrary finite depth and real parameters.
Constant Cartan backgrounds retain the charged first-moment and
neutral-charged covariance cancellations, without trivializing holonomy.

The argument does not reverse all colors simultaneously. In particular,
three-color scalar triple products are not forced to vanish. This pays a
symmetry cancellation, not the remaining fourth moments, bad-region bounds
or nonlinear fluctuation reserve at general retained backgrounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarColor
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedLinearization
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedRelativeEntropy
open WilsonBlockElimination

private def axisQuaternion (k : Fin 3) : ℍ :=
  ![⟨0,0,0,1⟩,⟨0,0,1,0⟩,⟨0,1,0,0⟩] k

private lemma norm_axisQuaternion (k : Fin 3) : ‖axisQuaternion k‖=1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (axisQuaternion k)
  have hs : Quaternion.normSq (axisQuaternion k)=1 := by
    fin_cases k <;> norm_num [axisQuaternion,Quaternion.normSq_def']
  rw [hs] at h
  nlinarith [norm_nonneg (axisQuaternion k)]

/-- A genuine SU(2) half-turn about each of the three color axes. -/
def axisTurn (k : Fin 3) : SU2 :=
  ⟨SU2WilsonCoordinates.matrix (axisQuaternion k),matrix_mem _ (norm_axisQuaternion k)⟩

private lemma quaternion_axisTurn (k : Fin 3) :
    quaternion (axisTurn k)=axisQuaternion k :=
  matrix_injective (matrix_quaternion (axisTurn k))

lemma vector_axisTurn (p k : Fin 3) (U : SU2) :
    vector ((axisTurn p)⁻¹*U*axisTurn p) k=axisSign p k*vector U k := by
  simp only [vector,quaternion_mul,quaternion_inv_star,quaternion_axisTurn]
  fin_cases p <;> fin_cases k <;>
    simp [axisQuaternion,axisSign,vectorL,Quaternion.re_mul,
      Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]

section General
variable {ι : Type*} [Fintype ι]

def colorMark (i : ι) (k : Fin 3) : C(ι → SU2,ℝ) :=
  ⟨fun u=>vector (u i) k,
    (EuclideanSpace.proj k).continuous.comp (continuous_vector.comp (continuous_apply i))⟩

/-- Antisymmetry is used inside the unchanged normalized compact law. -/
lemma expectation_eq_zero_of_conjugate_neg (W F : C(ι → SU2,ℝ)) (g : SU2)
    (hW : ∀u,W (fun i=>g⁻¹*u i*g)=W u)
    (hF : ∀u,F (fun i=>g⁻¹*u i*g)= -F u) :
    expectation volume W F=0 := by
  have h := integral_conjugatePi (fun _ : ι=>g) (fun u=>W u*F u)
  simp_rw [hW,hF,mul_neg] at h
  rw [integral_neg] at h
  have hz : (∫u,W u*F u)=0 := by linarith only [h]
  simp only [expectation,hz,zero_div]

theorem first_color_zero (W : C(ι → SU2,ℝ))
    (hW : ∀g u,W (fun i=>g⁻¹*u i*g)=W u) (i : ι) (k : Fin 3) :
    expectation volume W (colorMark i k)=0 := by
  have hp : ∃p : Fin 3,p≠k := by fin_cases k <;> decide
  obtain ⟨p,hp⟩ := hp
  apply expectation_eq_zero_of_conjugate_neg W (colorMark i k) (axisTurn p) (hW _)
  intro u
  change vector ((axisTurn p)⁻¹*u i*axisTurn p) k= -vector (u i) k
  rw [vector_axisTurn]
  simp [axisSign,Ne.symm hp]

theorem mixed_color_second_zero (W : C(ι → SU2,ℝ))
    (hW : ∀g u,W (fun i=>g⁻¹*u i*g)=W u) (i j : ι) {k l : Fin 3} (hkl : k≠l) :
    expectation volume W (colorMark i k*colorMark j l)=0 := by
  apply expectation_eq_zero_of_conjugate_neg W _ (axisTurn k) (hW _)
  intro u
  change vector ((axisTurn k)⁻¹*u i*axisTurn k) k*
      vector ((axisTurn k)⁻¹*u j*axisTurn k) l= -(vector (u i) k*vector (u j) l)
  rw [vector_axisTurn,vector_axisTurn]
  simp [axisSign,Ne.symm hkl]

theorem mixed_color_covariance_zero (W : C(ι → SU2,ℝ))
    (hW : ∀g u,W (fun i=>g⁻¹*u i*g)=W u) (i j : ι) {k l : Fin 3} (hkl : k≠l) :
    covariance volume W (colorMark i k) (colorMark j l)=0 := by
  simp only [covariance,mixed_color_second_zero W hW i j hkl,
    first_color_zero W hW i k,zero_mul,sub_zero]

def linearColorMark (a : ι → Vector) : C(ι → SU2,ℝ) :=
  ∑i,∑k : Fin 3,ContinuousMap.const _ (a i k)*colorMark i k

/-- Every finite real linear combination cancels under the same law. -/
theorem linear_color_zero (W : C(ι → SU2,ℝ))
    (hW : ∀g u,W (fun i=>g⁻¹*u i*g)=W u) (a : ι → Vector) :
    expectation volume W (linearColorMark a)=0 := by
  simp only [linearColorMark,expectation_sum,expectation_const_mul,
    first_color_zero W hW,mul_zero,sum_const_zero]

/-- A single stabilizing Cartan half-turn cancels the two charged colors. -/
theorem charged_color_zero (W : C(ι → SU2,ℝ))
    (hW : ∀u,W (fun i=>(axisTurn 2)⁻¹*u i*axisTurn 2)=W u)
    (i : ι) {k : Fin 3} (hk : k≠2) :
    expectation volume W (colorMark i k)=0 := by
  apply expectation_eq_zero_of_conjugate_neg W _ (axisTurn 2) hW
  intro u
  change vector ((axisTurn 2)⁻¹*u i*axisTurn 2) k= -vector (u i) k
  rw [vector_axisTurn]
  simp [axisSign,hk]

/-- The neutral mean need not vanish for this covariance to cancel. -/
theorem neutral_charged_covariance_zero (W : C(ι → SU2,ℝ))
    (hW : ∀u,W (fun i=>(axisTurn 2)⁻¹*u i*axisTurn 2)=W u)
    (i q : ι) {k : Fin 3} (hk : k≠2) :
    covariance volume W (colorMark i 2) (colorMark q k)=0 := by
  have hp : expectation volume W (colorMark i 2*colorMark q k)=0 := by
    apply expectation_eq_zero_of_conjugate_neg W _ (axisTurn 2) hW
    intro u
    change vector ((axisTurn 2)⁻¹*u i*axisTurn 2) 2*
      vector ((axisTurn 2)⁻¹*u q*axisTurn 2) k= -(vector (u i) 2*vector (u q) k)
    rw [vector_axisTurn,vector_axisTurn]
    simp [axisSign,hk]
  simp only [covariance,hp,charged_color_zero W hW q hk,mul_zero,sub_zero]

end General

section ActualFiber

def fillComplement {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : {i // i∉S} → SU2) : ι → SU2 :=
  fun i=>if h : i∈S then 1 else u ⟨i,h⟩

lemma continuous_fillComplement {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    Continuous (fillComplement S) := by
  apply continuous_pi
  intro i
  by_cases h : i∈S
  · simpa only [fillComplement, dite_eq_left h] using (continuous_const : Continuous (fun _ : {i // i∉S} → SU2=>(1:SU2)))
  · simpa only [fillComplement, dite_eq_right h] using (continuous_apply (⟨i,h⟩ : {i // i∉S}))

lemma fillComplement_conjugate {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : SU2) (u : {i // i∉S} → SU2) :
    fillComplement S (fun i=>g⁻¹*u i*g)=(fun i=>g⁻¹*fillComplement S u i*g) := by
  funext i
  by_cases h : i∈S <;> simp [fillComplement,h]

/-- The existing selected group marginal, before normalization. Selected
variables are identity; every complementary variable has full Haar measure. -/
def freeFiberWeight (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) : C(({i : NoiseIndex n j // i∉S} → SU2),ℝ) :=
  (freeSplitGroupWeight n j β α V B S).curry 1

lemma freeFiberWeight_pos (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) (u : {i : NoiseIndex n j // i∉S} → SU2) :
    0<freeFiberWeight n j β α V B S u := Real.exp_pos _

lemma freeFiberWeight_apply (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) (u : {i : NoiseIndex n j // i∉S} → SU2) :
    freeFiberWeight n j β α V B S u=Real.exp (-SU2WilsonAveragedLaplace.historyCost n j β α
      (V,freeHistory n B j (fillComplement S u))) := rfl

/-- The exact existing denominator, with no exterior frozen or discarded. -/
theorem free_fiber_partition_eq (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) :
    (∫u,freeFiberWeight n j β α V B S u)=freeMarginalFactor n j β α V B S 0 := by
  rw [freeMarginalFactor_eq_group]
  simp only [Pi.zero_apply,expChart_zero]
  rfl

theorem free_fiber_partition_pos (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) :
    0<(∫u,freeFiberWeight n j β α V B S u) := by
  rw [free_fiber_partition_eq,freeMarginalFactor_eq_group]
  exact freeMarginalGroupWeight_pos n j β α V B S _

lemma freeFiberWeight_chart (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) (b : {i : NoiseIndex n j // i∉S} → Vector) :
    freeFiberWeight n j β α V B S (fun i=>expChart (b i))=
      Real.exp (-freeMarginalFiberCost n j β α V B S (0,b)) := by
  have he : fillComplement S (fun i=>expChart (b i))=
      (fun i=>expChart (joinSelectedLinear S (0,b) i)) := by
    funext i
    change (if h : i∈S then 1 else expChart (b ⟨i,h⟩))=
      expChart (if h : i∈S then 0 else b ⟨i,h⟩)
    split_ifs <;> simp only [expChart_zero]
  simp only [freeFiberWeight_apply,he,freeMarginalFiberCost,freeCoordinateCost]

/-- The full group-Haar expectation is exactly the existing normalized
log-coordinate fiber law, including its unchanged partition function. -/
theorem free_fiber_expectation_eq_logLaw (n j : ℕ) (β α : ℝ)
    (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) (M : C(({i : NoiseIndex n j // i∉S} → SU2),ℝ)) :
    expectation volume (freeFiberWeight n j β α V B S) M=
      ∫b,M (fun i=>expChart (b i)) ∂freeMarginalFiberLaw n j β α V B S 0 := by
  rw [integral_freeMarginalFiberLaw,expectation,free_fiber_partition_eq]
  congr 1
  have hm:=measurePreserving_pi_expChart {i : NoiseIndex n j // i∉S}
  have hi : AEStronglyMeasurable
      (fun u=>freeFiberWeight n j β α V B S u*M u) volume :=
    ((freeFiberWeight n j β α V B S).continuous.mul M.continuous).aestronglyMeasurable
  calc
    _=(∫b,freeFiberWeight n j β α V B S (fun i=>expChart (b i))*
      M (fun i=>expChart (b i)) ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)) := by
        rw [←hm.map_eq]
        exact integral_map hm.measurable.aemeasurable (by simpa only [hm.map_eq] using hi)
    _=_ := by simp_rw [freeFiberWeight_chart]

private lemma gauge_freeField_conjugate (n : ℕ) (g : SU2)
    (B : SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.doubleIndex n))
    (hB : WilsonDyadicGeometry.gaugeAct (fun _=>g) B=B) (u : SU2WilsonAveragedRooted.RootConfig n) :
    WilsonDyadicGeometry.gaugeAct (fun _=>g)
      (fun e=>extendNoise n (fun i=>g⁻¹*u i*g) e*B e)=(fun e=>extendNoise n u e*B e) := by
  funext e
  have he:=extendNoise_map n (fun _ v=>g⁻¹*v*g) (fun _=>by group) u e
  have hb:=congrFun hB e
  change g*B e*g⁻¹=B e at hb
  change g*(extendNoise n (fun i=>g⁻¹*u i*g) e*B e)*g⁻¹=_
  rw [he]
  calc
    _=extendNoise n u e*(g*B e*g⁻¹) := by group
    _=extendNoise n u e*B e := by rw [hb]

private lemma freeHistory_conjugate (n : ℕ) (g : SU2)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (hB : ∀k,WilsonDyadicGeometry.gaugeAct (fun _=>g) (B k)=B k) :
    ∀j (u : NoiseConfig n j),
      historyGaugeAct n (fun _ _=>g) j (freeHistory n B j (fun i=>g⁻¹*u i*g))=
        freeHistory n B j u := by
  intro j
  induction j with
  | zero=>intro u;exact gauge_freeField_conjugate n g (B 1) (hB 1) u
  | succ j ih=>
    intro u
    change (WilsonDyadicGeometry.gaugeAct (fun _=>g)
      (fun e=>extendNoise (WilsonDyadicGeometry.scaleIndex n (j+1))
        (fun i=>g⁻¹*u (.inr i)*g) e*B (j+2) e),historyGaugeAct n (fun _ _=>g) j
      (freeHistory n B j (fun i=>g⁻¹*u (.inl i)*g)))=(_,freeHistory n B j (fun i=>u (.inl i)))
    exact Prod.ext (gauge_freeField_conjugate _ g _ (hB (j+2)) _) (ih _)

lemma freeFiberWeight_conjugate (n j : ℕ) (β α : ℝ) (V : SU2WilsonAveragedBlock.Field n)
    (B : ∀k,SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.scaleIndex n k))
    (S : Finset (NoiseIndex n j)) (g : SU2)
    (hV : WilsonDyadicGeometry.gaugeAct (fun _=>g) V=V)
    (hB : ∀k,WilsonDyadicGeometry.gaugeAct (fun _=>g) (B k)=B k)
    (u : {i : NoiseIndex n j // i∉S} → SU2) :
    freeFiberWeight n j β α V B S (fun i=>g⁻¹*u i*g)=freeFiberWeight n j β α V B S u := by
  simp only [freeFiberWeight_apply,fillComplement_conjugate]
  have h:=historyCost_gauge n j (fun _ _=>g) (fun _ _=>rfl) β α V
    (freeHistory n B j (fun i=>g⁻¹*fillComplement S u i*g))
  have hp : (WilsonDyadicGeometry.gaugeAct (fun _=>g) V,
      historyGaugeAct n (fun _ _=>g) j
        (freeHistory n B j (fun i=>g⁻¹*fillComplement S u i*g)))=
      (V,freeHistory n B j (fillComplement S u)) :=
    Prod.ext hV (freeHistory_conjugate n g B hB j (fillComplement S u))
  have he := congrArg (fun p=>SU2WilsonAveragedLaplace.historyCost n j β α p) hp
  exact congrArg (fun x : ℝ=>Real.exp (-x)) (h.symm.trans he)

abbrev fiberWeight (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :=
  freeFiberWeight n j β α 1 (fun _=>1) S

lemma fiberWeight_pos (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (u : {i : NoiseIndex n j // i∉S} → SU2) : 0<fiberWeight n j β α S u :=
  freeFiberWeight_pos n j β α 1 (fun _=>1) S u

private lemma gauge_one (n : ℕ) (g : SU2) :
    WilsonDyadicGeometry.gaugeAct (fun _ : StrongCouplingCrossing.Site 4 n=>g)
      (1 : SU2WilsonAveragedBlock.Field n)=1 := by
  funext e
  simp [WilsonDyadicGeometry.gaugeAct]

lemma fiberWeight_conjugate (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (g : SU2) (u : {i : NoiseIndex n j // i∉S} → SU2) :
    fiberWeight n j β α S (fun i=>g⁻¹*u i*g)=fiberWeight n j β α S u :=
  freeFiberWeight_conjugate n j β α 1 (fun _=>1) S g (gauge_one n g) (fun _=>gauge_one _ g) u

/-- Exact, unconditioned first-moment cancellation at every finite depth. -/
theorem fiber_first_color_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i∉S}) (k : Fin 3) :
    expectation volume (fiberWeight n j β α S) (colorMark i k)=0 :=
  first_color_zero _ (fiberWeight_conjugate n j β α S) i k

theorem fiber_linear_color_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (a : {i : NoiseIndex n j // i∉S} → Vector) :
    expectation volume (fiberWeight n j β α S) (linearColorMark a)=0 :=
  linear_color_zero _ (fiberWeight_conjugate n j β α S) a

theorem fiber_mixed_color_covariance_zero (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (i q : {i : NoiseIndex n j // i∉S})
    {k l : Fin 3} (hkl : k≠l) :
    covariance volume (fiberWeight n j β α S) (colorMark i k) (colorMark q l)=0 :=
  mixed_color_covariance_zero _ (fiberWeight_conjugate n j β α S) i q hkl

/-- The cancellation under the exact law used by the selected marginal
Hessian, rather than a separate reference or restricted regional law. -/
theorem fiber_log_first_color_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i∉S}) (k : Fin 3) :
    (∫b,vector (expChart (b i)) k ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 := by
  have h:=free_fiber_expectation_eq_logLaw n j β α 1 (fun _=>1) S (colorMark i k)
  exact h.symm.trans (fiber_first_color_zero n j β α S i k)

private lemma axisTurn_two_eq_flipElement : axisTurn 2=SU2WilsonAveragedCartanJets.flipElement := by
  apply quaternion_injective
  rw [quaternion_axisTurn,SU2WilsonAveragedCartanJets.flipElement,
    SU2WilsonAveragedFlat.quaternion_cartan]
  rfl

/-- The actual complementary Haar law at arbitrary constant Cartan fields.
No centrality or trivial torus holonomy is imposed. Compatible dyadic
choices give the original chain's flat-reference coordinates; the
symmetry identity itself needs no dyadic compatibility assumption. -/
abbrev cartanFiberWeight (n j : ℕ) (β α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (S : Finset (NoiseIndex n j)) :=
  freeFiberWeight n j β α (cartanFamily n u hu 0) (cartanFamily n u hu) S

lemma cartanFiberWeight_conjugate (n j : ℕ) (β α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (S : Finset (NoiseIndex n j))
    (v : {i : NoiseIndex n j // i∉S} → SU2) :
    cartanFiberWeight n j β α u hu S (fun i=>(axisTurn 2)⁻¹*v i*axisTurn 2)=
      cartanFiberWeight n j β α u hu S v := by
  apply freeFiberWeight_conjugate
  · funext e
    change axisTurn 2*SU2WilsonAveragedFlat.cartan (u 0 e.2) (hu 0 e.2)*(axisTurn 2)⁻¹=_
    rw [axisTurn_two_eq_flipElement]
    erw [(SU2WilsonAveragedCartanJets.cartan_commute Complex.I (u 0 e.2)
      (by simp) (hu 0 e.2)).eq,mul_assoc,mul_inv_cancel,mul_one]
    rfl
  · intro k
    simpa only [axisTurn_two_eq_flipElement] using
      SU2WilsonAveragedCartanJets.gauge_cartanFamily_flip n u hu k

theorem cartan_fiber_charged_color_zero (n j : ℕ) (β α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (S : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i∉S}) {k : Fin 3} (hk : k≠2) :
    expectation volume (cartanFiberWeight n j β α u hu S) (colorMark i k)=0 :=
  charged_color_zero _ (cartanFiberWeight_conjugate n j β α u hu S) i hk

theorem cartan_fiber_neutral_charged_covariance_zero (n j : ℕ) (β α : ℝ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (S : Finset (NoiseIndex n j))
    (i q : {i : NoiseIndex n j // i∉S}) {k : Fin 3} (hk : k≠2) :
    covariance volume (cartanFiberWeight n j β α u hu S) (colorMark i 2) (colorMark q k)=0 :=
  neutral_charged_covariance_zero _ (cartanFiberWeight_conjugate n j β α u hu S) i q hk

end ActualFiber
end Mettapedia.QuantumTheory.YangMills.WilsonHaarColor
