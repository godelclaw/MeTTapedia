import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticElimination
import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.ProbabilityTheory.GaussianRealRows
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# All-flat Gaussian moments of the Wilson reference source

The current Gaussian law retains the complete finer Schur form at its
actual flat background and the next polar-block derivative. Its density
and normalization are explicit in the three real coordinates of every
free Lie variable. The prior index `j` represents `j+1` finer primitive
eliminations with their common parameter `α`; `δ` is the next penalty.

The complete current joint form controls fine curvature with coefficient `9`.
A minimizing current shift realizes twice its Schur cost and has a mass
bound independent of volume and finer depth. These comparisons retain
the full generated Gaussian prior.

The selected positive-reference energy has exactly nine real tangent
rows per anchor plaquette. Connector conjugations remain at arbitrary
flat backgrounds. At the unchanged source calibration, its normalized
logarithmic moment is at most `6 * card T`, uniformly in volume, finer
depth, reference index, positive inverse coupling and flat background.

These statements concern the exact Gaussian reference. Curved generated
Haar laws, nonlinear sourced minima and regional bad-field interfaces
require additional comparison; none is inferred from the tangent limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted WilsonFlatKineticComparison WilsonFlatKineticElimination
open SU2WilsonBlockPilot SU2WilsonBlockIntegration WilsonKineticReference
open WilsonKineticResponse (energyUpper energyUpper_pos selected_energy_le energy_upper sourceRate sourceRate_pos)

abbrev CoordinateIndex (n : ℕ) := RootIndex n × Fin 3

def coordinates (n : ℕ) : (CoordinateIndex n→ℝ) →ₗ[ℝ] Tangent n where
  toFun x i := WithLp.toLp 2 (fun k => x (i,k))
  map_add' x y := by ext i k; rfl
  map_smul' r x := by ext i k; rfl

lemma coordinate_mass (n : ℕ) (x : CoordinateIndex n→ℝ) :
    SU2HaarLaplace.coordinateMass (coordinates n x)=∑i,(x i)^2 := by
  unfold SU2HaarLaplace.coordinateMass
  simp only [coordinates,LinearMap.coe_mk,AddHom.coe_mk,EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type]

def rootVectorL (n : ℕ) : Tangent n →ₗ[ℝ] (Link 4 (doubleIndex n)→Vector) :=
  LinearMap.pi (fun e => vectorL.comp ((LinearMap.proj e).comp (rootJetL n)))

def residualL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) : F →ₗ[ℝ] F := LinearMap.id - L.range.starProjection.toLinearMap

def priorRows (n j : ℕ) (α : ℝ) (V : Field n) : Tangent n →ₗ[ℝ] Rows (doubleIndex n) j :=
  (residualL (noiseRows (doubleIndex n) j α (referenceLift V))).comp
    ((retainedRows (doubleIndex n) j α (referenceLift V)).comp (rootVectorL n))

abbrev MeanRows (n : ℕ) := PiLp 2 (fun _ : Link 4 n => ℍ)
abbrev CurrentRows (n j : ℕ) := WithLp 2 (Rows (doubleIndex n) j × MeanRows n)

def meanRows (n : ℕ) (V : Field n) : Tangent n →ₗ[ℝ] MeanRows n :=
  (WithLp.linearEquiv 2 ℝ (Link 4 n→ℍ)).symm.toLinearMap.comp (rootBlockL n V)

/-- The complete prior Schur residual and the next actual soft-block derivative. -/
def currentRows (n j : ℕ) (α δ : ℝ) (V : Field n) : Tangent n →ₗ[ℝ] CurrentRows n j :=
  (WithLp.linearEquiv 2 ℝ (Rows (doubleIndex n) j × MeanRows n)).symm.toLinearMap.comp
    ((priorRows n j α V).prod (Real.sqrt δ • meanRows n V))

lemma currentRows_norm {δ : ℝ} (hδ : 0≤δ) (n j : ℕ) (α : ℝ) (V : Field n) (a : Tangent n) :
    ‖currentRows n j α δ V a‖^2=
      2*generatedQuadratic (doubleIndex n) j α (referenceLift V) (rootVectorL n a)+
        δ*countingMass (rootBlockL n V a) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖priorRows n j α V a‖^2+‖Real.sqrt δ • meanRows n V a‖^2=_
  have hm : ‖meanRows n V a‖^2=countingMass (rootBlockL n V a) :=
    PiLp.norm_sq_eq_of_L2 _ _
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hδ,hm]
  change ‖priorRows n j α V a‖^2+δ*countingMass (rootBlockL n V a)=_
  unfold generatedQuadratic Mettapedia.Analysis.HilbertQuadraticElimination.eliminated
    Mettapedia.Analysis.HilbertQuadraticElimination.residual
  change ‖priorRows n j α V a‖^2+δ*countingMass (rootBlockL n V a)=
    2*(‖priorRows n j α V a‖^2/2)+δ*countingMass (rootBlockL n V a)
  ring

lemma currentRows_gap {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass a ≤
      ‖currentRows n j α δ V a‖^2 := by
  rw [currentRows_norm (by linarith : 0≤δ)]
  exact generated_conditional_coercivity hα hδ n j V hV a

def rawRows (n j : ℕ) (α δ : ℝ) (V : Field n) : (CoordinateIndex n→ℝ) →ₗ[ℝ] CurrentRows n j :=
  (currentRows n j α δ V).comp (coordinates n)

lemma rawRows_gap {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (x : CoordinateIndex n→ℝ) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*(∑i,(x i)^2)≤‖rawRows n j α δ V x‖^2 := by
  have h := currentRows_gap hα hδ n j V hV (coordinates n x)
  rwa [coordinate_mass] at h

lemma fieldCurl_re_zero {n : ℕ} (B : Field n) (D : Link 4 n→ℍ) (hD : ∀e,(D e).re=0)
    (p : Plaquette 4 n) : (fieldCurl B D p).re=0 := by
  simp [fieldCurl,adjointAction_re,hD]

lemma norm_vector_pure (q : ℍ) (hq : q.re=0) : ‖vectorL q‖=‖q‖ := by
  rw [←norm_imaginary,imaginary_vectorL]
  congr 1
  apply Quaternion.ext
  · exact hq.symm
  · rfl
  · rfl
  · rfl

def colorL (k : Fin 3) : Vector →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sourceRows (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Tangent n →ₗ[ℝ] ((↥T × Fin 3)→ℝ) :=
  LinearMap.pi (fun k => (colorL k.2).comp (vectorL.comp
    ((LinearMap.proj k.1.val).comp ((curlL (referenceLift V)).comp (rootJetL n)))))

lemma sourceRows_mass (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    (∑k,(sourceRows n V T a k)^2)=selectedEnergy (referenceLift V) T (rootJet n a) := by
  rw [Fintype.sum_prod_type]
  change (∑p : T,∑k : Fin 3,(vectorL (fieldCurl (referenceLift V) (rootJet n a) p.val) k)^2)=_
  simp_rw [←EuclideanSpace.real_norm_sq_eq]
  simp_rw [norm_vector_pure _ (fieldCurl_re_zero _ _ (rootJet_re_zero n a) _)]
  simpa only [selectedEnergy] using
    (Finset.sum_coe_sort T (fun p => ‖fieldCurl (referenceLift V) (rootJet n a) p‖^2))

def scaledSourceRows (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (CoordinateIndex n→ℝ) →ₗ[ℝ] ((↥T × Fin 3)→ℝ) :=
  (1/3:ℝ) • ((sourceRows n V T).comp (coordinates n))

lemma scaledSourceRows_mass (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (x : CoordinateIndex n→ℝ) :
    (∑k,(scaledSourceRows n V T x k)^2)=
      selectedEnergy (referenceLift V) T (rootJet n (coordinates n x))/9 := by
  simp only [scaledSourceRows,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
    ←Finset.mul_sum,LinearMap.comp_apply]
  rw [sourceRows_mass]
  norm_num
  ring

lemma scaledSourceRows_domination {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (x : CoordinateIndex n→ℝ) :
    (∑k,(scaledSourceRows n V T x k)^2)≤‖rawRows n j α δ V x‖^2 := by
  rw [scaledSourceRows_mass]
  change _≤‖currentRows n j α δ V (coordinates n x)‖^2
  rw [currentRows_norm (by linarith : 0≤δ)]
  have hf := referenceFamily_flat n V hV 1
  have h := generatedQuadratic_lower_four hα (doubleIndex n) j (referenceLift V) hf
    (rootVectorL n (coordinates n x))
  change (1/18:ℝ)*fieldEnergy (referenceLift V)
    (fun e => imaginary (vectorL (rootJet n (coordinates n x) e)))≤_ at h
  rw [imaginary_rootJet] at h
  have hS := selectedEnergy_le (referenceLift V) T (rootJet n (coordinates n x))
  have hk := mul_nonneg (by linarith : 0≤δ) (countingMass_nonneg (rootBlockL n V (coordinates n x)))
  linarith only [h,hS,hk]


private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-- The derivative of a nonlocal reference row, with every connector retained. -/
def covariantRow {n : ℕ} (k : ℕ) (B : Field n) (D : Link 4 n→ℍ) (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑y : Site 4 n,(if b then (factorKernel n k p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n k p.2.1.1 p.2.1.2 p.1 y).re) •
      adjointAction (WilsonKineticReference.connector B p.1 y) (fieldCurl B D (y,p.2))

lemma row_flat_zero {n : ℕ} (k : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (p : Plaquette 4 n) (b : Bool) : row k B p b=0 := by
  simp only [row,basedPlaquette,flat_holonomy B hB,mul_one,mul_inv_cancel,
    WilsonKineticCompletion.chord_one,smul_zero,sum_const_zero]

lemma holonomy_variation_deriv {n : ℕ} (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (p : Plaquette 4 n) :
    deriv (fun t => quaternion (holonomy (fun i => leftVariation B D t (linkAt p i)))) 0=fieldCurl B D p := by
  have h := leftJet_holonomy (leftVariation B D) (contDiffAt_leftVariation _ _)
    (by rwa [leftVariation_zero]) p
  simp only [leftJet,leftVariation_zero,flat_holonomy B hB p,quaternion_one,star_one,mul_one] at h
  convert h using 2
  funext e
  simpa only [leftJet,leftVariation_zero] using (leftJet_leftVariation B D hD e).symm

lemma basedChord_variation_deriv {n : ℕ} (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (x : Site 4 n) (p : Plaquette 4 n) :
    deriv (fun t => WilsonKineticCompletion.chord (basedPlaquette (leftVariation B D t) x p)) 0=
      adjointAction (WilsonKineticReference.connector B x p.1) (fieldCurl B D p) := by
  let U := leftVariation B D
  let T (t : ℝ) := quaternion (WilsonKineticReference.connector (U t) x p.1)
  let H (t : ℝ) := quaternion (holonomy (fun i => U t (linkAt p i)))
  have ht : HasDerivAt T (deriv T 0) 0 :=
    ((WilsonKineticReference.contDiff_connector_curve U (contDiff_leftVariation _ _) x p.1).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hh : HasDerivAt H (fieldCurl B D p) 0 := by
    have h := ((SU2WilsonAveragedHaarQuadratic.contDiff_holonomy_curve U (contDiff_leftVariation _ _) p).differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)
    rwa [holonomy_variation_deriv B hB D hD p] at h
  have hs : HasDerivAt (fun t => star (T t)) (star (deriv T 0)) 0 := ht.star
  have hd := ((ht.mul (hh.sub_const 1)).mul hs).deriv
  have hH : H 0=1 := by simp only [H,U,leftVariation_zero,flat_holonomy B hB p,quaternion_one]
  have he : (fun t => WilsonKineticCompletion.chord (basedPlaquette (U t) x p))=
      (fun t => T t*(H t-1)*star (T t)) := funext (fun t => basedChord_eq (U t) x p)
  rw [he]
  change deriv ((T*(fun t => H t-1))*(fun t => star (T t))) 0=_
  rw [hd]
  simp only [Pi.mul_apply,hH,sub_self,mul_zero,zero_mul,zero_add,add_zero]
  simp only [T,U,leftVariation_zero,adjointAction]

lemma row_variation_deriv {n : ℕ} (k : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (p : Plaquette 4 n) (b : Bool) :
    deriv (fun t => row k (leftVariation B D t) p b) 0=covariantRow k B D p b := by
  apply HasDerivAt.deriv
  unfold row covariantRow
  apply HasDerivAt.fun_sum
  intro y _
  have h := ((contDiff_basedChord_curve (leftVariation B D) (contDiff_leftVariation _ _) p.1 (y,p.2)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)
  rw [basedChord_variation_deriv B hB D hD p.1 (y,p.2)] at h
  exact h.const_smul (if b then (factorKernel n k p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n k p.2.1.1 p.2.1.2 p.1 y).re)

def referenceTerm {n : ℕ} (k : ℕ) (B : Field n) (D : Link 4 n→ℍ) (p : Plaquette 4 n) : ℝ :=
  wilsonReserve*‖fieldCurl B D p‖^2+‖covariantRow k B D p false‖^2+‖covariantRow k B D p true‖^2

/-- Twice the quadratic Taylor coefficient of the selected reference energy. -/
def referenceMass {n : ℕ} (k : ℕ) (B : Field n) (T : Finset (Plaquette 4 n)) (D : Link 4 n→ℍ) : ℝ :=
  ∑p∈T,referenceTerm k B D p

lemma quadratic_limit {f : ℝ→ℝ} (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0=0)
    (hpos : ∀t,0≤f t) {q : ℝ} (hdd : deriv (deriv f) 0=q) :
    Tendsto (fun t : ℝ => (t^2)⁻¹*f t) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (q/2)) := by
  have hm : IsLocalMin f 0 := by
    change ∀ᶠt : ℝ in 𝓝 (0:ℝ),f 0≤f t
    filter_upwards [] with t
    rw [h0]
    exact hpos t
  have h := SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hf h0 hm.deriv_eq_zero
  simpa only [hdd] using h

lemma energyTerm_tangent {n : ℕ} (k : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (p : Plaquette 4 n) :
    Tendsto (fun t : ℝ => (t^2)⁻¹*energyTerm k (leftVariation B D t) p)
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (referenceTerm k B D p/2)) := by
  let U := leftVariation B D
  have hw := SU2WilsonAveragedHessian.potential_hessian
    (fun t => holonomy (fun i => U t (linkAt p i)))
    (SU2WilsonAveragedHaarQuadratic.contDiff_holonomy_curve U (contDiff_leftVariation _ _) p)
    (by simp only [U,leftVariation_zero,flat_holonomy B hB p])
  rw [holonomy_variation_deriv B hB D hD p] at hw
  have hpot := quadratic_limit
    (SU2WilsonAveragedHessian.contDiff_potential _ (SU2WilsonAveragedHaarQuadratic.contDiff_holonomy_curve U (contDiff_leftVariation _ _) p)).contDiffAt
    (by simp only [U,leftVariation_zero,flat_holonomy B hB p,SU2WilsonAssembly.Periodic.potential_one])
    (fun t => (potential_bounds _).1) hw.deriv
  have hr (b : Bool) := normSquare_hessian_flat (fun t => row k (U t) p b)
    (contDiff_row_curve k U (contDiff_leftVariation _ _) p b)
    (by rw [show U 0=B from leftVariation_zero B D,row_flat_zero k B hB])
  have hrl (b : Bool) : Tendsto (fun t : ℝ => (t^2)⁻¹*((1/2:ℝ)*‖row k (U t) p b‖^2))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (‖covariantRow k B D p b‖^2/2)) := by
    apply quadratic_limit
      ((contDiff_const.mul ((contDiff_row_curve k U (contDiff_leftVariation _ _) p b).norm_sq (𝕜:=ℝ))).contDiffAt)
      (by rw [show U 0=B from leftVariation_zero B D,row_flat_zero k B hB]; norm_num)
      (fun _ => mul_nonneg (by norm_num) (sq_nonneg _))
    rw [(hr b).deriv,row_variation_deriv k B hB D hD]
  have h := (hpot.const_mul wilsonReserve).add ((hrl false).add (hrl true))
  convert h using 1
  · funext t
    simp only [energyTerm,U]
    ring
  · unfold referenceTerm
    ring_nf

/-- The actual nonlinear selected reference energy has this pointwise thermal tangent. -/
lemma reference_tangent {n : ℕ} (k : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (T : Finset (Plaquette 4 n))
    (D : Link 4 n→ℍ) (hD : ∀e,(D e).re=0) :
    Tendsto (fun t : ℝ => (t^2)⁻¹*energy k T (leftVariation B D t))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (referenceMass k B T D/2)) := by
  have h := tendsto_finsetSum T (fun p _ => energyTerm_tangent k B hB D hD p)
  simpa only [energy,referenceMass,mul_sum,Finset.sum_div] using h

/-- The same reference source tangent in the actual rooted Haar chart. -/
lemma rooted_reference_tangent (n k : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    Tendsto (fun t : ℝ => (t^2)⁻¹*energy k T (rootedChart n V (t • a)))
      (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (referenceMass k (referenceLift V) T (rootJet n a)/2)) := by
  simpa only [rootVariation_eq] using reference_tangent k (referenceLift V)
    (referenceFamily_flat n V hV 1) T (rootJet n a) (rootJet_re_zero n a)

/-- Kinetic-relative source domination at every flat SU(2) background. -/
lemma referenceMass_le {n : ℕ} (k : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (T : Finset (Plaquette 4 n))
    (D : Link 4 n→ℍ) (hD : ∀e,(D e).re=0) :
    referenceMass k B T D≤energyUpper*fieldEnergy B D := by
  have hl := reference_tangent k B hB T D hD
  have hr := (action_scaled_limit (leftVariation B D) (contDiffAt_leftVariation _ _)
    (by rwa [leftVariation_zero])).const_mul energyUpper
  rw [curvatureJet_leftVariation B hB D hD] at hr
  have he : ∀ᶠt : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (t^2)⁻¹*energy k T (leftVariation B D t) ≤
        energyUpper*((t^2)⁻¹*SU2WilsonAssembly.ScaleTwo.totalAction n (leftVariation B D t)) := by
    filter_upwards [] with t
    have h := (selected_energy_le n k T (leftVariation B D t)).trans (energy_upper n k (leftVariation B D t))
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg t))
    nlinarith only [h']
  have hr' : Tendsto (fun t : ℝ => energyUpper*((t^2)⁻¹*SU2WilsonAssembly.ScaleTwo.totalAction n (leftVariation B D t)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (energyUpper*((1/2:ℝ)*fieldEnergy B D))) := by
    have hm : 𝓝[Set.Ioi (0:ℝ)] 0≤𝓝[≠] (0:ℝ) :=
      nhdsWithin_mono _ (by intro x hx; exact ne_of_gt hx)
    simpa only [div_eq_mul_inv,mul_comm] using hr.mono_left hm
  have h := le_of_tendsto_of_tendsto hl hr' he
  linarith only [h]


def covariantRowL {n : ℕ} (k : ℕ) (B : Field n) (p : Plaquette 4 n) (b : Bool) :
    (Link 4 n→ℍ) →ₗ[ℝ] ℍ where
  toFun D := covariantRow k B D p b
  map_add' A D := by
    simp only [covariantRow,fieldCurl_add,adjointAction_add,smul_add,sum_add_distrib]
  map_smul' r A := by
    simp only [covariantRow,fieldCurl,Pi.smul_apply,adjointAction_smul,←smul_add,←smul_sub,
      RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact smul_comm _ _ _

lemma covariantRow_re_zero {n : ℕ} (k : ℕ) (B : Field n) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (p : Plaquette 4 n) (b : Bool) :
    (covariantRow k B D p b).re=0 := by
  change realCLM (covariantRow k B D p b)=0
  unfold covariantRow
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro y _
  rw [map_smul]
  change _ * (adjointAction (connector B p.1 y) (fieldCurl B D (y,p.2))).re=0
  rw [adjointAction_re,fieldCurl_re_zero B D hD,mul_zero]

abbrev ReferenceIndex {n : ℕ} (T : Finset (Plaquette 4 n)) := ↥T × (Option Bool × Fin 3)

def termRowL {n : ℕ} (k : ℕ) (B : Field n) (p : Plaquette 4 n) :
    Option Bool → ((Link 4 n→ℍ) →ₗ[ℝ] ℍ)
  | none => Real.sqrt wilsonReserve • ((LinearMap.proj p).comp (curlL B))
  | some b => covariantRowL k B p b

lemma termRowL_re_zero {n : ℕ} (k : ℕ) (B : Field n) (D : Link 4 n→ℍ)
    (hD : ∀e,(D e).re=0) (p : Plaquette 4 n) (b : Option Bool) :
    (termRowL k B p b D).re=0 := by
  cases b with
  | none =>
    change (Real.sqrt wilsonReserve • fieldCurl B D p).re=0
    simp [fieldCurl_re_zero B D hD p]
  | some b => exact covariantRow_re_zero k B D hD p b

def referenceRows {n : ℕ} (k : ℕ) (B : Field n) (T : Finset (Plaquette 4 n)) :
    (Link 4 n→ℍ) →ₗ[ℝ] (ReferenceIndex T→ℝ) :=
  LinearMap.pi (fun a => (colorL a.2.2).comp (vectorL.comp (termRowL k B a.1.val a.2.1)))

lemma referenceRows_mass {n : ℕ} (k : ℕ) (B : Field n) (T : Finset (Plaquette 4 n))
    (D : Link 4 n→ℍ) (hD : ∀e,(D e).re=0) :
    (∑i,(referenceRows k B T D i)^2)=referenceMass k B T D := by
  rw [Fintype.sum_prod_type]
  change (∑p : T,∑b : Option Bool × Fin 3,
    (vectorL (termRowL k B p.val b.1 D) b.2)^2)=_
  simp_rw [Fintype.sum_prod_type,←EuclideanSpace.real_norm_sq_eq]
  simp_rw [norm_vector_pure _ (termRowL_re_zero k B D hD _ _)]
  simp only [Fintype.sum_option,Fintype.sum_bool,termRowL,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,covariantRowL,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt wilsonReserve_pos.le]
  change (∑p : T,(wilsonReserve*‖fieldCurl B D p.val‖^2+
      (‖covariantRow k B D p.val true‖^2+‖covariantRow k B D p.val false‖^2)))=_
  unfold referenceMass
  rw [←Finset.sum_coe_sort T (fun p => referenceTerm k B D p)]
  apply Finset.sum_congr rfl
  intro p _
  unfold referenceTerm
  ring

lemma referenceIndex_card {n : ℕ} (T : Finset (Plaquette 4 n)) :
    Fintype.card (ReferenceIndex T)=9*T.card := by
  simp only [ReferenceIndex,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe]
  omega


private lemma one_le_volumeBound_four {a : ℝ} (ha : 0<a) : 1≤exponentialVolumeBound 4 a := by
  have hx : 0<1-Real.exp (-(a/4)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha (by norm_num))))
  have hi : 1≤(1-Real.exp (-(a/4)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [Real.exp_pos (-(a/4))]
  have hp : (1:ℝ)≤(2*(1-Real.exp (-(a/4)))⁻¹)^4 := one_le_pow₀ (by linarith only [hi])
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  linarith only [hp]

lemma classical_coercivity_le_one : SU2WilsonAveragedStability.localHistoryCoercivity 4≤1 := by
  have hvol := one_le_volumeBound_four (by norm_num : (0:ℝ)<1)
  have he : (1:ℝ)≤Real.exp 140 := Real.one_le_exp_iff.mpr (by norm_num)
  have hO : (1:ℝ)≤SU2WilsonAveragedStability.localHistoryOverlap := by
    unfold SU2WilsonAveragedStability.localHistoryOverlap
    simpa only [one_mul] using mul_le_mul he hvol zero_le_one (Real.exp_pos _).le
  have hR : SU2WilsonAveragedStability.localHistoryRadius≤1 := by
    norm_num [SU2WilsonAveragedStability.localHistoryRadius]
  have hS : 0≤SU2WilsonAveragedStability.localHistorySoft := by
    norm_num [SU2WilsonAveragedStability.localHistorySoft,SU2WilsonAveragedStability.localHistoryYoung]
  have hd : (192:ℝ)≤48*SU2WilsonAveragedStability.localHistoryOverlap*
      (4+SU2WilsonAveragedStability.localHistorySoft) := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hO (by norm_num : (0:ℝ)≤48))
      (le_add_of_nonneg_right hS : (4:ℝ)≤4+SU2WilsonAveragedStability.localHistorySoft)
      (by norm_num : (0:ℝ)≤4) (by positivity [SU2WilsonAveragedStability.localHistoryOverlap_pos])
    norm_num only [mul_one] at hh
    exact hh
  unfold SU2WilsonAveragedStability.localHistoryCoercivity
  apply (div_le_one (lt_of_lt_of_le (by norm_num : (0:ℝ)<192) hd)).mpr
  nlinarith only [hd,hR]

def sourceParameter (t : ℝ) : ℝ := 9*energyUpper*t
lemma sourceParameter_nonneg {t : ℝ} (ht : 0≤t) : 0≤sourceParameter t := by
  unfold sourceParameter
  exact mul_nonneg (by positivity [energyUpper_pos]) ht
lemma sourceParameter_le {t : ℝ} (ht : t≤sourceRate) : sourceParameter t≤9/16 := by
  have h := WilsonKineticResponse.sourceRate_mul_upper
  have hk := classical_coercivity_le_one
  have hu := mul_le_mul_of_nonneg_left ht (by positivity [energyUpper_pos] : 0≤9*energyUpper)
  unfold sourceParameter
  nlinarith only [h,hk,hu]
lemma sourceParameter_lt_one {t : ℝ} (ht : t≤sourceRate) : sourceParameter t<1 :=
  lt_of_le_of_lt (sourceParameter_le ht) (by norm_num)

def scaledReferenceRows (n k : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (CoordinateIndex n→ℝ) →ₗ[ℝ] (ReferenceIndex T→ℝ) :=
  Real.sqrt ((9*energyUpper)⁻¹) •
    ((referenceRows k (referenceLift V) T).comp ((rootJetL n).comp (coordinates n)))

lemma scaledReferenceRows_mass (n k : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (x : CoordinateIndex n→ℝ) :
    (∑i,(scaledReferenceRows n k V T x i)^2)=
      referenceMass k (referenceLift V) T (rootJet n (coordinates n x))/(9*energyUpper) := by
  simp only [scaledReferenceRows,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
    ←Finset.mul_sum,LinearMap.comp_apply]
  rw [Real.sq_sqrt (by positivity [energyUpper_pos])]
  change (9*energyUpper)⁻¹*(∑i,(referenceRows k (referenceLift V) T (rootJet n (coordinates n x)) i)^2)=_
  rw [referenceRows_mass _ _ _ _ (rootJet_re_zero n _),div_eq_mul_inv,mul_comm]

lemma scaledReferenceRows_domination {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j k : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (x : CoordinateIndex n→ℝ) :
    (∑i,(scaledReferenceRows n k V T x i)^2)≤‖rawRows n j α δ V x‖^2 := by
  rw [scaledReferenceRows_mass]
  have hs := scaledSourceRows_domination hα hδ n j V hV univ x
  rw [scaledSourceRows_mass] at hs
  have hr := referenceMass_le k (referenceLift V) (referenceFamily_flat n V hV 1)
    T (rootJet n (coordinates n x)) (rootJet_re_zero n _)
  calc
    _≤energyUpper*fieldEnergy (referenceLift V) (rootJet n (coordinates n x))/(9*energyUpper) :=
      div_le_div_of_nonneg_right hr (by positivity [energyUpper_pos])
    _=fieldEnergy (referenceLift V) (rootJet n (coordinates n x))/9 := by
      field_simp [ne_of_gt energyUpper_pos]
    _≤_ := by simpa only [selectedEnergy,fieldEnergy] using hs

/-- The normalized current Gaussian conditional, in canonical real root coordinates. -/
def law (n j : ℕ) (α δ β : ℝ) (V : Field n) : Measure (CoordinateIndex n→ℝ) :=
  Mettapedia.ProbabilityTheory.GaussianRealRows.law (rawRows n j α δ V) β

lemma law_probability {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    IsProbabilityMeasure (law n j α δ β V) := by
  exact Mettapedia.ProbabilityTheory.GaussianRealRows.law_probability _
    (γ:=4*SU2WilsonAveragedStiffness.uniformConditionalRate 4)
    (by positivity [SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)])
    hβ (rawRows_gap hα hδ n j V hV)

lemma source_exponent (n k : ℕ) (β t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (x : CoordinateIndex n→ℝ) :
    (sourceParameter t*β/2)*(∑i,(scaledReferenceRows n k V T x i)^2)=
      (t*β/2)*referenceMass k (referenceLift V) T (rootJet n (coordinates n x)) := by
  rw [scaledReferenceRows_mass]
  unfold sourceParameter
  field_simp [ne_of_gt energyUpper_pos]

/-- Fixed source rate and entropy coefficient, before volume, finer depth and flat background. -/
lemma reference_entropy {α δ β t : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (ht0 : 0≤t) (ht : t≤sourceRate) (n j k : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    0≤Real.log (∫x,Real.exp ((t*β/2)*
      referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V) ∧
    Real.log (∫x,Real.exp ((t*β/2)*
      referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V)≤6*T.card := by
  have hg : 0<4*SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have h := Mettapedia.ProbabilityTheory.GaussianRealRows.source_entropy (rawRows n j α δ V) (scaledReferenceRows n k V T)
    hg hβ (sourceParameter_nonneg ht0) (sourceParameter_lt_one ht) (rawRows_gap hα hδ n j V hV)
    (scaledReferenceRows_domination hα hδ n j k V hV T)
  simp only [source_exponent n k β t V T,referenceIndex_card,Nat.cast_mul,Nat.cast_ofNat] at h
  have hp : (7/16:ℝ)≤1-sourceParameter t := by linarith only [sourceParameter_le ht]
  have hl : -Real.log (1-sourceParameter t)≤9/7 := by
    have hx := Real.log_le_log (by norm_num : (0:ℝ)<7/16) hp
    have hy := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16/7)
    have he : -(Real.log (7/16:ℝ))=Real.log (16/7:ℝ) := by rw [←Real.log_inv]; norm_num
    linarith only [hx,hy,he]
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : 0≤(T.card:ℝ) := Nat.cast_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right hl hc]


lemma reference_source_integrable {α δ β t : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (ht0 : 0≤t) (ht : t≤sourceRate) (n j k : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Integrable (fun x => Real.exp ((t*β/2)*
      referenceMass k (referenceLift V) T (rootJet n (coordinates n x)))) (law n j α δ β V) := by
  have hg : 0<4*SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have h := Mettapedia.ProbabilityTheory.GaussianRealRows.source_integrable (rawRows n j α δ V) (scaledReferenceRows n k V T)
    hg hβ (sourceParameter_nonneg ht0) (sourceParameter_lt_one ht) (rawRows_gap hα hδ n j V hV)
    (scaledReferenceRows_domination hα hδ n j k V hV T)
  simpa only [source_exponent n k β t V T,law] using h

lemma reference_source_moment_pos {α δ β t : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (ht0 : 0≤t) (ht : t≤sourceRate) (n j k : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    0<∫x,Real.exp ((t*β/2)*referenceMass k (referenceLift V) T
      (rootJet n (coordinates n x))) ∂law n j α δ β V := by
  have hg : 0<4*SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have h := Mettapedia.ProbabilityTheory.GaussianRealRows.source_moment_pos (rawRows n j α δ V) (scaledReferenceRows n k V T)
    hg hβ (sourceParameter_nonneg ht0) (sourceParameter_lt_one ht) (rawRows_gap hα hδ n j V hV)
    (scaledReferenceRows_domination hα hδ n j k V hV T)
  simpa only [source_exponent n k β t V T,law] using h

lemma reference_source_moment_le {α δ β t : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (ht0 : 0≤t) (ht : t≤sourceRate) (n j k : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫x,Real.exp ((t*β/2)*referenceMass k (referenceLift V) T
      (rootJet n (coordinates n x))) ∂law n j α δ β V)≤Real.exp (6*T.card) := by
  exact (Real.log_le_iff_le_exp (reference_source_moment_pos hα hδ hβ ht0 ht n j k V hV T)).mp
    (reference_entropy hα hδ hβ ht0 ht n j k V hV T).2

/-- The same frozen reference-source tilt leaves a positive conditional mass reserve. -/
lemma reference_tilt_gap {α δ t : ℝ} (hα : 4≤α) (hδ : 4≤δ) (ht0 : 0≤t)
    (ht : t≤sourceRate) (n j k : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n)))
    (x : CoordinateIndex n→ℝ) :
    (7/4:ℝ)*SU2WilsonAveragedStiffness.uniformConditionalRate 4*(∑i,(x i)^2) ≤
      ‖rawRows n j α δ V x‖^2-t*referenceMass k (referenceLift V) T
        (rootJet n (coordinates n x)) := by
  have hd := mul_le_mul_of_nonneg_left (scaledReferenceRows_domination hα hδ n j k V hV T x)
    (sourceParameter_nonneg ht0)
  rw [scaledReferenceRows_mass] at hd
  have he : sourceParameter t*(referenceMass k (referenceLift V) T
      (rootJet n (coordinates n x))/(9*energyUpper))=
      t*referenceMass k (referenceLift V) T (rootJet n (coordinates n x)) := by
    unfold sourceParameter
    field_simp [ne_of_gt energyUpper_pos]
  rw [he] at hd
  have hu := mul_le_mul_of_nonneg_right (sourceParameter_le ht) (sq_nonneg ‖rawRows n j α δ V x‖)
  have hg := rawRows_gap hα hδ n j V hV x
  nlinarith only [hd,hu,hg]

/-- Density dictionary with the complete same-background Schur cost and next penalty. -/
lemma density_eq {δ : ℝ} (hδ : 0≤δ) (n j : ℕ) (α β : ℝ) (V : Field n) (x : CoordinateIndex n→ℝ) :
    Mettapedia.ProbabilityTheory.GaussianQuadraticMoments.realDensity
      (β • Mettapedia.ProbabilityTheory.GaussianRealRows.gram (rawRows n j α δ V)) x=
    Real.exp (-β*(generatedQuadratic (doubleIndex n) j α (referenceLift V)
      (rootVectorL n (coordinates n x))+
        (δ/2)*countingMass (rootBlockL n V (coordinates n x)))) := by
  rw [Mettapedia.ProbabilityTheory.GaussianRealRows.density_eq]
  change Real.exp (-β*‖currentRows n j α δ V (coordinates n x)‖^2/2)=_
  rw [currentRows_norm hδ]
  congr 1
  ring


/-! ## A minimizing shift of the current Gaussian conditional -/

abbrev BoundaryTangent (n : ℕ) := Link 4 n→Vector

def boundaryRows (n : ℕ) : BoundaryTangent n→ₗ[ℝ] MeanRows n :=
  (WithLp.linearEquiv 2 ℝ (Link 4 n→ℍ)).symm.toLinearMap.comp
    (LinearMap.pi (fun l=>imaginary.comp (LinearMap.proj l)))

/-- The retained derivative enters only the next soft mismatch, with its ordered sign. -/
def parentRows (n j : ℕ) (δ : ℝ) : BoundaryTangent n→ₗ[ℝ] CurrentRows n j :=
  (WithLp.linearEquiv 2 ℝ (Rows (WilsonDyadicGeometry.doubleIndex n) j × MeanRows n)).symm.toLinearMap.comp
    ((0 : BoundaryTangent n→ₗ[ℝ] Rows (WilsonDyadicGeometry.doubleIndex n) j).prod
      (-(Real.sqrt δ • boundaryRows n)))

lemma parentRows_norm {δ : ℝ} (hδ : 0≤δ) (n j : ℕ) (A : BoundaryTangent n) :
    ‖parentRows n j δ A‖^2=δ*SU2HaarLaplace.coordinateMass A := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : Rows (WilsonDyadicGeometry.doubleIndex n) j)‖^2+
    ‖-(Real.sqrt δ • boundaryRows n A)‖^2=_
  simp only [norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,norm_neg,norm_smul,mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hδ]
  congr 1
  change ‖WithLp.toLp 2 (fun l=>imaginary (A l))‖^2=_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [norm_imaginary,SU2HaarLaplace.coordinateMass]

/-- Complete generated prior plus the next retained/fine quadratic mismatch. -/
lemma jointRows_norm {δ : ℝ} (hδ : 0≤δ) (n j : ℕ) (α : ℝ) (V : Field n)
    (A : BoundaryTangent n) (a : Tangent n) :
    ‖currentRows n j α δ V a+parentRows n j δ A‖^2=
      2*generatedQuadratic (WilsonDyadicGeometry.doubleIndex n) j α (referenceLift V) (rootVectorL n a)+
        δ*countingMass (rootBlockL n V a-fun l=>imaginary (A l)) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖priorRows n j α V a+0‖^2+
    ‖Real.sqrt δ • meanRows n V a+ -(Real.sqrt δ • boundaryRows n A)‖^2=_
  rw [add_zero,←sub_eq_add_neg,←smul_sub,norm_smul,mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hδ]
  have hp : ‖priorRows n j α V a‖^2=
      2*generatedQuadratic (WilsonDyadicGeometry.doubleIndex n) j α (referenceLift V) (rootVectorL n a) := by
    unfold generatedQuadratic
    change _=2*(‖priorRows n j α V a‖^2/2)
    ring
  rw [hp]
  congr 2
  change ‖WithLp.toLp 2 (rootBlockL n V a-fun l=>imaginary (A l))‖^2=_
  exact PiLp.norm_sq_eq_of_L2 _ _

lemma rootVectorL_mass (n : ℕ) (m : Tangent n) :
    (∑e : Link 4 (doubleIndex n),‖rootVectorL n m e‖^2)=
      SU2HaarLaplace.coordinateMass m := by
  have hi := imaginary_rootJet n m
  have he : countingMass (rootJet n m)=∑e : Link 4 (doubleIndex n),‖vectorL (rootJet n m e)‖^2 := by
    conv_lhs => rw [←hi]
    simp only [countingMass,norm_imaginary]
  exact he.symm.trans (rootJet_mass n m)

/-- The current Schur cost retains the complete finer Gaussian prior and the next soft mismatch. -/
def currentGeneratedQuadratic (n j : ℕ) (α δ : ℝ) (V : Field n)
    (A : BoundaryTangent n) : ℝ :=
  Mettapedia.Analysis.HilbertQuadraticElimination.eliminated (currentRows n j α δ V)
    (parentRows n j δ A)/2

lemma currentGeneratedQuadratic_nonneg (n j : ℕ) (α δ : ℝ) (V : Field n)
    (A : BoundaryTangent n) : 0≤currentGeneratedQuadratic n j α δ V A :=
  div_nonneg (sq_nonneg _) (by norm_num)

lemma currentStationary_cost (n j : ℕ) (α δ : ℝ) (V : Field n)
    (A : BoundaryTangent n) (m : Tangent n)
    (hm : currentRows n j α δ V m= -(currentRows n j α δ V).range.starProjection (parentRows n j δ A)) :
    ‖currentRows n j α δ V m+parentRows n j δ A‖^2=2*currentGeneratedQuadratic n j α δ V A := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.cost_split
    (currentRows n j α δ V) (parentRows n j δ A) m hm m
  simp only [sub_self,map_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at h
  rw [h,currentGeneratedQuadratic]
  ring

/-- Curvature, rather than counting mass, is controlled by the complete current joint form. The coefficient is independent of volume and finer depth. -/
lemma currentPrior_curvature_le {α δ : ℝ} (hα : 4≤α) (hδ : 0≤δ) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : BoundaryTangent n) (m : Tangent n) :
    fieldEnergy (referenceLift V) (rootJet n m)≤9*‖currentRows n j α δ V m+parentRows n j δ A‖^2 := by
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero]
  have hg := generatedQuadratic_lower_four hα (doubleIndex n) j (referenceLift V) hf
    (fun e=>vectorL (rootJet n m e))
  rw [imaginary_rootJet] at hg
  have hj := jointRows_norm hδ n j α V A m
  have hn := mul_nonneg hδ (countingMass_nonneg (rootBlockL n V m-fun l=>imaginary (A l)))
  change (1/18:ℝ)*fieldEnergy (referenceLift V) (rootJet n m)≤
    generatedQuadratic (doubleIndex n) j α (referenceLift V) (rootVectorL n m) at hg
  nlinarith only [hg,hj,hn]

/-- Every current minimizing shift has the same depth-independent mass bound. -/
lemma currentShift_mass_le {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : BoundaryTangent n)
    (m : Tangent n)
    (hm : currentRows n j α δ V m= -(currentRows n j α δ V).range.starProjection (parentRows n j δ A)) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass m≤
      δ*SU2HaarLaplace.coordinateMass A := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.shift_mass_le (currentRows n j α δ V) (parentRows n j δ A)
    m hm SU2HaarLaplace.coordinateMass (4*SU2WilsonAveragedStiffness.uniformConditionalRate 4)
    (currentRows_gap hα hδ n j V hV)
  rwa [parentRows_norm (by linarith : 0≤δ)] at h

/-- A current-step minimizing shift has a mass bound independent of finer depth and volume. This does not bound the total shift of all history variables. -/
lemma exists_currentShift {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : BoundaryTangent n) :
    ∃m : Tangent n,
      currentRows n j α δ V m= -(currentRows n j α δ V).range.starProjection (parentRows n j δ A) ∧
      4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass m≤
        δ*SU2HaarLaplace.coordinateMass A := by
  obtain ⟨m,hm⟩ := Mettapedia.Analysis.HilbertQuadraticElimination.exists_shift
    (currentRows n j α δ V) (parentRows n j δ A)
  refine ⟨m,hm,?_⟩
  exact currentShift_mass_le hα hδ n j V hV A m hm


end Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
