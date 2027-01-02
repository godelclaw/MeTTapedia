import Mettapedia.Analysis.PositiveFourierFactor
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCurvature
import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarQuadratic

/-!
# A positive curvature reference for the averaged Wilson route

Subtract a fixed positive Wilson term from the exact Gaussian curvature
symbol and factor the remainder. The factor has a fixed positive analytic
radius, hence exponentially localized finite-torus coefficients. Nonlinear
completions must transport plaquette chords to the base of each factor row;
positivity of a Fourier symbol alone does not justify arbitrary transports
inside a quadratic expression.

This constructs reference data. Bounds on the difference between an actual
generated action and this reference, and on its normalized source partition
ratios, are not consequences of scalar factorization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Metric
open scoped Classical Matrix ComplexOrder Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaussianAnalytic WilsonKineticCurvature
open SU2WilsonBlockIntegration SU2WilsonAveragedKernel
open Mettapedia.Analysis
open Mettapedia.Analysis.FiniteFourierLocalization

/-- Half the uniform lower bound on the actual curvature coefficients. -/
def wilsonReserve : ℝ := 1/557568
lemma wilsonReserve_pos : 0<wilsonReserve := by norm_num [wilsonReserve]

def factorRadius : ℝ := PositiveFourierFactor.radius precisionRadius 1107296256 wilsonReserve
lemma factorRadius_pos : 0<factorRadius :=
  PositiveFourierFactor.radius_pos precisionRadius_pos (by norm_num) wilsonReserve_pos
lemma factorRadius_le_precision : factorRadius≤precisionRadius :=
  (PositiveFourierFactor.radius_le_half _ _ _).trans (by have h:=precisionRadius_pos; linarith)

def momentumFactor (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  Complex.sqrt (momentumCoefficient j p μ ν-(wilsonReserve:ℂ))

lemma momentumFactor_real (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    momentumFactor j p μ ν =
      (Real.sqrt (WilsonKineticCurvature.coefficient 0 (momentumRoots p) j 1 μ ν-wilsonReserve):ℂ) := by
  unfold momentumFactor momentumCoefficient
  rw [←Complex.ofReal_sub]
  have hc := (coefficient_bounds 0 (momentumRoots p) (momentumRoots_unit p)
    (momentumRoots_compatible p) j 1 μ ν).1
  have hp : 0≤WilsonKineticCurvature.coefficient 0 (momentumRoots p) j 1 μ ν-wilsonReserve := by
    dsimp [wilsonReserve]
    linarith
  exact Complex.sqrt_of_nonneg (Complex.real_le_real.mpr hp)

/-- The positive Wilson reserve and the squared factor reproduce the
actual Gaussian curvature coefficient exactly. -/
theorem momentumFactor_norm_sq (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    wilsonReserve+‖momentumFactor j p μ ν‖^2 =
      WilsonKineticCurvature.coefficient 0 (momentumRoots p) j 1 μ ν := by
  have hc := (coefficient_bounds 0 (momentumRoots p) (momentumRoots_unit p)
    (momentumRoots_compatible p) j 1 μ ν).1
  have hp : 0≤WilsonKineticCurvature.coefficient 0 (momentumRoots p) j 1 μ ν-wilsonReserve := by
    dsimp [wilsonReserve]
    linarith
  rw [momentumFactor_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]
  ring

/-- The factorized curvature symbol is the actual repeated Gaussian
precision, rather than an independently chosen Maxwell surrogate. -/
theorem momentumPrecision_eq_factorSymbol (j : ℕ) (p : Fin 4 → ℝ) :
    momentumPrecision j p = curvatureSymbol
      (SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ => (momentumRoots p 0 μ)^2)
        (1 : AddChar (Site 4 0) ℂ))
      (fun μ ν => ((wilsonReserve+‖momentumFactor j p μ ν‖^2:ℝ):ℂ)) := by
  rw [momentumPrecision, clearedPrecision_eq_curvatureSymbol 0 (momentumRoots p)
    (momentumRoots_unit p) (momentumRoots_compatible p)]
  congr 1
  funext μ ν
  rw [momentumFactor_norm_sq]

theorem momentumFactor_germs (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) (x : ℝ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 factorRadius) ∧
      (∀ z : ℂ, ‖z‖≤factorRadius → ‖F z‖≤40000) ∧
      (∀ t : ℝ, |t|≤factorRadius → momentumFactor j (Function.update p ι (x+t)) μ ν=F (t:ℂ)) := by
  obtain ⟨F,hF,hbound,hmatch⟩ := momentumCoefficient_germs j p ι μ ν x
  have hzero : 2*wilsonReserve≤(F 0).re := by
    have h := hmatch 0 (by simpa only [abs_zero] using precisionRadius_pos.le)
    simp only [add_zero, Complex.ofReal_zero] at h
    rw [←h]
    simpa only [wilsonReserve, momentumCoefficient, Complex.ofReal_re,
      show (2:ℝ)*(1/557568)=1/278784 by norm_num] using
      (coefficient_bounds 0 (momentumRoots (Function.update p ι x))
        (momentumRoots_unit _) (momentumRoots_compatible _) j 1 μ ν).1
  refine ⟨fun z => Complex.sqrt (F z-(wilsonReserve:ℂ)), ?_, ?_, ?_⟩
  · exact PositiveFourierFactor.differentiableOn_factor F precisionRadius_pos
      (by norm_num) wilsonReserve_pos hF hbound hzero
  · intro z hz
    have h := PositiveFourierFactor.factor_norm_le F precisionRadius_pos wilsonReserve_pos.le hbound hz
    refine h.trans ?_
    apply (Real.sqrt_le_iff).mpr
    norm_num [wilsonReserve]
  · intro t ht
    unfold momentumFactor
    rw [hmatch t (ht.trans factorRadius_le_precision)]

theorem contDiff_momentumFactor_coordinate (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x : ℝ => momentumFactor j (Function.update p ι x) μ ν) := by
  apply HolomorphicDiskBounds.contDiff_of_germs _ factorRadius_pos
  intro x
  obtain ⟨F,hF,_,hmatch⟩ := momentumFactor_germs j p ι μ ν x
  exact ⟨F,hF,hmatch⟩

theorem momentumFactor_iteratedDeriv_bound (j : ℕ) (p : Fin 4 → ℝ)
    (ι μ ν : Fin 4) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y : ℝ => momentumFactor j (Function.update p ι y) μ ν) x‖≤
      (k.factorial:ℝ)*40000/(factorRadius/2)^k :=
  HolomorphicDiskBounds.real_iteratedDeriv_bound _ factorRadius_pos
    (momentumFactor_germs j p ι μ ν) k x

theorem momentumFactor_coordinate_periodic (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    Function.Periodic (fun x : ℝ => momentumFactor j (Function.update p ι x) μ ν) (2*Real.pi) := by
  intro x
  exact congrArg (fun z : ℂ => Complex.sqrt (z-(wilsonReserve:ℂ)))
    (momentumCoefficient_coordinate_periodic j p ι μ ν x)

def factorDecayRate : ℝ := factorRadius/(2*Real.pi)
lemma factorDecayRate_pos : 0<factorDecayRate := div_pos factorRadius_pos (by positivity)

/-- The factor is a scalar convolution on each plaquette plane. -/
def factorKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) : ℂ :=
  multiCoefficient (2*Real.pi) (n+3) 3 (fun ι => y ι-x ι)
    (fun p => momentumFactor j p μ ν) 0

def factorSymbol (n j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) : ℂ :=
  Complex.sqrt ((WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν:ℂ)-
    (wilsonReserve:ℂ))

lemma factorSymbol_momentum (n j : ℕ) (p : Site 4 n) (μ ν : Fin 4) :
    factorSymbol n j (momentumChar n p) μ ν =
      momentumFactor j (fun κ => mesh (2*Real.pi) (n+3)*(p κ).val) μ ν := by
  unfold factorSymbol momentumFactor
  rw [coefficient_eq_momentumCoefficient n j (fun _ _ => 1) (by intros; simp) (by intros; simp)
    (momentumChar n p) (fun κ => mesh (2*Real.pi) (n+3)*(p κ).val)]
  intro κ
  simp only [one_pow, one_mul, momentumChar_step_exp, Circle.coe_exp]
  congr 1
  unfold mesh
  push_cast
  ring

lemma factorKernel_eq_multiplier (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    factorKernel n j μ ν x y =
      multiplier n (fun ψ => Matrix.of (fun _ _ => factorSymbol n j ψ μ ν))
        (x,(0:Fin 4)) (y,(0:Fin 4)) := by
  have hc : Fintype.card (Site 4 n)=(n+3)^4 := by simp [Site]
  unfold factorKernel multiCoefficient multiplier
  dsimp only [Matrix.of_apply]
  rw [hc, Nat.cast_pow]
  have hs := Equiv.sum_comp (momentumEquiv n)
    (fun χ : AddChar (Site 4 n) ℂ => χ x*star (χ y)*factorSymbol n j χ μ ν)
  rw [←hs]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change _=momentumChar n p x*star (momentumChar n p y)*factorSymbol n j (momentumChar n p) μ ν
  rw [momentumChar_pair, factorSymbol_momentum]
  simp only [Pi.zero_apply, zero_add]

/-- Exact finite-torus action of the factor on every character. -/
theorem factorKernel_character (n j : ℕ) (μ ν : Fin 4) (ψ : AddChar (Site 4 n) ℂ)
    (x : Site 4 n) :
    (∑ y : Site 4 n, factorKernel n j μ ν x y*ψ y) = ψ x*factorSymbol n j ψ μ ν := by
  let K := fun χ : AddChar (Site 4 n) ℂ => Matrix.of (fun _ _ : Fin 4 => factorSymbol n j χ μ ν)
  have h := congrFun (multiplier_linkMode n K ψ (Pi.single (0:Fin 4) (1:ℂ))) (x,(0:Fin 4))
  simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, linkMode, Pi.single_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, K, Matrix.of_apply,
    ←factorKernel_eq_multiplier] using h

theorem factorKernel_coordinate_decay (n j : ℕ) (μ ν ι : Fin 4) (x y : Site 4 n) :
    ‖factorKernel n j μ ν x y‖≤80000*Real.exp
      (-factorDecayRate*((y ι-x ι).valMinAbs.natAbs:ℝ)) := by
  unfold factorKernel factorDecayRate
  rw [show (80000:ℝ)=2*40000 by norm_num]
  apply multiCoefficient_zmod_exp_decay (n+3) 3 (fun κ => y κ-x κ) _ 0 ι factorRadius_pos
  · intro b
    simpa only [Fin.update_insertNth] using
      contDiff_momentumFactor_coordinate j (ι.insertNth 0 b) ι μ ν
  · intro b
    simpa only [Fin.update_insertNth] using
      momentumFactor_coordinate_periodic j (ι.insertNth 0 b) ι μ ν
  · intro b k t
    simpa only [Fin.update_insertNth] using
      momentumFactor_iteratedDeriv_bound j (ι.insertNth 0 b) ι μ ν k t

lemma coordinate_distance (n : ℕ) (x y : Site 4 n) (μ : Fin 4) :
    dist (position (x, (0:Fin 4)) μ) (position (y, (0:Fin 4)) μ) =
      ((y μ-x μ).valMinAbs.natAbs:ℝ) := by
  rw [dist_comm, dist_eq_norm]
  change ‖coordinateCircle n (y μ)-coordinateCircle n (x μ)‖ = _
  rw [←map_sub, norm_coordinateCircle_eq]

theorem factorKernel_exp_decay (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    ‖factorKernel n j μ ν x y‖≤80000*Real.exp
      (-factorDecayRate*dist (x, (0:Fin 4)) (y, (0:Fin 4))) := by
  obtain ⟨ι,_,hι⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
    (fun κ => nndist (position (x,(0:Fin 4)) κ) (position (y,(0:Fin 4)) κ))
  have hd : dist (x,(0:Fin 4)) (y,(0:Fin 4)) = ((y ι-x ι).valMinAbs.natAbs:ℝ) := by
    rw [dist_link_eq, dist_pi_def, hι]
    exact coordinate_distance n x y ι
  rw [hd]
  exact factorKernel_coordinate_decay n j μ ν ι x y

theorem factorKernel_weighted_row_le (n j : ℕ) (μ ν : Fin 4) (x : Site 4 n) :
    (∑ y : Site 4 n, Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel n j μ ν x y‖) ≤ 80000*exponentialVolumeBound 4 (factorDecayRate/2) := by
  have hp (y : Site 4 n) :
      Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖factorKernel n j μ ν x y‖ ≤
        80000*Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
    calc
      _≤Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
          (80000*Real.exp (-factorDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) :=
        mul_le_mul_of_nonneg_left (factorKernel_exp_decay n j μ ν x y) (Real.exp_nonneg _)
      _=_ := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring
  have hs : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) ≤
      ∑ f : Link 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) f) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro y _
    exact single_le_sum (fun _ _ => Real.exp_nonneg _) (mem_univ (0:Fin 4))
  calc
    _≤∑ y : Site 4 n, 80000*Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
      sum_le_sum (fun y _ => hp y)
    _=80000*∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by rw [mul_sum]
    _≤80000*exponentialVolumeBound 4 (factorDecayRate/2) :=
      mul_le_mul_of_nonneg_left (hs.trans (sum_exp_dist_le (by decide)
        (by have h:=factorDecayRate_pos; linarith) (x,(0:Fin 4)))) (by norm_num)

open SU2WilsonAveragedPaths

/-- An oriented shortest coordinate segment. Negative displacement uses
the inverse of the forward path from the other endpoint. -/
def axisTransport {n : ℕ} {E : Type*} [Group E] (U : Link 4 n → E)
    (x : Site 4 n) (μ : Fin 4) (z : ℤ) : E :=
  if z<0 then (walk U (x+z • step μ) (List.replicate z.natAbs μ))⁻¹
    else walk U x (List.replicate z.natAbs μ)

lemma endpoint_replicate {n : ℕ} (x : Site 4 n) (μ : Fin 4) (k : ℕ) :
    endpoint x (List.replicate k μ) = x+k • step μ := by
  simp [endpoint_eq]

theorem axisTransport_gauge {n : ℕ} {E : Type*} [Group E]
    (g : Site 4 n → E) (U : Link 4 n → E) (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    axisTransport (gaugeAct g U) x μ z =
      g x*axisTransport U x μ z*(g (x+z • step μ))⁻¹ := by
  cases z with
  | ofNat k =>
    unfold axisTransport
    split_ifs with h
    · exact False.elim ((not_lt_of_ge (Int.natCast_nonneg k)) h)
    · rw [walk_gauge, endpoint_replicate]
      rfl
  | negSucc k =>
    have hs : Int.negSucc k<0 := by omega
    have hc : (Int.negSucc k) • (step μ : Site 4 n) = -((k+1) • step μ) := by
      simp [Int.negSucc_eq, neg_smul, add_smul, Nat.cast_smul_eq_nsmul]
    simp only [axisTransport, hs, ↓reduceIte, Int.natAbs_negSucc, walk_gauge,
      endpoint_replicate, hc]
    rw [show x + -((k+1) • step μ)+(k+1) • step μ=x by abel]
    group

def coordinatePoint {n : ℕ} (x y : Site 4 n) (k : ℕ) : Site 4 n :=
  fun μ => if μ.val<k then y μ else x μ

lemma coordinatePoint_zero {n : ℕ} (x y : Site 4 n) : coordinatePoint x y 0=x := by
  funext μ
  simp [coordinatePoint]

lemma coordinatePoint_four {n : ℕ} (x y : Site 4 n) : coordinatePoint x y 4=y := by
  funext μ
  simp [coordinatePoint, μ.isLt]

lemma coordinatePoint_step {n : ℕ} (x y : Site 4 n) (μ : Fin 4) :
    coordinatePoint x y μ.val+(y μ-x μ).valMinAbs • step μ =
      coordinatePoint x y (μ.val+1) := by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp [coordinatePoint, step, zsmul_eq_mul, ZMod.coe_valMinAbs]
  · have hv : ν.val≠μ.val := fun he => h (Fin.ext he)
    have he : (ν.val<μ.val+1) ↔ (ν.val<μ.val) := by omega
    simp [coordinatePoint, step, h, he]

/-- Coordinate order is retained, including across the periodic seam. -/
def connector {n : ℕ} {E : Type*} [Group E] (U : Link 4 n → E) (x y : Site 4 n) : E :=
  axisTransport U (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs *
  axisTransport U (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs *
  axisTransport U (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs *
  axisTransport U (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs

def connectorLength {n : ℕ} (x y : Site 4 n) : ℕ :=
  ∑ μ : Fin 4, (y μ-x μ).valMinAbs.natAbs

/-- The ordered connectors are short also across the periodic seam. -/
theorem connectorLength_le {n : ℕ} (x y : Site 4 n) :
    (connectorLength x y:ℝ)≤4*dist (x,(0:Fin 4)) (y,(0:Fin 4)) := by
  have hμ (μ : Fin 4) : ((y μ-x μ).valMinAbs.natAbs:ℝ)≤dist (x,(0:Fin 4)) (y,(0:Fin 4)) := by
    rw [←coordinate_distance n x y μ, dist_link_eq]
    exact dist_le_pi_dist _ _ μ
  have hs := sum_le_sum (s:=univ) (fun μ _ => hμ μ)
  norm_num only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simpa only [connectorLength, Nat.cast_sum] using hs

theorem connector_gauge {n : ℕ} {E : Type*} [Group E]
    (g : Site 4 n → E) (U : Link 4 n → E) (x y : Site 4 n) :
    connector (gaugeAct g U) x y = g x*connector U x y*(g y)⁻¹ := by
  simp only [connector, axisTransport_gauge]
  have h0 : coordinatePoint x y 0+(y 0-x 0).valMinAbs • step 0=coordinatePoint x y 1 := coordinatePoint_step x y 0
  have h1 : coordinatePoint x y 1+(y 1-x 1).valMinAbs • step 1=coordinatePoint x y 2 := coordinatePoint_step x y 1
  have h2 : coordinatePoint x y 2+(y 2-x 2).valMinAbs • step 2=coordinatePoint x y 3 := coordinatePoint_step x y 2
  have h3 : coordinatePoint x y 3+(y 3-x 3).valMinAbs • step 3=coordinatePoint x y 4 := coordinatePoint_step x y 3
  rw [h0,h1,h2,h3]
  simp only [coordinatePoint_zero, coordinatePoint_four]
  group

@[fun_prop] theorem continuous_axisTransport {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    Continuous (fun U : Field n => axisTransport U x μ z) := by
  unfold axisTransport
  split_ifs
  · exact (continuous_walk _ _).inv
  · exact continuous_walk _ _

@[fun_prop] theorem continuous_connector {n : ℕ} (x y : Site 4 n) :
    Continuous (fun U : Field n => connector U x y) := by unfold connector; fun_prop

def basedPlaquette {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) : SU2 :=
  connector U x p.1*holonomy (fun i => U (linkAt p i))*(connector U x p.1)⁻¹

theorem basedPlaquette_gauge {n : ℕ} (g : Site 4 n → SU2) (U : Field n)
    (x : Site 4 n) (p : Plaquette 4 n) :
    basedPlaquette (gaugeAct g U) x p = g x*basedPlaquette U x p*(g x)⁻¹ := by
  simp only [basedPlaquette, connector_gauge, holonomy_gaugeAct]
  group

@[fun_prop] theorem continuous_basedPlaquette {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) :
    Continuous (fun U : Field n => basedPlaquette U x p) := by
  unfold basedPlaquette holonomy
  fun_prop

def row {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑ y : Site 4 n, (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) •
      WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2))

lemma row_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) :
    row j (gaugeAct g U) p b = frame (g p.1) (g p.1) (row j U p b) := by
  simp only [row, basedPlaquette_gauge, WilsonKineticCompletion.conjugate_chord,
    map_sum, map_smul]

def energyTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) : ℝ :=
  wilsonReserve*potential (holonomy (fun i => U (linkAt p i)))+
    (1/2:ℝ)*(‖row j U p false‖^2+‖row j U p true‖^2)

def energy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) : ℝ :=
  ∑ p∈T, energyTerm j U p

theorem energyTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) : energyTerm j (gaugeAct g U) p = energyTerm j U p := by
  simp only [energyTerm, holonomy_gaugeAct, row_gauge, (frame _ _).norm_map]
  have h : potential (g p.1*holonomy (fun i => U (linkAt p i))*(g p.1)⁻¹) =
      potential (holonomy (fun i => U (linkAt p i))) :=
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _
  rw [h]

theorem energy_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (T : Finset (Plaquette 4 n))
    (U : Field n) : energy j T (gaugeAct g U) = energy j T U := by
  simp only [energy, energyTerm_gauge]

theorem energyTerm_lower {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    wilsonReserve*potential (holonomy (fun i => U (linkAt p i)))≤energyTerm j U p := by
  unfold energyTerm
  nlinarith [sq_nonneg ‖row j U p false‖, sq_nonneg ‖row j U p true‖]

theorem energy_lower {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    wilsonReserve*∑ p∈T, potential (holonomy (fun i => U (linkAt p i)))≤energy j T U := by
  rw [mul_sum]
  exact sum_le_sum (fun p _ => energyTerm_lower j U p)

/-- This energy comparison is global in the fields. It is a property of
the constructed reference, not a source moment under a generated law. -/
def sourceReserve : ℝ := wilsonReserve/WilsonCoherentConcentration.coherentWitnessCost
lemma sourceReserve_pos : 0<sourceReserve :=
  div_pos wilsonReserve_pos WilsonCoherentConcentration.coherentWitnessCost_pos

theorem coherentSource_energy_le {n : ℕ} (j : ℕ) (S : Finset (Plaquette 4 n))
    (U : Field (doubleIndex n)) :
    sourceReserve*WilsonCoherentConcentration.coherentSource S U ≤
      energy j (S.biUnion WilsonAveragedSmallLarge.backwardPlaquettes) U := by
  have h := mul_le_mul_of_nonneg_left
    (WilsonCoherentConcentration.coherentSource_selected_energy_le S U) sourceReserve_pos.le
  have he : sourceReserve*WilsonCoherentConcentration.coherentWitnessCost=wilsonReserve := by
    unfold sourceReserve
    exact div_mul_cancel₀ _ WilsonCoherentConcentration.coherentWitnessCost_pos.ne'
  rw [←mul_assoc, he] at h
  exact h.trans (energy_lower j _ U)

lemma walk_one {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun _ : Link 4 n => (1:SU2)) x ds = 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp only [walk, ih, one_mul]

lemma connector_one {n : ℕ} (x y : Site 4 n) :
    connector (fun _ : Link 4 n => (1:SU2)) x y = 1 := by
  simp [connector, axisTransport, walk_one]

lemma basedPlaquette_one {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) :
    basedPlaquette (fun _ : Link 4 n => (1:SU2)) x p = 1 := by
  simp [basedPlaquette, holonomy, connector_one]

@[fun_prop] lemma continuous_row {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool) :
    Continuous (fun U : Field n => row j U p b) := by unfold row; fun_prop

@[fun_prop] lemma continuous_energyTerm {n : ℕ} (j : ℕ) (p : Plaquette 4 n) :
    Continuous (fun U : Field n => energyTerm j U p) := by unfold energyTerm holonomy; fun_prop

@[fun_prop] lemma continuous_energy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    Continuous (energy j T) := by unfold energy; fun_prop

lemma energyTerm_nonneg {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    0≤energyTerm j U p :=
  (mul_nonneg wilsonReserve_pos.le (potential_bounds _).1).trans (energyTerm_lower j U p)

lemma energy_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    0≤energy j T U := sum_nonneg (fun p _ => energyTerm_nonneg j U p)

lemma energy_one {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    energy j T (fun _ => 1) = 0 := by
  simp [energy, energyTerm, row, basedPlaquette_one, WilsonKineticCompletion.chord_one,
    holonomy, Thermal.potential_eq, scalar_one]

theorem exists_nonzero_energy (n j : ℕ) : ∃ U : Field n, 0<energy j univ U := by
  let p : Plaquette 4 n := (0, ⟨(0,1), by decide⟩)
  let U : Field n := fun e => if e=linkAt p 0 then su2CartanElement Real.pi else 1
  have hp : potential (holonomy (fun i => U (linkAt p i))) = 2 := by
    have h10 : (1:Fin 4) ≠ 0 := by decide
    have h20 : (2:Fin 4) ≠ 0 := by decide
    have h30 : (3:Fin 4) ≠ 0 := by decide
    norm_num [U, holonomy, linkAt_eq_first_iff, h10, h20, h30]
  have ht : 0<energyTerm j U p :=
    (mul_pos wilsonReserve_pos (by rw [hp]; norm_num)).trans_le (energyTerm_lower j U p)
  exact ⟨U, ht.trans_le (single_le_sum (fun q _ => energyTerm_nonneg j U q) (mem_univ p))⟩

open SU2WilsonAveragedHaarQuadratic

lemma contDiff_walk_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e)))
    (x : Site 4 n) (ds : List (Fin 4)) :
    ContDiff ℝ 2 (fun t => quaternion (walk (U t) x ds)) := by
  induction ds generalizing x with
  | nil => simpa only [walk, quaternion_one] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (1:ℍ)))
  | cons μ ds ih =>
    simpa only [walk, quaternion_mul] using (hU (x,μ)).mul (ih (x+step μ))

lemma contDiff_axisTransport_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e)))
    (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    ContDiff ℝ 2 (fun t => quaternion (axisTransport (U t) x μ z)) := by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star, Function.comp_def, starL'_apply] using
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_walk_curve U hU _ _)
  · exact contDiff_walk_curve U hU _ _

lemma contDiff_connector_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (x y : Site 4 n) :
    ContDiff ℝ 2 (fun t => quaternion (connector (U t) x y)) := by
  simpa only [connector, quaternion_mul] using
    (((contDiff_axisTransport_curve U hU _ _ _).mul (contDiff_axisTransport_curve U hU _ _ _)).mul
      (contDiff_axisTransport_curve U hU _ _ _)).mul (contDiff_axisTransport_curve U hU _ _ _)

lemma basedChord_eq {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) :
    WilsonKineticCompletion.chord (basedPlaquette U x p) =
      quaternion (connector U x p.1) *
        (quaternion (holonomy (fun i => U (linkAt p i)))-1) *
          star (quaternion (connector U x p.1)) := by
  rw [WilsonKineticCompletion.chord, basedPlaquette, quaternion_mul, quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star, mul_sub, sub_mul, mul_one]
  have h : quaternion (connector U x p.1)*star (quaternion (connector U x p.1))=1 := by
    rw [←SU2WilsonAveragedLinearization.quaternion_inv_star, ←quaternion_mul, mul_inv_cancel, quaternion_one]
  rw [h]

lemma contDiff_basedChord_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (x : Site 4 n) (p : Plaquette 4 n) :
    ContDiff ℝ 2 (fun t => WilsonKineticCompletion.chord (basedPlaquette (U t) x p)) := by
  simp only [basedChord_eq]
  exact ((contDiff_connector_curve U hU x p.1).mul
    ((contDiff_holonomy_curve U hU p).sub contDiff_const)).mul
      ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_connector_curve U hU x p.1))

/-- Connector responses cancel in the first curvature tangent at identity;
the noncommutative path order is preserved throughout the calculation. -/
theorem basedChord_deriv_flat {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (h0 : U 0 = fun _ => 1)
    (x : Site 4 n) (p : Plaquette 4 n) :
    deriv (fun t => WilsonKineticCompletion.chord (basedPlaquette (U t) x p)) 0 =
      deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0 := by
  let T := fun t => quaternion (connector (U t) x p.1)
  let H := fun t => quaternion (holonomy (fun i => U t (linkAt p i)))
  have ht : HasDerivAt T (deriv T 0) 0 :=
    ((contDiff_connector_curve U hU x p.1).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hh : HasDerivAt H (deriv H 0) 0 :=
    ((contDiff_holonomy_curve U hU p).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hs : HasDerivAt (fun t => star (T t)) ((starL' ℝ : ℍ ≃L[ℝ] ℍ) (deriv T 0)) 0 := by
    convert (starL' ℝ : ℍ ≃L[ℝ] ℍ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ht using 1
    all_goals rfl
  have hd := (ht.mul (hh.sub_const 1)).mul hs
  have hT : T 0=1 := by simp only [T, h0, connector_one, quaternion_one]
  have hH : H 0=1 := by simp [H, h0, holonomy]
  have heq : (fun t => WilsonKineticCompletion.chord (basedPlaquette (U t) x p)) =
      (fun t => T t*(H t-1)*star (T t)) := funext (fun t => basedChord_eq (U t) x p)
  rw [heq]
  simpa only [Pi.mul_def, H, hT, hH, sub_self, mul_zero, zero_mul, add_zero,
    zero_add, one_mul, star_one, mul_one] using hd.deriv

def linearRow {n : ℕ} (j : ℕ) (a : Plaquette 4 n → ℍ) (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑ y : Site 4 n, (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) • a (y,p.2)

lemma contDiff_row_curve {n : ℕ} (j : ℕ) (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (p : Plaquette 4 n) (b : Bool) :
    ContDiff ℝ 2 (fun t => row j (U t) p b) := by
  unfold row
  apply ContDiff.sum
  intro y _
  exact (contDiff_basedChord_curve U hU p.1 (y,p.2)).const_smul
    (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
      else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)

theorem row_deriv_flat {n : ℕ} (j : ℕ) (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (h0 : U 0 = fun _ => 1)
    (p : Plaquette 4 n) (b : Bool) :
    deriv (fun t => row j (U t) p b) 0 = linearRow j
      (fun q => deriv (fun t => quaternion (holonomy (fun i => U t (linkAt q i)))) 0) p b := by
  apply HasDerivAt.deriv
  unfold row linearRow
  apply HasDerivAt.fun_sum
  intro y _
  have h := ((contDiff_basedChord_curve U hU p.1 (y,p.2)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)
  rw [basedChord_deriv_flat U hU h0] at h
  exact h.const_smul (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)

lemma normSquare_hessian_flat (f : ℝ → ℍ) (hf : ContDiff ℝ 2 f) (h0 : f 0=0) :
    HasDerivAt (deriv (fun t => (1/2:ℝ)*‖f t‖^2)) (‖deriv f 0‖^2) 0 := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have he : deriv (fun t => (1/2:ℝ)*‖f t‖^2) =
      (fun t => ⟪f t, deriv f t⟫_ℝ) := by
    funext t
    have h := (((hf.differentiable (by norm_num)).differentiableAt (x:=t)).hasDerivAt.norm_sq).const_mul (1/2:ℝ)
    convert h.deriv using 1
    ring
  rw [he]
  have h := HasDerivAt.inner ℝ
    ((hf.differentiable (by norm_num)).differentiableAt (x:=0)).hasDerivAt
    ((hd.differentiable (by norm_num)).differentiableAt (x:=0)).hasDerivAt
  simpa only [h0, inner_zero_left, add_zero, zero_add, real_inner_self_eq_norm_sq] using h

/-- The full nonlinear reference Hessian on an actual smooth field curve.
Every connector acceleration contact cancels at identity. -/
theorem energyTerm_hessian_flat {n : ℕ} (j : ℕ) (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (h0 : U 0 = fun _ => 1)
    (p : Plaquette 4 n) :
    HasDerivAt (deriv (fun t => energyTerm j (U t) p))
      (wilsonReserve*‖deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0‖^2+
        ‖linearRow j (fun q => deriv (fun t => quaternion (holonomy (fun i => U t (linkAt q i)))) 0) p false‖^2+
        ‖linearRow j (fun q => deriv (fun t => quaternion (holonomy (fun i => U t (linkAt q i)))) 0) p true‖^2) 0 := by
  have hw := SU2WilsonAveragedHessian.potential_hessian
    (fun t => holonomy (fun i => U t (linkAt p i))) (contDiff_holonomy_curve U hU p)
    (by simp [h0, holonomy])
  have hr (b : Bool) := normSquare_hessian_flat (fun t => row j (U t) p b)
    (contDiff_row_curve j U hU p b)
    (by simp [row, h0, basedPlaquette_one, WilsonKineticCompletion.chord_one])
  have he : (fun t => energyTerm j (U t) p) =
      (fun t => wilsonReserve*potential (holonomy (fun i => U t (linkAt p i)))+
        (1/2:ℝ)*‖row j (U t) p false‖^2+(1/2:ℝ)*‖row j (U t) p true‖^2) := by
    funext t
    unfold energyTerm
    ring
  rw [he]
  have hpot := SU2WilsonAveragedHessian.contDiff_potential
    (fun t => holonomy (fun i => U t (linkAt p i))) (contDiff_holonomy_curve U hU p)
  have hdf : ∀ t, DifferentiableAt ℝ (fun t => (1/2:ℝ)*‖row j (U t) p false‖^2) t :=
    fun t => ((((contDiff_row_curve j U hU p false).differentiable (by norm_num)).differentiableAt.norm_sq (𝕜:=ℝ))).const_mul _
  have hdt : ∀ t, DifferentiableAt ℝ (fun t => (1/2:ℝ)*‖row j (U t) p true‖^2) t :=
    fun t => ((((contDiff_row_curve j U hU p true).differentiable (by norm_num)).differentiableAt.norm_sq (𝕜:=ℝ))).const_mul _
  have hederiv : deriv (fun t => wilsonReserve*potential (holonomy (fun i => U t (linkAt p i)))+
      (1/2:ℝ)*‖row j (U t) p false‖^2+(1/2:ℝ)*‖row j (U t) p true‖^2) =
      (fun t => wilsonReserve*deriv (fun s => potential (holonomy (fun i => U s (linkAt p i)))) t+
        deriv (fun s => (1/2:ℝ)*‖row j (U s) p false‖^2) t+
        deriv (fun s => (1/2:ℝ)*‖row j (U s) p true‖^2) t) := by
    funext t
    exact ((((hpot.differentiable (by norm_num)).differentiableAt.hasDerivAt.const_mul wilsonReserve).add
      (hdf t).hasDerivAt).add (hdt t).hasDerivAt).deriv
  rw [hederiv]
  have h := ((hw.const_mul wilsonReserve).add (hr false)).add (hr true)
  simpa only [Pi.add_def, row_deriv_flat j U hU h0] using h

/-! ## Full finite-torus quadratic identification -/

/-- The complex convolution represented by the two real factor rows. -/
def convolution {n : ℕ} (j : ℕ) (μ ν : Fin 4) (a : Site 4 n → ℂ)
    (x : Site 4 n) : ℂ := ∑ y, factorKernel n j μ ν x y*a y

lemma convolution_synthesis {n : ℕ} (j : ℕ) (μ ν : Fin 4)
    (f : AddChar (Site 4 n) ℂ → ℂ) (x : Site 4 n) :
    convolution j μ ν (fun y => ∑ ψ, ψ y*f ψ) x =
      ∑ ψ, ψ x*(factorSymbol n j ψ μ ν*f ψ) := by
  unfold convolution
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul, factorKernel_character]

/-- Parseval retains the counting measure on the finite torus. -/
lemma convolution_parseval {n : ℕ} (j : ℕ) (μ ν : Fin 4)
    (f : AddChar (Site 4 n) ℂ → ℂ) :
    (∑ x : Site 4 n, ‖convolution j μ ν (fun y => ∑ ψ, ψ y*f ψ) x‖^2) =
      (Fintype.card (Site 4 n):ℝ)*∑ ψ, ‖factorSymbol n j ψ μ ν‖^2*‖f ψ‖^2 := by
  simp_rw [convolution_synthesis]
  rw [sum_norm_synthesis]
  simp_rw [norm_mul, mul_pow]

lemma factorSymbol_norm_sq (n j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    wilsonReserve+‖factorSymbol n j ψ μ ν‖^2 =
      WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν := by
  unfold factorSymbol
  rw [←Complex.ofReal_sub]
  have hc := (coefficient_bounds n (fun _ _ => 1) (by intros; simp) (by intros; simp)
    j ψ μ ν).1
  have hp : 0≤WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν-wilsonReserve := by
    dsimp [wilsonReserve]
    linarith
  rw [Complex.sqrt_of_nonneg (Complex.real_le_real.mpr hp), Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]
  ring

/-- Full physical-link Fourier synthesis, including harmonic modes. -/
def linkSynthesis {n : ℕ} (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) : Link 4 n → ℂ :=
  fun e => ∑ ψ, ψ e.1*f ψ e.2

lemma linkSynthesis_eq_sum {n : ℕ} (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    linkSynthesis f = ∑ ψ, linkMode ψ (f ψ) := by
  ext e
  simp [linkSynthesis, linkMode]

lemma linkSynthesis_coefficients (n : ℕ) (A : Link 4 n → ℂ) :
    linkSynthesis (linkCoefficients n A) = A := by
  rw [linkSynthesis_eq_sum]
  exact (linkMode_decomposition n A).symm

lemma multiplier_linkSynthesis {n : ℕ}
    (K : AddChar (Site 4 n) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    multiplier n K *ᵥ linkSynthesis f = linkSynthesis (fun ψ => K ψ *ᵥ f ψ) := by
  change Matrix.toLin' (multiplier n K) (linkSynthesis f) = _
  rw [linkSynthesis_eq_sum, map_sum, linkSynthesis_eq_sum]
  exact Finset.sum_congr rfl (fun ψ _ => multiplier_linkMode n K ψ (f ψ))

lemma linkSynthesis_inner {n : ℕ}
    (f g : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    star (linkSynthesis f) ⬝ᵥ linkSynthesis g =
      (Fintype.card (Site 4 n):ℂ)*∑ ψ, star (f ψ) ⬝ᵥ g ψ := by
  change (∑ e : Link 4 n, star (linkSynthesis f e)*linkSynthesis g e) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [linkSynthesis, sum_star_synthesis]
  rw [←Finset.mul_sum, Finset.sum_comm]
  rfl

lemma multiplier_quadratic {n : ℕ}
    (K : AddChar (Site 4 n) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    (star (linkSynthesis f) ⬝ᵥ (multiplier n K *ᵥ linkSynthesis f)).re =
      (Fintype.card (Site 4 n):ℝ)*∑ ψ, (star (f ψ) ⬝ᵥ (K ψ *ᵥ f ψ)).re := by
  rw [multiplier_linkSynthesis, linkSynthesis_inner]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_sum, zero_mul, sub_zero]

lemma curl_linkSynthesis {n : ℕ} (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
    (x : Site 4 n) (p : Plane 4) :
    WilsonMaxwellBlock.curl (linkSynthesis f) (x,p) =
      ∑ ψ, ψ x*((SU2WilsonAveragedGaugeCoordinates.modeGradient (fun _ => 1) ψ p.1.1)*f ψ p.1.2-
        (SU2WilsonAveragedGaugeCoordinates.modeGradient (fun _ => 1) ψ p.1.2)*f ψ p.1.1) := by
  simp only [WilsonMaxwellBlock.curl, WilsonMaxwellBlock.curlAt, linkSynthesis,
    SU2WilsonAveragedGaugeCoordinates.modeGradient, one_mul, AddChar.map_add_eq_mul,
    ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  ring

/-- One oriented curvature amplitude for each physical plaquette plane. -/
def curvatureAmplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : Fin 4 → ℂ)
    (p : Plane 4) : ℂ :=
  SU2WilsonAveragedGaugeCoordinates.modeGradient (fun _ => 1) ψ p.1.1*a p.1.2-
    SU2WilsonAveragedGaugeCoordinates.modeGradient (fun _ => 1) ψ p.1.2*a p.1.1

lemma curvatureSymbol_quadratic_planes (d a : Fin 4 → ℂ) (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ μ ν, C μ ν=C ν μ) :
    (star a ⬝ᵥ (curvatureSymbol d (fun μ ν => (C μ ν:ℂ)) *ᵥ a)).re =
      ∑ p : Plane 4, C p.1.1 p.1.2*‖d p.1.1*a p.1.2-d p.1.2*a p.1.1‖^2 := by
  rw [curvatureSymbol_quadratic d a C hC, PathBlock.sum_plane_four]
  let F := fun μ ν => C μ ν*‖d μ*a ν-d ν*a μ‖^2
  have hs (μ ν : Fin 4) : F ν μ=F μ ν := by
    dsimp [F]
    rw [hC ν μ, show d ν*a μ-d μ*a ν= -(d μ*a ν-d ν*a μ) by ring, norm_neg]
  have hd (μ : Fin 4) : F μ μ=0 := by simp [F]
  change (1/2:ℝ)*∑ μ, ∑ ν, F μ ν = F 0 1+F 0 2+F 0 3+F 1 2+F 1 3+F 2 3
  simp only [Fin.sum_univ_four, hd, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  ring

/-- The real two-row reference is first compared through its complex
convolution. This expression also applies to arbitrary complex fields. -/
def complexQuadratic {n : ℕ} (j : ℕ) (A : Link 4 n → ℂ) : ℝ :=
  ∑ p : Plaquette 4 n, (wilsonReserve*‖WilsonMaxwellBlock.curl A p‖^2+
    ‖convolution j p.2.1.1 p.2.1.2 (fun y => WilsonMaxwellBlock.curl A (y,p.2)) p.1‖^2)

lemma complexQuadratic_synthesis {n : ℕ} (j : ℕ)
    (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    complexQuadratic j (linkSynthesis f) =
      (Fintype.card (Site 4 n):ℝ)*∑ ψ, ∑ p : Plane 4,
        WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ p.1.1 p.1.2*
          ‖curvatureAmplitude ψ (f ψ) p‖^2 := by
  unfold complexQuadratic
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [curl_linkSynthesis]
  change (∑ p : Plane 4, ∑ x : Site 4 n,
    (wilsonReserve*‖∑ ψ, ψ x*curvatureAmplitude ψ (f ψ) p‖^2+
      ‖convolution j p.1.1 p.1.2 (fun y => ∑ ψ, ψ y*curvatureAmplitude ψ (f ψ) p) x‖^2)) = _
  simp_rw [Finset.sum_add_distrib, ←Finset.mul_sum, sum_norm_synthesis, convolution_parseval]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_left_comm, ←mul_add]
  congr 1
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [←add_mul, factorSymbol_norm_sq]

/-- The full physical reference quadratic form is the actual repeated
Gaussian Schur precision, with its gauge and harmonic kernel retained. -/
theorem complexQuadratic_eq_generatedPrecision (n j : ℕ) (A : Link 4 n → ℂ) :
    complexQuadratic j A =
      (star A ⬝ᵥ (SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun _ _ => 1) j
        (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun _ => 1)) *ᵥ A)).re := by
  rw [SU2WilsonAveragedGaussianPrecision.generatedPrecision_identity_eq_cleared]
  conv_lhs => rw [←linkSynthesis_coefficients n A]
  conv_rhs => rw [←linkSynthesis_coefficients n A]
  rw [complexQuadratic_synthesis, multiplier_quadratic]
  refine congrArg₂ (fun x y : ℝ => x * y) rfl ?_
  apply Finset.sum_congr rfl
  intro ψ _
  rw [clearedPrecision_eq_curvatureSymbol n (fun _ _ => 1) (by intros; simp) (by intros; simp),
    curvatureSymbol_quadratic_planes _ _ _ (coefficient_symm n (fun _ _ => 1) j ψ)]
  simp only [curvatureAmplitude, one_pow]

/-- A real component of the two factor rows. -/
def scalarRow {n : ℕ} (j : ℕ) (a : Plaquette 4 n → ℝ) (p : Plaquette 4 n) (b : Bool) : ℝ :=
  ∑ y : Site 4 n, (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)*a (y,p.2)

lemma scalarRows_norm_complex {n : ℕ} (j : ℕ) (a : Plaquette 4 n → ℝ)
    (p : Plaquette 4 n) :
    (scalarRow j a p false)^2+(scalarRow j a p true)^2 =
      ‖convolution j p.2.1.1 p.2.1.2 (fun y => (a (y,p.2):ℂ)) p.1‖^2 := by
  simp only [scalarRow, Bool.false_eq_true, ↓reduceIte, convolution,
    Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  ring

lemma curl_ofReal {n : ℕ} (A : Link 4 n → ℝ) (p : Plaquette 4 n) :
    WilsonMaxwellBlock.curl (fun e => (A e:ℂ)) p = ((WilsonMaxwellBlock.curl A p:ℝ):ℂ) := by
  simp [WilsonMaxwellBlock.curl, WilsonMaxwellBlock.curlAt]

def scalarQuadratic {n : ℕ} (j : ℕ) (A : Link 4 n → ℝ) : ℝ :=
  ∑ p : Plaquette 4 n, (wilsonReserve*(WilsonMaxwellBlock.curl A p)^2+
    (scalarRow j (WilsonMaxwellBlock.curl A) p false)^2+
    (scalarRow j (WilsonMaxwellBlock.curl A) p true)^2)

lemma scalarQuadratic_eq_complex {n : ℕ} (j : ℕ) (A : Link 4 n → ℝ) :
    scalarQuadratic j A = complexQuadratic j (fun e => (A e:ℂ)) := by
  unfold scalarQuadratic complexQuadratic
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [curl_ofReal]
  rw [add_assoc, scalarRows_norm_complex]
  simp [Complex.norm_real, sq_abs]

theorem scalarQuadratic_eq_generatedPrecision (n j : ℕ) (A : Link 4 n → ℝ) :
    scalarQuadratic j A =
      (star (fun e => (A e:ℂ)) ⬝ᵥ
        (SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun _ _ => 1) j
          (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun _ => 1)) *ᵥ
            (fun e => (A e:ℂ)))).re := by
  rw [scalarQuadratic_eq_complex, complexQuadratic_eq_generatedPrecision]

lemma linearRow_norm_components {n : ℕ} (j : ℕ) (a : Plaquette 4 n → Vector)
    (p : Plaquette 4 n) (b : Bool) :
    ‖linearRow j (fun q => imaginary (a q)) p b‖^2 =
      ∑ k : Fin 3, (scalarRow j (fun q => a q k) p b)^2 := by
  have he : linearRow j (fun q => imaginary (a q)) p b =
      imaginary (∑ y : Site 4 n, (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) • a (y,p.2)) := by
    simp only [linearRow, map_sum, map_smul]
  rw [he, norm_imaginary, EuclideanSpace.real_norm_sq_eq]
  simp only [scalarRow, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

lemma curl_component {n : ℕ} (A : Link 4 n → Vector) (p : Plaquette 4 n) (k : Fin 3) :
    WilsonMaxwellBlock.curl A p k = WilsonMaxwellBlock.curl (fun e => A e k) p := rfl

def tangentQuadratic {n : ℕ} (j : ℕ) (A : Link 4 n → Vector) : ℝ :=
  ∑ p : Plaquette 4 n, (wilsonReserve*‖WilsonMaxwellBlock.curl A p‖^2+
    ‖linearRow j (fun q => imaginary (WilsonMaxwellBlock.curl A q)) p false‖^2+
    ‖linearRow j (fun q => imaginary (WilsonMaxwellBlock.curl A q)) p true‖^2)

lemma tangentQuadratic_eq_components {n : ℕ} (j : ℕ) (A : Link 4 n → Vector) :
    tangentQuadratic j A = ∑ k : Fin 3, scalarQuadratic j (fun e => A e k) := by
  unfold tangentQuadratic scalarQuadratic
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [EuclideanSpace.real_norm_sq_eq, linearRow_norm_components, curl_component]
  simp only [Finset.mul_sum, Finset.sum_add_distrib]

lemma contDiff_energyTerm_curve {n : ℕ} (j : ℕ) (U : ℝ → Field n)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e))) (p : Plaquette 4 n) :
    ContDiff ℝ 2 (fun t => energyTerm j (U t) p) := by
  exact (contDiff_const.mul
    (SU2WilsonAveragedHessian.contDiff_potential _ (contDiff_holonomy_curve U hU p))).add
      (contDiff_const.mul (((contDiff_row_curve j U hU p false).norm_sq ℝ).add
        ((contDiff_row_curve j U hU p true).norm_sq ℝ)))

/-- The ordered nonlinear plaquettes and their connectors have the full
reference quadratic as their actual second derivative at identity. -/
theorem energy_hessian_identity {n : ℕ} (j : ℕ) (A : Link 4 n → Vector) :
    HasDerivAt (deriv (fun t : ℝ => energy j univ (fun e => expChart (t • A e))))
      (tangentQuadratic j A) 0 := by
  have hu (e : Link 4 n) : ContDiff ℝ 2 (fun t => quaternion (expChart (t • A e))) :=
    SU2WilsonAveragedHessian.contDiff_expChart (A e)
  have hd (p : Plaquette 4 n) := energyTerm_hessian_flat j
    (fun t e => expChart (t • A e)) hu (by ext e; simp) p
  simp only [SU2WilsonAveragedHessian.deriv_holonomy, norm_imaginary] at hd
  simpa only [energy, tangentQuadratic] using
    SU2WilsonAveragedHessian.hasDerivAt_deriv_sum _ _
      (fun p => Filter.Eventually.of_forall (fun t =>
        ((contDiff_energyTerm_curve j _ hu p).differentiable (by norm_num)).differentiableAt)) hd

/-- All three Lie algebra components have exactly the actual repeated
Gaussian precision. No low-momentum, harmonic, or gauge mode is removed. -/
theorem energy_hessian_eq_generatedPrecision (n j : ℕ) (A : Link 4 n → Vector) :
    HasDerivAt (deriv (fun t : ℝ => energy j univ (fun e => expChart (t • A e))))
      (∑ k : Fin 3, (star (fun e => (A e k:ℂ)) ⬝ᵥ
        (SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun _ _ => 1) j
          (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun _ => 1)) *ᵥ
            (fun e => (A e k:ℂ)))).re) 0 := by
  have h := energy_hessian_identity j A
  rw [tangentQuadratic_eq_components] at h
  simp_rw [scalarQuadratic_eq_generatedPrecision] at h
  exact h

#print axioms energy_hessian_eq_generatedPrecision
#print axioms momentumFactor_norm_sq
#print axioms factorKernel_coordinate_decay
#print axioms energy_gauge
#print axioms coherentSource_energy_le
#print axioms energyTerm_hessian_flat
#print axioms exists_nonzero_energy
#print axioms factorKernel_weighted_row_le
#print axioms momentumPrecision_eq_factorSymbol
#print axioms factorKernel_character
end Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
