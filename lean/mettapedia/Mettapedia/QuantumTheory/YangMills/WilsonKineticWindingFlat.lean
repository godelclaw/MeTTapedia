import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingResponse
import Mettapedia.QuantumTheory.YangMills.SU2FlatGaussianSchur
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Complete flat Hessian of the ordered winding reference

The continuous square-root multiplier has real, even Fourier coefficients.
Its ordered integer paths produce the covariant convolution at every Cartan
background, including resonant characters. Absolute summability justifies
differentiating the actual nonlinear row. Parseval and the complete
three-color Schur decomposition identify the genuine second derivative.

A fixed gauge reduction then proves the identity for every flat SU(2)
background, every full real link tangent and every generated depth, at the
original kernel penalty four. Harmonic and gauge modes are retained. The
Wilson quadratic convention accounts for the factor two between the second
derivative and the attained half-squared-row Schur minimum.

The signed winding correction added to the existing reference therefore
has the required full flat quadratic germ. This is a statement about the
constructed leading kinetic reference. It does not identify a finite-beta
nonlinear generated Haar marginal, prove its curved-background comparison,
or supply normalized source or large-field activity estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Filter
open scoped Classical Topology ComplexOrder Quaternion ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonAveragedGaussianOrdering SU2WilsonAveragedTemporal
open SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedPropagatorChain
open SU2WilsonAveragedGaussianNoise
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

/-! ## Conjugation and the real Fourier coefficients -/

private lemma geometricAliasWeight_star (L : ℕ) [NeZero L] (z : ℂ) (χ : AddChar (ZMod L) ℂ) :
    geometricAliasWeight L (star z) (χ⁻¹) = star (geometricAliasWeight L z χ) := by
  have hc : χ⁻¹ 1 = star (χ 1) := by
    rw [AddChar.inv_apply', AddChar.inv_apply_eq_conj]
    rfl
  simp only [geometricAliasWeight, hc]
  rw [←star_mul, ←star_cycleMean]
  simp only [star_mul, star_star]
  ring_nf

private lemma cycleSymbol_star (z : ℂ) : cycleSymbol (star z) = star (cycleSymbol z) := by
  simp only [cycleSymbol, star_sub, star_ofNat, star_inv₀]

private lemma cycleCos_star (z : ℂ) : cycleCos (star z) = star (cycleCos z) := by
  simp only [cycleCos, star_div₀, star_add, star_ofNat, star_inv₀]

private lemma geometricBarePropagator_star (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (μ : Fin 4) :
    geometricBarePropagator L (fun ν => star (z ν)) μ =
      star (geometricBarePropagator L z μ) := by
  let e : (Fin 4 → AddChar (ZMod L) ℂ) ≃ (Fin 4 → AddChar (ZMod L) ℂ) :=
    Equiv.inv _
  let f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ := fun ξ =>
    (∏ ν : Fin 4, geometricAliasWeight L (star (z ν)) (ξ ν)) *
      geometricAliasWeight L (star (z μ)) (ξ μ) *
        (∑ ν : Fin 4, cycleSymbol (star (z ν) * ξ ν 1))⁻¹
  have hh : ∑ ξ, f ξ = ∑ ξ, f (e ξ) := (Equiv.sum_comp e f).symm
  have hw (ξ : Fin 4 → AddChar (ZMod L) ℂ) (ν : Fin 4) :
      geometricAliasWeight L (star (z ν)) ((e ξ) ν) =
        star (geometricAliasWeight L (z ν) (ξ ν)) := by
    exact geometricAliasWeight_star L (z ν) (ξ ν)
  have hp (ξ : Fin 4 → AddChar (ZMod L) ℂ) (ν : Fin 4) :
      star (z ν) * (e ξ) ν 1 = star (z ν * ξ ν 1) := by
    simp only [e, Equiv.inv_apply, Pi.inv_apply, AddChar.inv_apply',
      AddChar.inv_apply_eq_conj, Complex.star_def, map_mul]
  unfold geometricBarePropagator
  change ((L:ℂ)⁻¹)^2 * (∑ ξ, f ξ) = _
  rw [hh]
  simp only [f, hw, hp, cycleSymbol_star]
  simp only [star_mul, star_sum, star_prod, star_inv₀, star_pow, star_natCast]
  simp only [mul_comm, mul_assoc]

private lemma geometricPropagator_star (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (μ : Fin 4) :
    geometricPropagator L α A B (fun ν => star (z ν)) μ =
      star (geometricPropagator L α A B z μ) := by
  unfold geometricPropagator
  rw [geometricBarePropagator_star, ←star_pow, cycleCos_star]
  simp only [star_add, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma diagonalFlow_conjugate_phase (n m j : ℕ) (α : ℝ)
    (u v : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖=1) (hu : ∀ k μ, (u (k+1) μ)^2=u k μ)
    (hvunit : ∀ k μ, ‖v k μ‖=1) (hv : ∀ k μ, (v (k+1) μ)^2=v k μ)
    (ψ : AddChar (Site 4 n) ℂ) (φ : AddChar (Site 4 m) ℂ)
    (hphase : ∀ μ, (v 0 μ)^2*φ (step μ)=star ((u 0 μ)^2*ψ (step μ))) (μ : Fin 4) :
    diagonalFlow m α v j (barePropagator (fun ν => (v (j+1) ν)^2)) φ μ =
      star (diagonalFlow n α u j (barePropagator (fun ν => (u (j+1) ν)^2)) ψ μ) := by
  let : NeZero ((2:ℕ)^(j+1)) := ⟨pow_ne_zero _ (by decide)⟩
  rw [diagonalFlow_bare_geometric m j α v hv hvunit φ μ,
    diagonalFlow_bare_geometric n j α u hu hunit ψ μ]
  rw [←geometricPropagator_star]
  apply congrFun (geometricPropagator_branch (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
    (baseFinePhase m (j+1) φ v) (fun ν => star (baseFinePhase n (j+1) ψ u ν))
    (baseFinePhase_norm m (j+1) φ v hvunit) _) μ
  intro ν
  rw [←star_pow, baseFinePhase_power m (j+1) φ v hv,
    baseFinePhase_power n (j+1) ψ u hu, hphase]

open SU2WilsonAveragedGaugeCoordinates WilsonKineticCurvature WilsonKineticReference

private lemma reciprocalCoefficient_star (d w : Fin 4 → ℂ) (μ ν : Fin 4) :
    reciprocalCoefficient (fun κ => star (d κ)) (fun κ => star (w κ)) μ ν =
      star (reciprocalCoefficient d w μ ν) := by
  simp only [reciprocalCoefficient, star_mul, star_star, star_inv₀, star_sum]
  simp only [mul_comm, mul_assoc]

private lemma coefficient_conjugate_phase (n m j : ℕ) (u v : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ, ‖u k μ‖=1) (hu : ∀ k μ, (u (k+1) μ)^2=u k μ)
    (hvunit : ∀ k μ, ‖v k μ‖=1) (hv : ∀ k μ, (v (k+1) μ)^2=v k μ)
    (ψ : AddChar (Site 4 n) ℂ) (φ : AddChar (Site 4 m) ℂ)
    (hphase : ∀ μ, (v 0 μ)^2*φ (step μ)=star ((u 0 μ)^2*ψ (step μ))) (μ ν : Fin 4) :
    coefficient m v j φ μ ν = coefficient n u j ψ μ ν := by
  have hd : modeGradient (fun κ => (v 0 κ)^2) φ =
      fun κ => star (modeGradient (fun κ => (u 0 κ)^2) ψ κ) := by
    funext κ
    simp only [modeGradient, hphase, star_sub, star_one]
  by_cases hzero : modeGradient (fun κ => (u 0 κ)^2) ψ=0
  · have hz : modeGradient (fun κ => (v 0 κ)^2) φ=0 := by
      rw [hd, hzero]
      funext κ
      simp
    rw [coefficient_one_of_gradient_zero m v hvunit hv j φ hz,
      coefficient_one_of_gradient_zero n u hunit hu j ψ hzero]
  · have hz : modeGradient (fun κ => (v 0 κ)^2) φ≠0 := by
      intro h
      apply hzero
      funext κ
      have hh:=congrFun h κ
      rw [hd] at hh
      simpa using hh
    apply Complex.ofReal_injective
    calc
      (coefficient m v j φ μ ν:ℂ) =
          star (coefficient n u j ψ μ ν:ℂ) := by
        rw [coefficient_eq_reciprocal m v hvunit hv j φ hz,
          coefficient_eq_reciprocal n u hunit hu j ψ hzero, hd]
        simp_rw [diagonalFlow_conjugate_phase n m j 4 u v hunit hu hvunit hv ψ φ hphase,
          ←star_inv₀]
        exact reciprocalCoefficient_star _ _ μ ν
      _ = _ := by simp

lemma momentumCoefficient_neg (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    momentumCoefficient j (-p) μ ν=momentumCoefficient j p μ ν := by
  unfold momentumCoefficient
  refine congrArg Complex.ofReal ?_
  apply coefficient_conjugate_phase 0 0 j _ _ (momentumRoots_unit p)
    (momentumRoots_compatible p) (momentumRoots_unit (-p)) (momentumRoots_compatible (-p)) 1 1
  intro κ
  simp only [momentumRoots_coarse, AddChar.one_apply, mul_one, Pi.neg_apply,
    Complex.ofReal_neg, Complex.star_def, ←Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

lemma momentumFactor_neg (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    momentumFactor j (-p) μ ν=momentumFactor j p μ ν := by
  simp only [momentumFactor, momentumCoefficient_neg]

open Mettapedia.Analysis.PeriodicFourierLocalization UnitAddTorus MeasureTheory

lemma torusFactor_neg (j : ℕ) (μ ν : Fin 4) (x : UnitAddTorus (Fin 4)) :
    torusFactor j μ ν (-x)=torusFactor j μ ν x := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_torusQuotient.surjective x
  have hn : -(torusQuotient p)=torusQuotient (-p) := by
    funext i
    simp only [Pi.neg_apply, torusQuotient, AddCircle.coe_neg]
  rw [hn]
  simp only [torusFactor, torusDescend_coe]
  have he : (fun i => 2*Real.pi*(-p i))= -(fun i => 2*Real.pi*p i) := by
    funext i
    simp
  change momentumFactor j (fun i => 2*Real.pi*(-p i)) μ ν = _
  rw [he, momentumFactor_neg]

lemma torusFactor_star (j : ℕ) (μ ν : Fin 4) (x : UnitAddTorus (Fin 4)) :
    star (torusFactor j μ ν x)=torusFactor j μ ν x := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_torusQuotient.surjective x
  simp only [torusFactor, torusDescend_coe, momentumFactor_real, Complex.star_def,
    Complex.conj_ofReal]

attribute [local instance high] instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsNegInvariant (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsNegInvariant AddCircle.haarAddCircle)

private lemma mFourier_argument_neg {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier k (-x)=mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply,
    smul_neg, neg_smul]

private lemma mFourierCoeff_of_even {ι : Type*} [Fintype ι] (f : UnitAddTorus ι → ℂ)
    (hf : ∀x, f (-x)=f x) (k : ι → ℤ) : mFourierCoeff f (-k)=mFourierCoeff f k := by
  unfold mFourierCoeff
  rw [←integral_neg_eq_self (fun x => mFourier (-k) x • f x) volume]
  simp only [mFourier_argument_neg, hf, neg_neg]

private lemma star_mFourierCoeff {ι : Type*} [Fintype ι] (f : UnitAddTorus ι → ℂ)
    (hf : ∀x, star (f x)=f x) (k : ι → ℤ) :
    star (mFourierCoeff f k)=mFourierCoeff f (-k) := by
  unfold mFourierCoeff
  change (starRingEnd ℂ) (∫x,mFourier (-k) x*f x)=_
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  have hh : (starRingEnd ℂ) (f x)=f x := hf x
  simp only [smul_eq_mul, neg_neg, mFourier_neg, map_mul, Complex.conj_conj, hh]

lemma factorCoefficient_neg (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    factorCoefficient j μ ν (-k)=factorCoefficient j μ ν k :=
  mFourierCoeff_of_even _ (torusFactor_neg j μ ν) k

lemma factorCoefficient_star (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    star (factorCoefficient j μ ν k)=factorCoefficient j μ ν k := by
  have hh:=star_mFourierCoeff _ (torusFactor_star j μ ν) k
  exact hh.trans (factorCoefficient_neg j μ ν k)

lemma factorCoefficient_im (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    (factorCoefficient j μ ν k).im=0 :=
  Complex.conj_eq_iff_im.mp (factorCoefficient_star j μ ν k)

private lemma fourier_real_momentum (k : ℤ) (p : ℝ) :
    fourier k ((p/(2*Real.pi):ℝ):UnitAddCircle) =
      Complex.exp ((p:ℂ)*Complex.I)^k := by
  rw [fourier_coe_apply, ←Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

lemma hasSum_factor_character (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    HasSum (fun k => factorCoefficient j μ ν k *
      ∏ i : Fin 4, Complex.exp ((p i:ℂ)*Complex.I)^(k i))
      (momentumFactor j p μ ν) := by
  simpa only [mFourier, ContinuousMap.coe_mk, fourier_real_momentum] using
    hasSum_factor j μ ν p

private lemma exists_phase_angles (ζ : Fin 4 → ℂ) (hζ : ∀μ, ‖ζ μ‖=1) :
    ∃p : Fin 4 → ℝ, ∀μ, ζ μ=Complex.exp ((p μ:ℂ)*Complex.I) := by
  choose p hp using fun μ => (Complex.norm_eq_one_iff (ζ μ)).mp (hζ μ)
  exact ⟨p,fun μ => (hp μ).symm⟩

lemma hasSum_factor_covariant (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ, ‖u k μ‖=1) (hu : ∀k μ, (u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    HasSum (fun k => factorCoefficient j μ ν k *
      ∏ i : Fin 4, ((u 0 i)^2*ψ (step i))^(k i))
      (Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))) := by
  have hz (κ : Fin 4) : ‖(u 0 κ)^2*ψ (step κ)‖=1 := by
    simp only [norm_mul, norm_pow, hunit, one_pow, AddChar.norm_apply, one_mul]
  obtain ⟨p,hp⟩:=exists_phase_angles _ hz
  have hh:=hasSum_factor_character j μ ν p
  simp_rw [←hp] at hh
  rw [momentumFactor, ←coefficient_eq_momentumCoefficient n j u hunit hu ψ p hp μ ν] at hh
  exact hh

open SU2WilsonAveragedGaussianPrecision SU2WilsonAveragedSchur SU2WilsonAveragedAlias

/-! ## The precision identity at every resonant character -/

private lemma clearedPrecision_phaseTilt (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ, (b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ)
    (p : Fin 4 → ℝ)
    (hp : ∀κ, (b 0 κ:ℂ)^2*ψ (step κ)=Complex.exp ((p κ:ℂ)*Complex.I)) (t : ℝ) :
    clearedPrecision n (fun k μ => (phaseTilt b t k μ:ℂ)) j ψ =
      momentumPrecision j (Function.update p 0 (p 0+2*t)) := by
  have hcompat : ∀k μ, (phaseTilt b t (k+1) μ:ℂ)^2=(phaseTilt b t k μ:ℂ) := by
    intro k μ
    exact_mod_cast phaseTilt_compatible b hb t k μ
  unfold momentumPrecision
  apply clearedPrecision_eq_of_phase n 0 j _ _
    (fun k μ => (phaseTilt b t k μ).norm_coe) hcompat
    (momentumRoots_unit _) (momentumRoots_compatible _) ψ 1
  intro κ
  simp only [momentumRoots_coarse, AddChar.one_apply, mul_one]
  by_cases hκ : κ=0
  · subst κ
    simp only [phaseTilt, ite_true, pow_zero, div_one, Circle.coe_mul,
      Circle.coe_exp, Function.update_self]
    calc
      ((b 0 0:ℂ)*Complex.exp ((t:ℂ)*Complex.I))^2*ψ (step 0) =
          ((b 0 0:ℂ)^2*ψ (step 0))*Complex.exp ((t:ℂ)*Complex.I)^2 := by ring
      _ = Complex.exp ((p 0:ℂ)*Complex.I)*Complex.exp ((t:ℂ)*Complex.I)^2 := by rw [hp]
      _ = _ := by
        rw [←Complex.exp_nat_mul, ←Complex.exp_add]
        congr 1
        push_cast
        ring
  · simpa only [phaseTilt, hκ, ite_false, Circle.exp_zero, Circle.coe_mul,
      Circle.coe_one, mul_one, Function.update_of_ne hκ] using hp κ

private lemma continuous_clearedPrecision_tilt (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ, (b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Continuous (fun t : ℝ => clearedPrecision n (fun k κ => (phaseTilt b t k κ:ℂ)) j ψ μ ν) := by
  obtain ⟨p,hp⟩:=exists_phase_angles (fun κ => (b 0 κ:ℂ)^2*ψ (step κ)) (by
    intro κ
    simp only [norm_mul,norm_pow,(b 0 κ).norm_coe,one_pow,AddChar.norm_apply,one_mul])
  have he : (fun t : ℝ => clearedPrecision n (fun k κ => (phaseTilt b t k κ:ℂ)) j ψ μ ν)=
      (fun t => momentumPrecision j (Function.update p 0 (p 0+2*t)) μ ν) := by
    funext t
    rw [clearedPrecision_phaseTilt n j b hb ψ p hp t]
  rw [he]
  exact (contDiff_momentumPrecision_coordinate j p 0 μ ν).continuous.comp (by fun_prop)

/-- The exact generated Maxwell matrix equals its cleared Fourier multiplier at every compatible Cartan background, including all resonances. -/
theorem generatedPrecision_eq_cleared_all (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ, (b (k+1) μ)^2=b k μ) (j : ℕ) :
    SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun k μ => (b k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ => (b (j+1) μ:ℂ)^2)) =
        multiplier n (clearedPrecision n (fun k μ => (b k μ:ℂ)) j) := by
  ext e f
  have hP:=continuous_generatedPrecision_tilt (by norm_num : (0:ℝ)<4) n j b hb
  have hK : Continuous (fun t : ℝ =>
      multiplier n (clearedPrecision n (fun k μ => (phaseTilt b t k μ:ℂ)) j) e f) := by
    unfold multiplier
    exact continuous_const.mul (continuous_finsetSum _ (fun ψ _ =>
      continuous_const.mul (continuous_clearedPrecision_tilt n j b hb ψ e.2 f.2)))
  have hh:=bound_of_nonresonant n b hb
    (fun c => ‖SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun k μ => (c k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ => (c (j+1) μ:ℂ)^2)) e f -
        multiplier n (clearedPrecision n (fun k μ => (c k μ:ℂ)) j) e f‖) 0
    (((hP.matrix_elem e f).sub hK).norm.continuousAt) (by
      intro c hc h0
      rw [generatedPrecision_eq_cleared n c hc h0 j]
      simp only [sub_self, norm_zero, le_refl])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

open SU2WilsonAveragedPaths SU2WilsonAveragedCartanJets SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonBlockIntegration SU2WilsonAveragedHaarQuadratic
open WilsonKineticResponse WilsonFlatKineticComparison WilsonFlatGaussianSources

private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-! ## Differentiating the actual ordered nonlinear rows -/

lemma axisTransport_constant {E : Type*} [Group E] {n : ℕ} (b : Fin 4 → E)
    (x : Site 4 n) (μ : Fin 4) (k : ℤ) :
    axisTransport (fun e : Link 4 n => b e.2) x μ k = b μ ^ k := by
  cases k with
  | ofNat k => simp [axisTransport, SU2WilsonAveragedCartanJets.walk_constant]
  | negSucc k => simp [axisTransport, SU2WilsonAveragedCartanJets.walk_constant, zpow_negSucc]

lemma integerConnector_constant {E : Type*} [Group E] {n : ℕ} (b : Fin 4 → E)
    (x : Site 4 n) (k : Fin 4 → ℤ) :
    integerConnector (fun e : Link 4 n => b e.2) x k =
      b 0 ^ k 0 * b 1 ^ k 1 * b 2 ^ k 2 * b 3 ^ k 3 := by
  simp only [integerConnector, axisTransport_constant]

lemma integerConnector_cartan {n : ℕ} (b : Fin 4 → Circle) (x : Site 4 n) (k : Fin 4 → ℤ) :
    integerConnector (fun e : Link 4 n => cartanHom (b e.2)) x k =
      cartanHom (∏μ : Fin 4, b μ ^ k μ) := by
  rw [integerConnector_constant (fun μ => cartanHom (b μ)) x k]
  simp only [Fin.prod_univ_four, map_mul, map_zpow, mul_assoc]

lemma quaternion_integerConnector_cartan {n : ℕ} (b : Fin 4 → Circle)
    (x : Site 4 n) (k : Fin 4 → ℤ) :
    quaternion (integerConnector (fun e : Link 4 n => cartanHom (b e.2)) x k) =
      ((∏μ : Fin 4, (b μ:ℂ) ^ k μ : ℂ):ℍ) := by
  rw [integerConnector_cartan, quaternion_cartanHom]
  congr 1

lemma integerBasedChord_eq {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    WilsonKineticCompletion.chord (integerBased U p k) =
      quaternion (integerConnector U p.1 k) *
        (quaternion (holonomy (fun i => U (linkAt (p.1+residue n k,p.2) i)))-1) *
          star (quaternion (integerConnector U p.1 k)) := by
  rw [WilsonKineticCompletion.chord, integerBased, quaternion_mul, quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star, mul_sub, sub_mul, mul_one]
  have hq : quaternion (integerConnector U p.1 k)*star (quaternion (integerConnector U p.1 k))=1 := by
    rw [←SU2WilsonAveragedLinearization.quaternion_inv_star, ←quaternion_mul, mul_inv_cancel, quaternion_one]
  rw [hq]

lemma rotate_ray_eq_leftVariation {n : ℕ} (B : Field n) (A : WilsonKineticResponse.Tangent n) (t : ℝ) :
    rotate B (t • A)=leftVariation B (fun e => imaginary (A e)) t := by
  funext e
  simp only [rotate, leftVariation, Pi.smul_apply, vectorL_imaginary]

lemma integerBasedChord_ray_deriv {n : ℕ} (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0)
    (A : WilsonKineticResponse.Tangent n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    deriv (fun t : ℝ => WilsonKineticCompletion.chord (integerBased (rotate B (t • A)) p k)) 0 =
      adjointAction (integerConnector B p.1 k)
        (fieldCurl B (fun e => imaginary (A e)) (p.1+residue n k,p.2)) := by
  let T (t : ℝ) := quaternion (integerConnector (rotate B (t • A)) p.1 k)
  let H (t : ℝ) := quaternion (holonomy (fun i => rotate B (t • A) (linkAt (p.1+residue n k,p.2) i)))
  have ht : ContDiff ℝ 2 T := by
    exact ((jet_integerConnector B p.1 k 0).1.comp (by fun_prop)).of_le (by simp)
  have hT : HasDerivAt T (deriv T 0) 0 := (ht.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hH : HasDerivAt H
      (fieldCurl B (fun e => imaginary (A e)) (p.1+residue n k,p.2)) 0 := by
    have hh:=((SU2WilsonAveragedHaarQuadratic.contDiff_holonomy_curve
      (leftVariation B (fun e => imaginary (A e)))
      (contDiff_leftVariation _ _) (p.1+residue n k,p.2)).differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=0)
    rw [holonomy_variation_deriv B hB _ (by intro e; simp)] at hh
    simpa only [H, rotate_ray_eq_leftVariation] using hh
  have hd:=((hT.mul (hH.sub_const 1)).mul hT.star).deriv
  have hHzero : H 0=1 := by simp only [H,zero_smul,rotate_zero,flat_holonomy B hB,quaternion_one]
  have he : (fun t : ℝ => WilsonKineticCompletion.chord (integerBased (rotate B (t • A)) p k))=
      (fun t => T t*(H t-1)*star (T t)) := by
    funext t
    exact integerBasedChord_eq (rotate B (t • A)) p k
  rw [he]
  change deriv ((T*(fun t => H t-1))*(fun t => star (T t))) 0=_
  rw [hd]
  simp only [Pi.mul_apply,hHzero,sub_self,mul_zero,zero_mul,zero_add,add_zero]
  simp only [T,zero_smul,rotate_zero,adjointAction]

def integerCovariantRow {n : ℕ} (j : ℕ) (B : Field n) (D : Link 4 n → ℍ)
    (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑' k, realCoefficient j p.2.1.1 p.2.1.2 b k •
    adjointAction (integerConnector B p.1 k) (fieldCurl B D (p.1+residue n k,p.2))

lemma integerRow_contDiffAt_ray {n : ℕ} (j : ℕ) (B : Field n)
    (A : WilsonKineticResponse.Tangent n) (p : Plaquette 4 n) (b : Bool) :
    ContDiffAt ℝ ∞ (fun t : ℝ => integerRow j (rotate B (t • A)) p b) 0 := by
  have hx:= (integerRow_contDiffOn j B p b) 0 (Metric.mem_ball_self rotationRadius_pos)
  have hx' : ContDiffAt ℝ ∞ (fun X => integerRow j (rotate B X) p b) 0 :=
    hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self rotationRadius_pos))
  have hy : ContDiff ℝ ∞ (fun t : ℝ => t • A) := by fun_prop
  have h0 : (0:ℝ) • A=(0:WilsonKineticResponse.Tangent n) := zero_smul _ _
  rw [←h0] at hx'
  exact hx'.comp 0 hy.contDiffAt

lemma integerRow_ray_deriv {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0)
    (A : WilsonKineticResponse.Tangent n) (p : Plaquette 4 n) (b : Bool) :
    deriv (fun t : ℝ => integerRow j (rotate B (t • A)) p b) 0 =
      integerCovariantRow j B (fun e => imaginary (A e)) p b := by
  let L : ℝ →L[ℝ] WilsonKineticResponse.Tangent n := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hrowdiff : DifferentiableAt ℝ (fun X => integerRow j (rotate B X) p b) 0 := by
    exact ((integerRow_contDiffOn j B p b) 0 (Metric.mem_ball_self rotationRadius_pos)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self rotationRadius_pos)) |>.differentiableAt (by simp)
  have h0 : L 0=0 := by simp [L]
  have hdrow:=(((h0.symm ▸ hrowdiff).hasFDerivAt).comp 0 L.hasFDerivAt).hasDerivAt
  simp only [Function.comp_def,L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,zero_smul,one_smul] at hdrow
  rw [hdrow.deriv]
  unfold integerCovariantRow
  have hs:=integerRow_fderiv_hasSum j B p b A
  symm
  apply HasSum.tsum_eq
  apply hs.congr_fun
  intro k
  have hf : ContDiff ℝ ∞ (fun X : WilsonKineticResponse.Tangent n =>
      realCoefficient j p.2.1.1 p.2.1.2 b k •
        WilsonKineticCompletion.chord (integerBased (rotate B X) p k)) :=
    ((jet_integerBased B p k 0).1.sub contDiff_const).const_smul _ |>.of_le (by simp)
  have hh:=(((hf.differentiable (by simp) (L 0)).hasFDerivAt).comp 0 L.hasFDerivAt).hasDerivAt.deriv
  simp only [Function.comp_def,L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,zero_smul,one_smul] at hh
  rw [←hh]
  have hc : DifferentiableAt ℝ (fun t : ℝ => WilsonKineticCompletion.chord (integerBased (rotate B (t • A)) p k)) 0 :=
    ((((jet_integerBased B p k 0).1.sub contDiff_const).comp (by fun_prop)).differentiable (by simp) 0)
  have hfinal:=hc.hasDerivAt.const_smul (realCoefficient j p.2.1.1 p.2.1.2 b k)
  rw [integerBasedChord_ray_deriv B hB A p k] at hfinal
  exact hfinal.deriv.symm

private lemma normSquare_hessian_flat_at {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : ℝ → F) (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0=0) :
    HasDerivAt (deriv (fun t => (1/2:ℝ)*‖f t‖^2)) (‖deriv f 0‖^2) 0 := by
  have hd : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have he : deriv (fun t => (1/2:ℝ)*‖f t‖^2) =ᶠ[𝓝 0]
      (fun t => ⟪f t,deriv f t⟫_ℝ) := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    have hh:=((ht.differentiableAt (by norm_num)).hasDerivAt.norm_sq).const_mul (1/2:ℝ)
    convert hh.deriv using 1
    ring
  have hh:=HasDerivAt.inner ℝ (hf.differentiableAt (by norm_num)).hasDerivAt
    (hd.differentiableAt (by norm_num)).hasDerivAt
  have hh' : HasDerivAt (fun t => ⟪f t,deriv f t⟫_ℝ) (‖deriv f 0‖^2) 0 := by
    simpa only [h0,inner_zero_left,inner_zero_right,add_zero,zero_add,real_inner_self_eq_norm_sq] using hh
  exact hh'.congr_of_eventuallyEq he

private lemma second_response_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0)
    (hdf : HasDerivAt (deriv f) a 0) (hdg : HasDerivAt (deriv g) b 0) :
    HasDerivAt (deriv (fun t => f t+g t)) (a+b) 0 := by
  apply (hdf.add hdg).congr_of_eventuallyEq
  filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with t ht hs
  exact ((ht.differentiableAt (by norm_num)).hasDerivAt.add
    (hs.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- The genuine second derivative of one nonlinear integer-path energy at a flat field. Connector acceleration contacts vanish because the plaquette chord itself is zero. -/
lemma integerEnergyTerm_hessian_flat {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0)
    (A : WilsonKineticResponse.Tangent n) (p : Plaquette 4 n) :
    HasDerivAt (deriv (fun t : ℝ => integerEnergyTerm j (rotate B (t • A)) p))
      (wilsonReserve*‖fieldCurl B (fun e => imaginary (A e)) p‖^2+
        ‖integerCovariantRow j B (fun e => imaginary (A e)) p false‖^2+
        ‖integerCovariantRow j B (fun e => imaginary (A e)) p true‖^2) 0 := by
  let U (t : ℝ) := rotate B (t • A)
  have hU (e : Link 4 n) : ContDiff ℝ 2 (fun t : ℝ => quaternion (U t e)) := by
    simpa only [U,rotate_ray_eq_leftVariation] using
      contDiff_leftVariation B (fun e => imaginary (A e)) e
  have hp:=SU2WilsonAveragedHessian.contDiff_potential
    (fun t => holonomy (fun i => U t (linkAt p i))) (contDiff_holonomy_curve U hU p)
  have hw:=SU2WilsonAveragedHessian.potential_hessian
    (fun t => holonomy (fun i => U t (linkAt p i))) (contDiff_holonomy_curve U hU p)
    (by simp only [U,zero_smul,rotate_zero,flat_holonomy B hB])
  have hcurl : deriv (fun t : ℝ => quaternion (holonomy (fun i => U t (linkAt p i)))) 0 =
      fieldCurl B (fun e => imaginary (A e)) p := by
    simpa only [U,rotate_ray_eq_leftVariation] using
      holonomy_variation_deriv B hB (fun e => imaginary (A e)) (by intro e; simp) p
  rw [hcurl] at hw
  have hw' : HasDerivAt
      (deriv (fun t => wilsonReserve*potential (holonomy (fun i => U t (linkAt p i)))))
      (wilsonReserve*‖fieldCurl B (fun e => imaginary (A e)) p‖^2) 0 := by
    have he : deriv (fun t => wilsonReserve*potential (holonomy (fun i => U t (linkAt p i)))) =
        fun t => wilsonReserve*deriv (fun s => potential (holonomy (fun i => U s (linkAt p i)))) t := by
      funext t
      exact ((hp.differentiable (by norm_num) t).hasDerivAt.const_mul wilsonReserve).deriv
    rw [he]
    exact hw.const_mul wilsonReserve
  have hr (b : Bool) := integerRow_contDiffAt_ray j B A p b
  have hz (b : Bool) : integerRow j (U 0) p b=0 := by
    simp only [U,zero_smul,rotate_zero]
    exact integerRow_flat j B (flat_holonomy B hB) p b
  have hd (b : Bool) := normSquare_hessian_flat_at (fun t => integerRow j (U t) p b)
    ((hr b).of_le (by simp)) (hz b)
  simp only [U,integerRow_ray_deriv j B hB A] at hd
  have hrc (b : Bool) : ContDiffAt ℝ 1 (fun t => (1/2:ℝ)*‖integerRow j (U t) p b‖^2) 0 :=
    (contDiffAt_const.mul ((hr b).norm_sq ℝ)).of_le (by simp)
  have hpc : ContDiffAt ℝ 1 (fun t => wilsonReserve*potential (holonomy (fun i => U t (linkAt p i)))) 0 :=
    (contDiff_const.mul hp).contDiffAt.of_le (by norm_num)
  have hh:=second_response_add (hpc.add (hrc false)) (hrc true)
    (second_response_add hpc (hrc false) hw' (hd false)) (hd true)
  have he : (fun t : ℝ => integerEnergyTerm j (U t) p)=
      (fun t => (wilsonReserve*potential (holonomy (fun i => U t (linkAt p i))))+
        (1/2:ℝ)*‖integerRow j (U t) p false‖^2+(1/2:ℝ)*‖integerRow j (U t) p true‖^2) := by
    funext t
    unfold integerEnergyTerm
    ring
  change HasDerivAt (deriv (fun t => integerEnergyTerm j (U t) p)) _ 0
  rw [he]
  exact hh

/-! ## Covariant convolution and complete counting Parseval -/

def phasePower (ζ : Fin 4 → ℂ) (k : Fin 4 → ℤ) : ℂ := ∏μ : Fin 4, ζ μ ^ k μ

lemma character_residue (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (k : Fin 4 → ℤ) :
    ψ (residue n k)=∏μ : Fin 4,ψ (step μ)^k μ := by
  have he : residue n k=∑μ : Fin 4,k μ • step μ := by
    funext ν
    simp [Finset.sum_apply,StrongCouplingCrossing.step,zsmul_eq_mul,residue]
  rw [he,Fin.sum_univ_four]
  simp only [AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow,Fin.prod_univ_four,mul_assoc]

lemma phasePower_character (n : ℕ) (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (k : Fin 4 → ℤ) :
    phasePower (fun μ => ζ μ*ψ (step μ)) k=phasePower ζ k*ψ (residue n k) := by
  simp only [phasePower,mul_zpow,prod_mul_distrib,character_residue]

lemma norm_phasePower (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) (k : Fin 4 → ℤ) :
    ‖phasePower ζ k‖=1 := by
  simp only [phasePower,norm_prod,norm_zpow,hζ,one_zpow,prod_const_one]

def covariantConvolution {n : ℕ} (j : ℕ) (ζ : Fin 4 → ℂ) (μ ν : Fin 4)
    (a : Site 4 n → ℂ) (x : Site 4 n) : ℂ :=
  ∑'k, factorCoefficient j μ ν k*phasePower ζ k*a (x+residue n k)

lemma covariantConvolution_synthesis {n : ℕ} (j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ, ‖u k μ‖=1) (hu : ∀k μ, (u (k+1) μ)^2=u k μ)
    (μ ν : Fin 4) (f : AddChar (Site 4 n) ℂ → ℂ) (x : Site 4 n) :
    covariantConvolution j (fun μ => (u 0 μ)^2) μ ν (fun y => ∑ψ,ψ y*f ψ) x =
      ∑ψ,ψ x*(Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))*f ψ) := by
  have hs (ψ : AddChar (Site 4 n) ℂ) :=
    (hasSum_factor_covariant n j u hunit hu ψ μ ν).mul_right (ψ x*f ψ)
  have hh:=hasSum_sum (s:=univ) (fun ψ _ => hs ψ)
  have ht (k : Fin 4 → ℤ) :
      (∑ψ : AddChar (Site 4 n) ℂ,
        (factorCoefficient j μ ν k*∏i : Fin 4,((u 0 i)^2*ψ (step i))^k i)*(ψ x*f ψ)) =
      factorCoefficient j μ ν k*phasePower (fun μ => (u 0 μ)^2) k*
        (∑ψ : AddChar (Site 4 n) ℂ,ψ (x+residue n k)*f ψ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ψ _
    change (factorCoefficient j μ ν k*phasePower (fun μ => (u 0 μ)^2*ψ (step μ)) k)*(ψ x*f ψ)=_
    rw [phasePower_character,AddChar.map_add_eq_mul]
    ring
  have hh' : HasSum (fun k => factorCoefficient j μ ν k*phasePower (fun μ => (u 0 μ)^2) k*
      (∑ψ : AddChar (Site 4 n) ℂ,ψ (x+residue n k)*f ψ))
      (∑ψ,ψ x*(Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))*f ψ)) := by
    have he : (∑ψ : AddChar (Site 4 n) ℂ,
        Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))*(ψ x*f ψ)) =
        ∑ψ : AddChar (Site 4 n) ℂ,
          ψ x*(Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))*f ψ) := by
      apply sum_congr rfl
      intro ψ _
      ring
    rw [←he]
    exact hh.congr_fun (fun k => (ht k).symm)
  exact hh'.tsum_eq

open SU2WilsonAveragedFourier
open scoped Matrix

def covariantCurvatureAmplitude {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (v : Fin 4 → ℂ) (p : Plane 4) : ℂ :=
  modeGradient ζ ψ p.1.1*v p.1.2-modeGradient ζ ψ p.1.2*v p.1.1

lemma covariantCurl_linkSynthesis {n : ℕ} (ζ : Fin 4 → ℂ)
    (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) (x : Site 4 n) (p : Plane 4) :
    MaxwellAveragedBackground.curlAt ζ (linkSynthesis f) x p.1.1 p.1.2 =
      ∑ψ,ψ x*covariantCurvatureAmplitude ζ ψ (f ψ) p := by
  simp only [MaxwellAveragedBackground.curlAt,linkSynthesis,
    AddChar.map_add_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro ψ _
  simp only [covariantCurvatureAmplitude,modeGradient]
  ring

lemma covariantConvolution_parseval {n : ℕ} (j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ, ‖u k μ‖=1) (hu : ∀k μ, (u (k+1) μ)^2=u k μ)
    (μ ν : Fin 4) (f : AddChar (Site 4 n) ℂ → ℂ) :
    (∑x : Site 4 n, ‖covariantConvolution j (fun μ => (u 0 μ)^2) μ ν (fun y => ∑ψ,ψ y*f ψ) x‖^2) =
      (Fintype.card (Site 4 n):ℝ)*∑ψ,
        ‖Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))‖^2*‖f ψ‖^2 := by
  simp_rw [covariantConvolution_synthesis j u hunit hu]
  rw [sum_norm_synthesis]
  simp_rw [norm_mul,mul_pow]

lemma covariantFactor_norm_sq (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ, ‖u k μ‖=1) (hu : ∀k μ, (u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    wilsonReserve+‖Complex.sqrt ((coefficient n u j ψ μ ν:ℂ)-(wilsonReserve:ℂ))‖^2 =
      coefficient n u j ψ μ ν := by
  have hpos : 0≤coefficient n u j ψ μ ν-wilsonReserve := by
    have hh:=(coefficient_bounds n u hunit hu j ψ μ ν).1
    dsimp [wilsonReserve]
    linarith
  rw [←Complex.ofReal_sub,Complex.sqrt_of_nonneg (Complex.real_le_real.mpr hpos),
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hpos]
  ring

def covariantQuadratic {n : ℕ} (j : ℕ) (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ) : ℝ :=
  ∑p : Plaquette 4 n,
    (wilsonReserve*‖MaxwellAveragedBackground.curlAt ζ A p.1 p.2.1.1 p.2.1.2‖^2+
      ‖covariantConvolution j ζ p.2.1.1 p.2.1.2
        (fun y => MaxwellAveragedBackground.curlAt ζ A y p.2.1.1 p.2.1.2) p.1‖^2)

lemma covariantQuadratic_synthesis {n : ℕ} (j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ, ‖u k μ‖=1) (hu : ∀k μ, (u (k+1) μ)^2=u k μ)
    (f : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) :
    covariantQuadratic j (fun μ => (u 0 μ)^2) (linkSynthesis f) =
      (Fintype.card (Site 4 n):ℝ)*∑ψ,∑p : Plane 4,
        coefficient n u j ψ p.1.1 p.1.2*
          ‖covariantCurvatureAmplitude (fun μ => (u 0 μ)^2) ψ (f ψ) p‖^2 := by
  unfold covariantQuadratic
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [covariantCurl_linkSynthesis]
  change (∑p : Plane 4, ∑x : Site 4 n,
    (wilsonReserve*‖∑ψ,ψ x*covariantCurvatureAmplitude (fun μ => (u 0 μ)^2) ψ (f ψ) p‖^2+
      ‖covariantConvolution j (fun μ => (u 0 μ)^2) p.1.1 p.1.2
        (fun y => ∑ψ,ψ y*covariantCurvatureAmplitude (fun μ => (u 0 μ)^2) ψ (f ψ) p) x‖^2)) = _
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_norm_synthesis,
    covariantConvolution_parseval j u hunit hu]
  conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [mul_left_comm,←mul_add]
  congr 1
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro ψ _
  rw [←add_mul,covariantFactor_norm_sq n j u hunit hu]

/-- The full complex covariant row energy equals the generated Schur matrix quadratic, with the original torus counting normalization. -/
theorem covariantQuadratic_eq_generatedPrecision (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ, (b (k+1) μ)^2=b k μ) (A : Link 4 n → ℂ) :
    covariantQuadratic j (fun μ => (b 0 μ:ℂ)^2) A =
      (star A ⬝ᵥ (SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun k μ => (b k μ:ℂ)) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ => (b (j+1) μ:ℂ)^2)) *ᵥ A)).re := by
  let u := fun k μ => (b k μ:ℂ)
  have hunit : ∀k μ, ‖u k μ‖=1 := fun k μ => (b k μ).norm_coe
  have hu : ∀k μ, (u (k+1) μ)^2=u k μ := by
    intro k μ
    dsimp [u]
    exact_mod_cast hb k μ
  rw [generatedPrecision_eq_cleared_all n b hb j]
  conv_lhs => rw [←linkSynthesis_coefficients n A]
  conv_rhs => rw [←linkSynthesis_coefficients n A]
  rw [covariantQuadratic_synthesis j u hunit hu,multiplier_quadratic]
  refine congrArg₂ (fun x y : ℝ => x * y) rfl ?_
  apply sum_congr rfl
  intro ψ _
  rw [clearedPrecision_eq_curvatureSymbol n u hunit hu j ψ,
    curvatureSymbol_quadratic_planes _ _ _ (coefficient_symm n u j ψ)]
  rfl

lemma summable_factorCoefficient_norm (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k => ‖factorCoefficient j μ ν k‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _
    (summable_factorCoefficient_weighted j μ ν)
  intro k
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact Real.one_le_exp_iff.mpr (by positivity [factorDecayRate_pos])

lemma covariantConvolution_hasSum {n : ℕ} (j : ℕ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (μ ν : Fin 4) (a : Site 4 n → ℂ) (x : Site 4 n) :
    HasSum (fun k => factorCoefficient j μ ν k*phasePower ζ k*a (x+residue n k))
      (covariantConvolution j ζ μ ν a x) := by
  have hb (k : Fin 4 → ℤ) :
      ‖factorCoefficient j μ ν k*phasePower ζ k*a (x+residue n k)‖ ≤
        ‖factorCoefficient j μ ν k‖*‖a‖ := by
    rw [norm_mul,norm_mul,norm_phasePower ζ hζ,mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a (x+residue n k)) (norm_nonneg _)
  exact (Summable.of_norm_bounded ((summable_factorCoefficient_norm j μ ν).mul_right ‖a‖) hb).hasSum

lemma factorCoefficient_eq_re (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    ((factorCoefficient j μ ν k).re:ℂ)=factorCoefficient j μ ν k :=
  Complex.conj_eq_iff_re.mp (factorCoefficient_star j μ ν k)

lemma realCoefficient_true (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    realCoefficient j μ ν true k=0 := by
  simp only [realCoefficient,ite_true,factorCoefficient_im]

lemma integerCovariantRow_true {n : ℕ} (j : ℕ) (B : Field n) (D : Link 4 n → ℍ)
    (p : Plaquette 4 n) : integerCovariantRow j B D p true=0 := by
  simp only [integerCovariantRow,realCoefficient_true,zero_smul,tsum_zero]

lemma cartan_path_phase (b : Fin 4 → Circle) (k : Fin 4 → ℤ) :
    ((∏μ : Fin 4,b μ ^ k μ : Circle):ℂ)^2=phasePower (fun μ => (b μ:ℂ)^2) k := by
  have hh : (∏μ : Fin 4,b μ ^ k μ)^2=∏μ : Fin 4,(b μ ^ 2)^k μ := by
    rw [←Finset.prod_pow]
    apply prod_congr rfl
    intro μ _
    simp only [pow_two,mul_zpow]
  have hc:=congrArg (fun z : Circle => (z:ℂ)) hh
  simpa only [phasePower,Fin.prod_univ_four,Circle.coe_mul,Circle.coe_pow,Circle.coe_zpow] using hc

/-! ## All three real SU(2) color directions -/

open SU2WilsonAveragedFlat

private def complexQuaternionL : ℂ →L[ℝ] ℍ :=
  ⟨Quaternion.ofComplex.toLinearMap,Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional⟩

private def neutralComplexL : ℂ →L[ℝ] ℍ :=
  complexQuaternionL.comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)

private lemma neutralComplexL_apply (z : ℂ) : neutralComplexL z=((z*Complex.I:ℂ):ℍ) := by
  change ((Complex.I*z:ℂ):ℍ)=_
  rw [mul_comm]

private lemma norm_color_quaternion (w z : ℂ) :
    ‖neutralComplexL w+chargedL z‖^2=‖w‖^2+‖z‖^2 := by
  rw [pow_two,←Quaternion.normSq_eq_norm_mul_self,
    ←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [neutralComplexL_apply,chargedL_apply,charged,Quaternion.normSq_def',Complex.normSq_apply,pow_two]
  ring

lemma adjointAction_cartan_complex (b : Circle) (z : ℂ) :
    adjointAction (cartanHom b) (z:ℍ)=(z:ℍ) := by
  simp only [adjointAction,quaternion_cartanHom,star_complex,
    ←Quaternion.coeComplex_mul]
  congr 1
  calc
    (b:ℂ)*z*(starRingEnd ℂ) (b:ℂ)=z*((b:ℂ)*(starRingEnd ℂ) (b:ℂ)) := by ring
    _ = z := by rw [Complex.mul_conj',b.norm_coe];simp

lemma adjointAction_cartan_charged (b : Circle) (z : ℂ) :
    adjointAction (cartanHom b) (chargedL z)=chargedL ((b:ℂ)^2*z) := by
  simp only [adjointAction,quaternion_cartanHom,chargedL_apply,complex_adjoint_charged]

private lemma fieldCurl_cartan_neutral {n : ℕ} (b : Fin 4 → Circle) (r : Link 4 n → ℝ)
    (p : Plaquette 4 n) :
    fieldCurl (fun e : Link 4 n => cartanHom (b e.2))
      (fun e => neutralComplexL (r e:ℂ)) p =
        neutralComplexL ((WilsonMaxwellBlock.curl r p:ℝ):ℂ) := by
  simp only [fieldCurl,neutralComplexL_apply,adjointAction_cartan_complex,
    StrongCouplingCrossing.linkAt,WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt]
  apply Quaternion.ext <;> simp

lemma fieldCurl_cartan_charged {n : ℕ} (b : Fin 4 → Circle) (z : Link 4 n → ℂ)
    (p : Plaquette 4 n) :
    fieldCurl (fun e : Link 4 n => cartanHom (b e.2)) (fun e => chargedL (z e)) p =
      chargedL (MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z p.1 p.2.1.1 p.2.1.2) := by
  simp only [fieldCurl,StrongCouplingCrossing.linkAt,adjointAction_cartan_charged,
    MaxwellAveragedBackground.curlAt]
  rw [←map_add,←map_sub,←map_sub]
  rfl

private lemma imaginary_joinColor (r : ℝ) (z : ℂ) :
    imaginary (joinColor r z)=neutralComplexL (r:ℂ)+chargedL z := by
  rw [joinColor_eq,map_add,imaginary_neutralVector,imaginary_chargedVector,neutralComplexL_apply]
  rfl

private lemma fieldCurl_cartan_color {n : ℕ} (b : Fin 4 → Circle)
    (r : Link 4 n → ℝ) (z : Link 4 n → ℂ) (p : Plaquette 4 n) :
    fieldCurl (fun e : Link 4 n => cartanHom (b e.2))
      (fun e => imaginary (joinColor (r e) (z e))) p =
        neutralComplexL ((WilsonMaxwellBlock.curl r p:ℝ):ℂ)+
          chargedL (MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z p.1 p.2.1.1 p.2.1.2) := by
  have he : (fun e : Link 4 n => imaginary (joinColor (r e) (z e)))=
      (fun e => neutralComplexL (r e:ℂ))+(fun e => chargedL (z e)) := by
    funext e
    exact imaginary_joinColor (r e) (z e)
  rw [he,fieldCurl_add,fieldCurl_cartan_neutral,fieldCurl_cartan_charged]

private lemma integerTransport_cartan_color {n : ℕ} (b : Fin 4 → Circle)
    (r : Link 4 n → ℝ) (z : Link 4 n → ℂ) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    adjointAction (integerConnector (fun e : Link 4 n => cartanHom (b e.2)) p.1 k)
      (fieldCurl (fun e : Link 4 n => cartanHom (b e.2))
        (fun e => imaginary (joinColor (r e) (z e))) (p.1+residue n k,p.2)) =
      neutralComplexL ((WilsonMaxwellBlock.curl r (p.1+residue n k,p.2):ℝ):ℂ)+
        chargedL (phasePower (fun μ => (b μ:ℂ)^2) k*
          MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z
            (p.1+residue n k) p.2.1.1 p.2.1.2) := by
  rw [fieldCurl_cartan_color,adjointAction_add,integerConnector_cartan,
    neutralComplexL_apply,adjointAction_cartan_complex,adjointAction_cartan_charged,
    cartan_path_phase]

private lemma integerCovariantRow_cartan_color {n : ℕ} (j : ℕ) (b : Fin 4 → Circle)
    (r : Link 4 n → ℝ) (z : Link 4 n → ℂ) (p : Plaquette 4 n) :
    integerCovariantRow j (fun e : Link 4 n => cartanHom (b e.2))
      (fun e => imaginary (joinColor (r e) (z e))) p false =
      neutralComplexL (covariantConvolution j (fun _ => 1) p.2.1.1 p.2.1.2
        (fun y => ((WilsonMaxwellBlock.curl r (y,p.2):ℝ):ℂ)) p.1)+
      chargedL (covariantConvolution j (fun μ => (b μ:ℂ)^2) p.2.1.1 p.2.1.2
        (fun y => MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z y p.2.1.1 p.2.1.2) p.1) := by
  have hζ (μ : Fin 4) : ‖(b μ:ℂ)^2‖=1 := by rw [norm_pow,(b μ).norm_coe,one_pow]
  have hsN:=(covariantConvolution_hasSum j (fun _ => 1) (by intro μ;simp)
    p.2.1.1 p.2.1.2 (fun y => ((WilsonMaxwellBlock.curl r (y,p.2):ℝ):ℂ)) p.1).mapL neutralComplexL
  have hsC:=(covariantConvolution_hasSum j (fun μ => (b μ:ℂ)^2) hζ p.2.1.1 p.2.1.2
    (fun y => MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z y p.2.1.1 p.2.1.2) p.1).mapL chargedL
  have hs:=hsN.add hsC
  unfold integerCovariantRow
  apply HasSum.tsum_eq
  apply hs.congr_fun
  intro k
  have hc : factorCoefficient j p.2.1.1 p.2.1.2 k =
      (realCoefficient j p.2.1.1 p.2.1.2 false k:ℂ) := by
    simpa only [realCoefficient,Bool.false_eq_true,↓reduceIte] using
      (factorCoefficient_eq_re j p.2.1.1 p.2.1.2 k).symm
  have hN : neutralComplexL (factorCoefficient j p.2.1.1 p.2.1.2 k*phasePower (fun _ => 1) k*
      ((WilsonMaxwellBlock.curl r (p.1+residue n k,p.2):ℝ):ℂ)) =
      realCoefficient j p.2.1.1 p.2.1.2 false k •
        neutralComplexL ((WilsonMaxwellBlock.curl r (p.1+residue n k,p.2):ℝ):ℂ) := by
    rw [hc]
    have hPower : phasePower (fun _ => 1) k=1 := by simp [phasePower]
    rw [hPower,mul_one,←Complex.real_smul,map_smul]
  have hC : chargedL (factorCoefficient j p.2.1.1 p.2.1.2 k*
      phasePower (fun μ => (b μ:ℂ)^2) k*
        MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z
          (p.1+residue n k) p.2.1.1 p.2.1.2) =
      realCoefficient j p.2.1.1 p.2.1.2 false k •
        chargedL (phasePower (fun μ => (b μ:ℂ)^2) k*
          MaxwellAveragedBackground.curlAt (fun μ => (b μ:ℂ)^2) z
            (p.1+residue n k) p.2.1.1 p.2.1.2) := by
    rw [hc,mul_assoc,←Complex.real_smul,map_smul]
  change realCoefficient j p.2.1.1 p.2.1.2 false k •
    adjointAction (integerConnector (fun e : Link 4 n => cartanHom (b e.2)) p.1 k)
      (fieldCurl (fun e : Link 4 n => cartanHom (b e.2))
        (fun e => imaginary (joinColor (r e) (z e))) (p.1+residue n k,p.2)) = _
  rw [integerTransport_cartan_color,smul_add]
  exact congrArg₂ (fun a b : ℍ => a+b) hN.symm hC.symm

def integerQuadratic {n : ℕ} (j : ℕ) (B : Field n) (A : WilsonKineticResponse.Tangent n) : ℝ :=
  ∑p : Plaquette 4 n,
    (wilsonReserve*‖fieldCurl B (fun e => imaginary (A e)) p‖^2+
      ‖integerCovariantRow j B (fun e => imaginary (A e)) p false‖^2+
      ‖integerCovariantRow j B (fun e => imaginary (A e)) p true‖^2)

private lemma curl_covariant_one {n : ℕ} (r : Link 4 n → ℝ) (p : Plaquette 4 n) :
    MaxwellAveragedBackground.curlAt (fun _=>1) (fun e=>(r e:ℂ)) p.1 p.2.1.1 p.2.1.2 =
      ((WilsonMaxwellBlock.curl r p:ℝ):ℂ) := by
  simp [MaxwellAveragedBackground.curlAt,WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt]

lemma integerQuadratic_cartan_color {n : ℕ} (j : ℕ) (b : Fin 4 → Circle)
    (r : Link 4 n → ℝ) (z : Link 4 n → ℂ) :
    integerQuadratic j (fun e : Link 4 n=>cartanHom (b e.2)) (fun e=>joinColor (r e) (z e)) =
      covariantQuadratic j (fun _=>1) (fun e=>(r e:ℂ))+
        covariantQuadratic j (fun μ=>(b μ:ℂ)^2) z := by
  unfold integerQuadratic covariantQuadratic
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp_rw [fieldCurl_cartan_color,integerCovariantRow_cartan_color,
    integerCovariantRow_true,norm_color_quaternion]
  simp_rw [show (fun y=>MaxwellAveragedBackground.curlAt (fun _=>1) (fun e=>(r e:ℂ)) y p.2.1.1 p.2.1.2)=
    (fun y=>((WilsonMaxwellBlock.curl r (y,p.2):ℝ):ℂ)) from funext (fun y=>curl_covariant_one r (y,p.2)),
    norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
  rw [curl_covariant_one r p]
  ring

open WilsonFlatKineticElimination SU2FlatGaussianSchur SU2WilsonAveragedCartanJets

lemma integerQuadratic_eq_generated_cartan (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j (circleFamily n b 0) A=2*generatedQuadratic n j 4 (circleFamily n b 0) A := by
  let r : Link 4 n → ℝ := fun e=>(colorEquiv (A e)).1
  let z : Link 4 n → ℂ := fun e=>(colorEquiv (A e)).2
  have hA : A=fun e=>joinColor (r e) (z e) := by
    funext e
    rw [joinColor_eq]
    exact (vector_color_split (A e)).symm
  have hs : A=(fun e=>neutralVector (r e))+(fun e=>chargedVector (z e)) := by
    rw [hA]
    funext e
    exact joinColor_eq _ _
  rw [hs,generatedQuadratic_color_split (by norm_num) n j b]
  rw [generatedQuadratic_neutral (by norm_num) n j b hb,
    generatedQuadratic_charged (by norm_num) n j b hb]
  conv_lhs => rw [←hs,hA]
  change integerQuadratic j (fun e : Link 4 n=>cartanHom (b 0 e.2)) (fun e=>joinColor (r e) (z e))=_
  rw [integerQuadratic_cartan_color]
  have hc : ∀(_k : ℕ) (_μ : Fin 4),(1:Circle)^2=1 := by intros;simp
  have hn:=covariantQuadratic_eq_generatedPrecision n j (fun _ _=>1) hc (fun e=>(r e:ℂ))
  have hz:=covariantQuadratic_eq_generatedPrecision n j b hb z
  simp only [Circle.coe_one,one_pow] at hn
  rw [hn,hz]
  unfold Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.quadratic
  ring

lemma integerEnergyTerm_contDiffAt_ray {n : ℕ} (j : ℕ) (B : Field n)
    (A : WilsonKineticResponse.Tangent n) (p : Plaquette 4 n) :
    ContDiffAt ℝ 2 (fun t : ℝ=>integerEnergyTerm j (rotate B (t • A)) p) 0 := by
  have hU (e : Link 4 n) : ContDiff ℝ 2 (fun t : ℝ=>quaternion (rotate B (t • A) e)) := by
    simpa only [rotate_ray_eq_leftVariation] using contDiff_leftVariation B (fun e=>imaginary (A e)) e
  have hp:=(SU2WilsonAveragedHessian.contDiff_potential _
    (contDiff_holonomy_curve _ hU p)).contDiffAt (x:=0)
  have hr (b : Bool):=(integerRow_contDiffAt_ray j B A p b).of_le (show (2:WithTop ℕ∞)≤∞ by simp)
  unfold integerEnergyTerm
  exact (contDiffAt_const.mul hp).add (contDiffAt_const.mul
    (((hr false).norm_sq ℝ).add ((hr true).norm_sq ℝ)))

lemma integerEnergy_hessian_flat {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (A : WilsonKineticResponse.Tangent n) :
    HasDerivAt (deriv (fun t : ℝ=>∑p : Plaquette 4 n,integerEnergyTerm j (rotate B (t • A)) p))
      (integerQuadratic j B A) 0 := by
  exact SU2WilsonAveragedHessian.hasDerivAt_deriv_sum _ _
    (fun p=>((integerEnergyTerm_contDiffAt_ray j B A p).eventually (by norm_num)).mono
      (fun t ht=>ht.differentiableAt (by norm_num)))
    (fun p=>integerEnergyTerm_hessian_flat j B hB A p)

/-! ## The full flat locus and the signed kinetic completion -/

open SU2FlatGaugeTransport

lemma integerEnergy_ray_gauge (n j : ℕ) (g : Site 4 n → SU2) (B : Field n)
    (A : WilsonKineticResponse.Tangent n) (t : ℝ) :
    (∑p : Plaquette 4 n,integerEnergyTerm j (rotate (gaugeAct g B) (t • A)) p)=
      ∑p : Plaquette 4 n,integerEnergyTerm j (rotate B (t • fieldRotation n g A)) p := by
  simp_rw [rotate_ray_eq_leftVariation,←gauge_leftVariation,
    integerEnergyTerm_gauge]

lemma integerQuadratic_gauge (n j : ℕ) (g : Site 4 n → SU2) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j (gaugeAct g B) A=integerQuadratic j B (fieldRotation n g A) := by
  have hW : SU2WilsonAssembly.ScaleTwo.totalAction n (gaugeAct g B)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_gauge,hB]
  have he : (fun t : ℝ=>∑p : Plaquette 4 n,integerEnergyTerm j (rotate (gaugeAct g B) (t • A)) p)=
      (fun t : ℝ=>∑p : Plaquette 4 n,integerEnergyTerm j (rotate B (t • fieldRotation n g A)) p) :=
    funext (integerEnergy_ray_gauge n j g B A)
  rw [←(integerEnergy_hessian_flat j _ hW A).deriv,
    ←(integerEnergy_hessian_flat j B hB (fieldRotation n g A)).deriv,he]

/-- Every full real tangent at every flat background has exactly twice the attained generated Schur cost. All three color components and all finer eliminated directions are included. -/
theorem integerQuadratic_eq_generated {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j B A=2*generatedQuadratic n j 4 B A := by
  obtain ⟨g,θ,hθ,hg⟩:=SU2FlatGauge.exists_gauge_cartan_of_zero_action n B hB
  have hb0 : circleFamily n (circleRoots θ) 0=
      SU2WilsonAveragedSeams.constantField n (fun μ=>Circle.exp (θ μ)) := by
    funext e
    simp [circleFamily,circleRoots,SU2WilsonAveragedSeams.constantField]
  have hg' : gaugeAct g B=circleFamily n (circleRoots θ) 0 := hg.trans hb0.symm
  choose R hR using (fun e : Link 4 n=>(SU2WilsonAveragedHaarFrames.adjointEquiv ((g e.1)⁻¹)).surjective (A e))
  have heR : fieldRotation n g R=A := funext hR
  have hq:=integerQuadratic_eq_generated_cartan n j (circleRoots θ) (circleRoots_square θ) R
  rw [←hg',integerQuadratic_gauge n j g B hB R,
    generatedQuadratic_gauge (by norm_num) n j g B hB R,heR] at hq
  exact hq

/-- The actual ordered nonlinear integer-path energy has the complete generated flat Hessian at every depth. The factor two is the Wilson half-squared-row convention. -/
theorem integerEnergy_hessian_eq_generated {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (A : WilsonKineticResponse.Tangent n) :
    HasDerivAt (deriv (fun t : ℝ=>∑p : Plaquette 4 n,integerEnergyTerm j (rotate B (t • A)) p))
      (2*generatedQuadratic n j 4 B A) 0 := by
  simpa only [integerQuadratic_eq_generated j B hB A] using integerEnergy_hessian_flat j B hB A

/-- Adding the signed winding correction to the unchanged reference gives exactly the full generated flat Hessian. This completion is leading kinetic data, not a small remainder. -/
theorem energy_add_kineticHolonomy_hessian_flat {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (A : WilsonKineticResponse.Tangent n) :
    HasDerivAt (deriv (fun t : ℝ=>WilsonKineticReference.energy j univ (rotate B (t • A))+
      ∑p : Plaquette 4 n,kineticHolonomyTerm j (rotate B (t • A)) p))
      (2*generatedQuadratic n j 4 B A) 0 := by
  have he : (fun t : ℝ=>WilsonKineticReference.energy j univ (rotate B (t • A))+
      ∑p : Plaquette 4 n,kineticHolonomyTerm j (rotate B (t • A)) p)=
      (fun t : ℝ=>∑p : Plaquette 4 n,integerEnergyTerm j (rotate B (t • A)) p) := by
    funext t
    simp only [WilsonKineticReference.energy,←Finset.sum_add_distrib,
      energyTerm_add_kineticHolonomyTerm]
  rw [he]
  exact integerEnergy_hessian_eq_generated j B hB A

#print axioms generatedPrecision_eq_cleared_all
#print axioms covariantQuadratic_eq_generatedPrecision
#print axioms integerEnergy_hessian_eq_generated
#print axioms energy_add_kineticHolonomy_hessian_flat

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
