import Mettapedia.Analysis.DyadicRootAveraging
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianRemainder
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness

/-!
# Pole-cleared precision of the actual averaged Wilson Gaussian reference

The retained alias follows compatible principal square roots of the actual
covariant phases. Its normalized long-path filter `f` has squared magnitude
between `1/4` and `1` at every depth. The exact gradient relation is
`d_coarse = f * (2^J * d_fine)`. No lower bound is multiplied independently
through the scales.

Write `r` for the squared norm of the rescaled fine gradient, `c` for the
product of the four squared filters and `B` for the complete regular part
at kernel precision four. The actual diagonal parameter is `c*abs(f)^2/r+B`.
Clearing the apparent massless divisions gives

* `h_mu = c*abs(f_mu)^2+r*B_mu`, between `1/1024` and `33`;
* `a = (1-sum(abs(e_mu)^2*B_mu/h_mu))/c`, between `1/132` and `256`;
* `K = diagonal(r/h) - (d/h) a^(-1) (star(d)/h)`.

The last formula has no inverse of `r`. All constants precede volume,
positive finite depth and compatible unit Cartan roots. The module index
`j` counts `J=j+1` elimination steps. The filter statements also cover `J=0`.

The exact Fourier multiplier agrees with the full repeated Schur matrix
for nonresonant charged backgrounds and, separately, for the identity
background including its physical harmonic modes. The latter calculation
retains the existing auxiliary reference coordinate and proves that it does
not affect nontrivial characters. Other resonant backgrounds require a
separate operator identification; the parameter and denominator bounds
already include them.

These are real-momentum algebraic identities and uniform denominator bounds.
They do not prove a complex strip, spatial conditional covariance decay,
nonlinear Haar reserve, or weak-to-strong entrance. A selected principal
branch is not assumed globally continuous.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianPrecision
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open SU2WilsonAveragedGaussianRemainder SU2WilsonAveragedTemporal
open SU2WilsonAveragedStiffness SU2WilsonAveragedSchur SU2WilsonAveragedGaussian
open Mettapedia.Analysis
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

/-- The actual retained alias, selected at every intermediate volume. -/
def principalChar (n : ℕ) (u : ℕ → Fin 4 → ℂ) : (J : ℕ) →
    AddChar (Site 4 n) ℂ → AddChar (Site 4 (scaleIndex n J)) ℂ
  | 0,ψ=>ψ
  | J+1,ψ=>principalLift (fun μ=>(u (J+1) μ)^2) (principalChar n u J ψ)

lemma principalChar_restrict (n J : ℕ) (u : ℕ → Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    restrictChar (principalChar n u (J+1) ψ)=principalChar n u J ψ :=
  principalLift_restrict _ _

def principalPhase (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  (u J μ)^2*principalChar n u J ψ (step μ)

lemma principalPhase_norm (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ‖principalPhase n u J ψ μ‖=1 := by
  rw [principalPhase,norm_mul,norm_pow,hunit,AddChar.norm_apply,one_pow,one_mul]

lemma principalPhase_square (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    principalPhase n u (J+1) ψ μ^2=principalPhase n u J ψ μ := by
  have h:=finePhase_square n J u hu (principalChar n u (J+1) ψ) μ
  rw [principalChar_restrict] at h
  exact h.symm

lemma principalPhase_re (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : 0≤(principalPhase n u (J+1) ψ μ).re :=
  principalLift_re (fun ν=>(u (J+1) ν)^2) (principalChar n u J ψ) μ

def principalMean (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  DyadicRootAveraging.filter (fun k=>principalPhase n u k ψ μ) J

lemma principalMean_succ (n J : ℕ) (u : ℕ → Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    principalMean n u (J+1) ψ μ=principalMean n u J ψ μ*((1+principalPhase n u (J+1) ψ μ)/2) :=
  DyadicRootAveraging.filter_succ _ _

/-- Uniform filter bounds, with constants before volume and depth. -/
theorem principalMean_sq_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    1/4≤‖principalMean n u J ψ μ‖^2 ∧ ‖principalMean n u J ψ μ‖^2≤1 :=
  DyadicRootAveraging.filter_sq_bounds J _ (fun k=>principalPhase_norm n u hunit k ψ μ)
    (fun k=>principalPhase_square n u hu k ψ μ) (fun k=>principalPhase_re n u k ψ μ)

lemma principalMean_eq_cycleMean (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀J (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4),
      principalMean n u J ψ μ=cycleMean (2^J) (principalPhase n u J ψ μ) := by
  intro J
  induction J with
  | zero=>intro ψ μ;simp [principalMean,DyadicRootAveraging.filter_zero,cycleMean_one]
  | succ J ih=>
    intro ψ μ
    let : NeZero ((2:ℕ)^J):=⟨pow_ne_zero _ (by decide)⟩
    rw [principalMean_succ,ih,pow_succ' (2:ℕ) J,cycleMean_double,cycleMean_two,
      principalPhase_square n u hu J ψ μ]

def scaledGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  (2:ℂ)^J*modeGradient (fun ν=>(u J ν)^2) (principalChar n u J ψ) μ

/-- Exact gradient transport with the geometric scale factor retained. -/
theorem principalMean_gradient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    modeGradient (fun ν=>(u 0 ν)^2) ψ μ=principalMean n u J ψ μ*scaledGradient n u J ψ μ := by
  have h:=DyadicRootAveraging.filter_gradient J (fun k=>principalPhase n u k ψ μ)
    (fun k=>principalPhase_square n u hu k ψ μ)
  change (2:ℂ)^J*principalMean n u J ψ μ*
    modeGradient (fun ν=>(u J ν)^2) (principalChar n u J ψ) μ=modeGradient (fun ν=>(u 0 ν)^2) ψ μ at h
  rw [←h]
  unfold scaledGradient
  ring

def scaledLaplacian (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : ℝ:=
  ∑μ : Fin 4,‖scaledGradient n u J ψ μ‖^2

lemma scaledLaplacian_eq (n J : ℕ) (u : ℕ → Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    (scaledLaplacian n u J ψ:ℂ)=(4:ℂ)^J*
      modeLaplacian (fun ν=>(u J ν)^2) (principalChar n u J ψ) := by
  have hp : ((2:ℝ)^J)^2=(4:ℝ)^J := by rw [←pow_mul,Nat.mul_comm J 2,pow_mul];norm_num
  simp only [scaledLaplacian,scaledGradient,norm_mul,norm_pow,mul_pow]
  norm_num only [Complex.norm_ofNat,hp]
  rw [←mul_sum,modeLaplacian_eq_normSum]
  push_cast
  rfl

def cellFilter (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : ℝ:=
  ∏μ : Fin 4,‖principalMean n u J ψ μ‖^2

theorem cellFilter_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : 1/256≤cellFilter n u J ψ ∧ cellFilter n u J ψ≤1 := by
  have hμ:=principalMean_sq_bounds n u hunit hu J ψ
  constructor
  · have h:=prod_le_prod₀ (s:=(univ : Finset (Fin 4))) (fun _ _=>by norm_num : ∀i∈(univ : Finset (Fin 4)),(0:ℝ)≤1/4) (fun i _=>(hμ i).1)
    norm_num only [prod_const,card_univ,Fintype.card_fin] at h
    exact h
  · exact prod_le_one₀ (fun _ _=>sq_nonneg _) (fun i _=>(hμ i).2)

theorem scaledLaplacian_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    scaledLaplacian n u J ψ≤4*(modeLaplacian (fun ν=>(u 0 ν)^2) ψ).re := by
  have hμ:=principalMean_sq_bounds n u hunit hu J ψ
  have h:=sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>
    mul_le_mul_of_nonneg_right (hμ μ).1 (sq_nonneg ‖scaledGradient n u J ψ μ‖))
  have hg (μ : Fin 4) : ‖modeGradient (fun ν=>(u 0 ν)^2) ψ μ‖^2=
      ‖principalMean n u J ψ μ‖^2*‖scaledGradient n u J ψ μ‖^2 := by
    rw [principalMean_gradient n u hu J ψ μ,norm_mul,mul_pow]
  simp only [←hg,←mul_sum] at h
  rw [modeLaplacian_eq_normSum,Complex.ofReal_re]
  dsimp only [scaledLaplacian]
  linarith

theorem poleFlow_eq_longRaw (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ)
      (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4),
      poleFlow n u j D ψ μ=(1/16:ℂ)^(j+1)*
        longRawSymbol n u (j+1) (principalChar n u (j+1) ψ) μ*
          D (principalChar n u (j+1) ψ) μ*
            star (longRawSymbol n u (j+1) (principalChar n u (j+1) ψ) μ) := by
  intro j
  induction j with
  | zero=>intro D ψ μ;simp [poleFlow,poleStep_eq,longRawSymbol,principalChar]
  | succ j ih=>
    intro D ψ μ
    rw [poleFlow,ih,poleStep_eq]
    have hl : longRawSymbol n u (j+1+1) (principalChar n u (j+1+1) ψ) μ=
        longRawSymbol n u (j+1) (principalChar n u (j+1) ψ) μ*
          rawSymbol (fun ν=>(u (j+2) ν)^2) (principalChar n u (j+1+1) ψ) μ := by
      rw [longRawSymbol,principalChar_restrict]
    rw [hl,pow_succ (1/16:ℂ) (j+1),star_mul]
    simp only [principalChar]
    ring

/-- Exact principal-pole parameter, using the original long raw filter. -/
theorem barePole_eq_principal_filter (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    barePole n u j ψ μ=
      ((cellFilter n u (j+1) ψ*‖principalMean n u (j+1) ψ μ‖^2/
        scaledLaplacian n u (j+1) ψ:ℝ):ℂ) := by
  let J:=j+1
  let f:=fun ν=>principalMean n u J ψ ν
  let A:=∏ν : Fin 4,f ν
  let L:=modeLaplacian (fun ν=>(u J ν)^2) (principalChar n u J ψ)
  have hA : A*star A=(cellFilter n u J ψ:ℂ) := by
    dsimp only [A]
    rw [star_prod,←prod_mul_distrib]
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [←Complex.ofReal_prod]
    rfl
  have hμ : f μ*star (f μ)=((‖f μ‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hraw : longRawSymbol n u J (principalChar n u J ψ) μ=(2:ℂ)^J*A*f μ := by
    rw [longRawSymbol_eq_cycleMean n u hu J]
    change (2:ℂ)^J*(∏ν : Fin 4,cycleMean (2^J) (principalPhase n u J ψ ν))*cycleMean (2^J) (principalPhase n u J ψ μ)=_
    simp_rw [←principalMean_eq_cycleMean n u hu J]
    rfl
  have hc : (1/16:ℂ)^J*(2:ℂ)^J*(2:ℂ)^J=((4:ℂ)^J)⁻¹ := by
    calc
      _=((1/16:ℂ)*2*2)^J:=by simp only [mul_pow]
      _=((4:ℂ)^J)⁻¹:=by norm_num [←inv_pow]
  rw [barePole,poleFlow_eq_longRaw]
  change (1/16:ℂ)^J*longRawSymbol n u J (principalChar n u J ψ) μ*
    L⁻¹*star (longRawSymbol n u J (principalChar n u J ψ) μ)=_
  rw [hraw]
  simp only [star_mul,star_pow,star_ofNat]
  calc
    _=((1/16:ℂ)^J*(2:ℂ)^J*(2:ℂ)^J)*(A*star A)*(f μ*star (f μ))*L⁻¹:=by ring
    _=_:=by
      rw [hc,hA,hμ]
      rw [Complex.ofReal_div,Complex.ofReal_mul,scaledLaplacian_eq n J u ψ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      dsimp only [J,f,L]
      ring

theorem coarseLaplacian_le_sixteen (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) : (modeLaplacian (fun ν=>(u 0 ν)^2) ψ).re≤16 := by
  have hn (μ : Fin 4) : ‖modeGradient (fun ν=>(u 0 ν)^2) ψ μ‖≤2 := by
    unfold modeGradient
    calc
      _≤‖(u 0 μ)^2*ψ (step μ)‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _=2:=by rw [norm_mul,norm_pow,hunit,AddChar.norm_apply,norm_one];norm_num
  rw [modeLaplacian_eq_normSum,Complex.ofReal_re]
  calc
    _≤∑_ : Fin 4,(4:ℝ):=sum_le_sum (fun μ _=>by nlinarith [hn μ,norm_nonneg (modeGradient (fun ν=>(u 0 ν)^2) ψ μ)])
    _=16:=by norm_num

theorem scaledLaplacian_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : 0≤scaledLaplacian n u J ψ ∧ scaledLaplacian n u J ψ≤64 := by
  refine ⟨sum_nonneg (fun _ _=>sq_nonneg _),?_⟩
  exact (scaledLaplacian_le n u hunit hu J ψ).trans
    (by nlinarith [coarseLaplacian_le_sixteen n u hunit ψ])

lemma scaledGradient_norm_le_eight (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖scaledGradient n u J ψ μ‖≤8 := by
  have hh:=single_le_sum (fun ν (_ : ν∈(univ : Finset (Fin 4)))=>sq_nonneg ‖scaledGradient n u J ψ ν‖) (mem_univ μ)
  have hb:=(scaledLaplacian_bounds n u hunit hu J ψ).2
  change _≤scaledLaplacian n u J ψ at hh
  nlinarith [norm_nonneg (scaledGradient n u J ψ μ)]

def regularPart (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℝ:=
  (fullRemainder n 4 u j ψ μ).re

theorem regularPart_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    1/4≤regularPart n u j ψ μ ∧ regularPart n u j ψ μ≤1/2 := by
  have h:=fullRemainder_alpha_four n u hunit hu j ψ μ
  norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] at h
  exact ⟨h.1.1,h.2.1⟩

lemma fullRemainder_eq_real (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    fullRemainder n 4 u j ψ μ=(regularPart n u j ψ μ:ℂ) := by
  have h:=fullRemainder_alpha_four n u hunit hu j ψ μ
  have hlo : ((1/4:ℝ):ℂ)≤fullRemainder n 4 u j ψ μ := by
    convert h.1 using 1
    all_goals norm_num
  exact Complex.eq_re_of_ofReal_le hlo

def clearedDiagonal (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℝ:=
  cellFilter n u (j+1) ψ*‖principalMean n u (j+1) ψ μ‖^2+
    scaledLaplacian n u (j+1) ψ*regularPart n u j ψ μ

/-- Uniform nonvanishing of the normalized diagonal denominators. -/
theorem clearedDiagonal_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    1/1024≤clearedDiagonal n u j ψ μ ∧ clearedDiagonal n u j ψ μ≤33 := by
  have hc:=cellFilter_bounds n u hunit hu (j+1) ψ
  have hf:=principalMean_sq_bounds n u hunit hu (j+1) ψ μ
  have hr:=scaledLaplacian_bounds n u hunit hu (j+1) ψ
  have hb:=regularPart_bounds n u hunit hu j ψ μ
  have hc0 : 0≤cellFilter n u (j+1) ψ:=le_trans (by norm_num) hc.1
  have hb0 : 0≤regularPart n u j ψ μ:=le_trans (by norm_num) hb.1
  have hp0:=mul_nonneg hr.1 hb0
  have hp1:=mul_le_mul hc.2 hf.2 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hp2:=mul_le_mul hr.2 hb.2 hb0 (by norm_num : (0:ℝ)≤64)
  have hlow:=mul_le_mul hc.1 hf.1 (by norm_num : (0:ℝ)≤1/4) hc0
  dsimp only [clearedDiagonal]
  constructor <;> nlinarith

def clearedGaugeFactor (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) : ℝ:=
  (1-∑μ : Fin 4,‖scaledGradient n u (j+1) ψ μ‖^2*regularPart n u j ψ μ/clearedDiagonal n u j ψ μ)/
    cellFilter n u (j+1) ψ

theorem clearGaugeSum {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] (c r : 𝕜) (E F B : ι → 𝕜)
    (hc : c≠0) (hh : ∀i,c*F i+r*B i≠0) (hr : r=∑i,E i) :
    r*((1-∑i,E i*B i/(c*F i+r*B i))/c)=∑i,E i*F i/(c*F i+r*B i) := by
  have hterm (i : ι) : E i*F i/(c*F i+r*B i)=
      (E i-r*(E i*B i/(c*F i+r*B i)))/c := by
    apply (eq_div_iff hc).mpr
    simp only [div_eq_mul_inv]
    linear_combination (E i)*(mul_inv_cancel₀ (hh i))
  simp_rw [hterm]
  rw [←sum_div,sum_sub_distrib,←mul_sum,←hr]
  ring

theorem clearedGaugeFactor_identity (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    scaledLaplacian n u (j+1) ψ*clearedGaugeFactor n u j ψ=
      ∑μ : Fin 4,‖scaledGradient n u (j+1) ψ μ‖^2*‖principalMean n u (j+1) ψ μ‖^2/
        clearedDiagonal n u j ψ μ := by
  have hc : cellFilter n u (j+1) ψ≠0:=ne_of_gt (lt_of_lt_of_le (by norm_num) (cellFilter_bounds n u hunit hu (j+1) ψ).1)
  have hh (μ : Fin 4) : clearedDiagonal n u j ψ μ≠0:=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (clearedDiagonal_bounds n u hunit hu j ψ μ).1)
  exact clearGaugeSum _ _ (fun μ=>‖scaledGradient n u (j+1) ψ μ‖^2)
    (fun μ=>‖principalMean n u (j+1) ψ μ‖^2) (regularPart n u j ψ) hc hh rfl

/-- Uniform nonvanishing of the remaining scalar gauge denominator. -/
theorem clearedGaugeFactor_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    1/132≤clearedGaugeFactor n u j ψ ∧ clearedGaugeFactor n u j ψ≤256 := by
  let c:=cellFilter n u (j+1) ψ
  let r:=scaledLaplacian n u (j+1) ψ
  let E:=fun μ=>‖scaledGradient n u (j+1) ψ μ‖^2
  let F:=fun μ=>‖principalMean n u (j+1) ψ μ‖^2
  let B:=regularPart n u j ψ
  let h:=clearedDiagonal n u j ψ
  have hc:=cellFilter_bounds n u hunit hu (j+1) ψ
  have hcpos : 0<c:=lt_of_lt_of_le (by norm_num) hc.1
  have hh (μ : Fin 4) : 0<h μ:=lt_of_lt_of_le (by norm_num) (clearedDiagonal_bounds n u hunit hu j ψ μ).1
  have hE (μ : Fin 4) : 0≤E μ:=sq_nonneg _
  have hB (μ : Fin 4) : 0≤B μ:=le_trans (by norm_num) (regularPart_bounds n u hunit hu j ψ μ).1
  have hsum : 0≤∑μ : Fin 4,E μ*B μ/h μ:=sum_nonneg (fun μ _=>div_nonneg (mul_nonneg (hE μ) (hB μ)) (hh μ).le)
  constructor
  · by_cases hr : r=0
    · have he (μ : Fin 4) : E μ=0 := by
        have h:=single_le_sum (fun ν (_ : ν∈(univ : Finset (Fin 4)))=>hE ν) (mem_univ μ)
        change E μ≤r at h
        rw [hr] at h
        exact le_antisymm h (hE μ)
      change 1/132≤(1-∑μ : Fin 4,E μ*B μ/h μ)/c
      simp only [he,zero_mul,zero_div,sum_const_zero,sub_zero]
      apply (le_div_iff₀ hcpos).mpr
      have hc1 : c≤1:=hc.2
      nlinarith [hc1]
    · have hrpos : 0<r:=lt_of_le_of_ne (scaledLaplacian_bounds n u hunit hu (j+1) ψ).1 (Ne.symm hr)
      have hpoint (μ : Fin 4) : E μ/132≤E μ*F μ/h μ := by
        have hf:=principalMean_sq_bounds n u hunit hu (j+1) ψ μ
        have hhup: h μ≤33:=(clearedDiagonal_bounds n u hunit hu j ψ μ).2
        have hfdiv : 1/132≤F μ/h μ := by
          apply (le_div_iff₀ (hh μ)).mpr
          have hf0 : 1/4≤F μ:=hf.1
          nlinarith [hf0]
        have h:=mul_le_mul_of_nonneg_left hfdiv (hE μ)
        simpa only [div_eq_mul_inv,one_div,mul_one,one_mul,mul_assoc] using h
      have hs:=sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>hpoint μ)
      rw [←sum_div] at hs
      change r/132≤∑μ : Fin 4,E μ*F μ/h μ at hs
      rw [←clearedGaugeFactor_identity n u hunit hu j ψ] at hs
      change r/132≤r*clearedGaugeFactor n u j ψ at hs
      nlinarith
  · change (1-∑μ : Fin 4,E μ*B μ/h μ)/c≤256
    apply (div_le_iff₀ hcpos).mpr
    have hc0 : 1/256≤c:=hc.1
    nlinarith [hc0]

theorem diagonalFlow_eq_principal_fraction (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ=
      ((cellFilter n u (j+1) ψ*‖principalMean n u (j+1) ψ μ‖^2/
        scaledLaplacian n u (j+1) ψ+regularPart n u j ψ μ:ℝ):ℂ) := by
  rw [diagonalFlow_bare_pole_decomposition n 4 u hunit hu j]
  simp only [Pi.add_apply,barePole_eq_principal_filter n u hu j ψ μ,
    fullRemainder_eq_real n u hunit hu j ψ μ,Complex.ofReal_add]

lemma coarseLaplacian_le_scaled (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    (modeLaplacian (fun ν=>(u 0 ν)^2) ψ).re≤scaledLaplacian n u J ψ := by
  rw [modeLaplacian_eq_normSum,Complex.ofReal_re]
  apply sum_le_sum
  intro μ _
  rw [principalMean_gradient n u hu J ψ μ,norm_mul,mul_pow]
  have h:=mul_le_mul_of_nonneg_right (principalMean_sq_bounds n u hunit hu J ψ μ).2
    (sq_nonneg ‖scaledGradient n u J ψ μ‖)
  simpa only [one_mul] using h

lemma scaledLaplacian_pos (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ≠0) :
    0<scaledLaplacian n u J ψ :=
  lt_of_lt_of_le (modeLaplacian_pos _ ψ hd).1 (coarseLaplacian_le_scaled n u hunit hu J ψ)

theorem diagonalFlow_inverse_fraction (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ≠0) (μ : Fin 4) :
    (diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ)⁻¹=
      (scaledLaplacian n u (j+1) ψ:ℂ)/(clearedDiagonal n u j ψ μ:ℂ) := by
  have hr:=scaledLaplacian_pos n u hunit hu (j+1) ψ hd
  have he : cellFilter n u (j+1) ψ*‖principalMean n u (j+1) ψ μ‖^2/scaledLaplacian n u (j+1) ψ+
      regularPart n u j ψ μ=clearedDiagonal n u j ψ μ/scaledLaplacian n u (j+1) ψ := by
    unfold clearedDiagonal
    field_simp [hr.ne']
  rw [diagonalFlow_eq_principal_fraction n u hunit hu j ψ μ,he,Complex.ofReal_div,inv_div]

theorem precision_gauge_sum (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    (∑μ : Fin 4,star (modeGradient (fun ν=>(u 0 ν)^2) ψ μ)*
        (clearedDiagonal n u j ψ μ:ℂ)⁻¹*modeGradient (fun ν=>(u 0 ν)^2) ψ μ)=
      ((scaledLaplacian n u (j+1) ψ*clearedGaugeFactor n u j ψ:ℝ):ℂ) := by
  have hg (μ : Fin 4) : ‖scaledGradient n u (j+1) ψ μ‖^2*‖principalMean n u (j+1) ψ μ‖^2=
      ‖modeGradient (fun ν=>(u 0 ν)^2) ψ μ‖^2 := by
    rw [principalMean_gradient n u hu (j+1) ψ μ,norm_mul,mul_pow]
    ring
  have hr:=clearedGaugeFactor_identity n u hunit hu j ψ
  simp_rw [hg] at hr
  rw [hr,Complex.ofReal_sum]
  apply sum_congr rfl
  intro μ _
  rw [Complex.ofReal_div,div_eq_mul_inv]
  calc
    _=(star (modeGradient (fun ν=>(u 0 ν)^2) ψ μ)*modeGradient (fun ν=>(u 0 ν)^2) ψ μ)*
        (clearedDiagonal n u j ψ μ:ℂ)⁻¹:=by ring
    _=_:=by rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

theorem precision_weighted_gauge_sum (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ≠0) :
    (∑μ : Fin 4,star (modeGradient (fun ν=>(u 0 ν)^2) ψ μ)*
        (diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ)⁻¹*
          modeGradient (fun ν=>(u 0 ν)^2) ψ μ)=
      (scaledLaplacian n u (j+1) ψ:ℂ)^2*(clearedGaugeFactor n u j ψ:ℂ) := by
  simp_rw [diagonalFlow_inverse_fraction n u hunit hu j ψ hd]
  calc
    _=(scaledLaplacian n u (j+1) ψ:ℂ)*
        ∑μ : Fin 4,star (modeGradient (fun ν=>(u 0 ν)^2) ψ μ)*
          (clearedDiagonal n u j ψ μ:ℂ)⁻¹*modeGradient (fun ν=>(u 0 ν)^2) ψ μ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro μ _
      ring
    _=_:=by rw [precision_gauge_sum n u hunit hu j ψ];push_cast;ring

def clearedPrecision (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ:=
  Matrix.diagonal (fun μ=>(scaledLaplacian n u (j+1) ψ:ℂ)/(clearedDiagonal n u j ψ μ:ℂ))-
    Matrix.of (fun μ ν=>(modeGradient (fun κ=>(u 0 κ)^2) ψ μ/(clearedDiagonal n u j ψ μ:ℂ))*
      (clearedGaugeFactor n u j ψ:ℂ)⁻¹*
        (star (modeGradient (fun κ=>(u 0 κ)^2) ψ ν)/(clearedDiagonal n u j ψ ν:ℂ)))

/-- The physical projection has no division by the massless scalar `r`. -/
theorem precisionFamily_eq_cleared (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ≠0) :
    precisionFamily (fun ν=>(u 0 ν)^2)
      (diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2))) ψ=
        clearedPrecision n u j ψ := by
  have hr : (scaledLaplacian n u (j+1) ψ:ℂ)≠0:=
    Complex.ofReal_ne_zero.mpr (scaledLaplacian_pos n u hunit hu (j+1) ψ hd).ne'
  have hcancel : (scaledLaplacian n u (j+1) ψ:ℂ)*(scaledLaplacian n u (j+1) ψ:ℂ)*
      (((scaledLaplacian n u (j+1) ψ:ℂ)^2*(clearedGaugeFactor n u j ψ:ℂ))⁻¹)=
      (clearedGaugeFactor n u j ψ:ℂ)⁻¹ := by
    calc
      _=((scaledLaplacian n u (j+1) ψ:ℂ)^2*((scaledLaplacian n u (j+1) ψ:ℂ)^2)⁻¹)*
          (clearedGaugeFactor n u j ψ:ℂ)⁻¹:=by rw [mul_inv_rev];ring
      _=_:=by rw [mul_inv_cancel₀ (pow_ne_zero 2 hr),one_mul]
  unfold precisionFamily modePrecision
  rw [precision_weighted_gauge_sum n u hunit hu j ψ hd]
  simp_rw [diagonalFlow_inverse_fraction n u hunit hu j ψ hd]
  ext μ ν
  simp only [Matrix.sub_apply,Matrix.of_apply,clearedPrecision]
  refine congrArg₂ (fun x y : ℂ => x - y) rfl ?_
  calc
    _=(modeGradient (fun κ=>(u 0 κ)^2) ψ μ/(clearedDiagonal n u j ψ μ:ℂ))*
        ((scaledLaplacian n u (j+1) ψ:ℂ)*(scaledLaplacian n u (j+1) ψ:ℂ)*
          (((scaledLaplacian n u (j+1) ψ:ℂ)^2*(clearedGaugeFactor n u j ψ:ℂ))⁻¹))*
        (star (modeGradient (fun κ=>(u 0 κ)^2) ψ ν)/(clearedDiagonal n u j ψ ν:ℂ)):=by ring
    _=_:=by rw [hcancel]

theorem clearedPrecision_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ=0) :
    clearedPrecision n u j ψ=0 := by
  have hl : modeLaplacian (fun ν=>(u 0 ν)^2) ψ=0 := by
    simp only [modeLaplacian,hd,Pi.zero_apply,star_zero,mul_zero,sum_const_zero]
  have hr:=scaledLaplacian_le n u hunit hu (j+1) ψ
  rw [hl,Complex.zero_re,mul_zero] at hr
  have hr0 : scaledLaplacian n u (j+1) ψ=0:=
    le_antisymm hr (scaledLaplacian_bounds n u hunit hu (j+1) ψ).1
  ext μ ν
  simp only [clearedPrecision,hr0,Complex.ofReal_zero,zero_div,hd,Pi.zero_apply,star_zero,
    zero_mul,mul_zero,Matrix.sub_apply,Matrix.diagonal_zero,Matrix.zero_apply,Matrix.of_apply,sub_zero]

theorem generatedPrecision_parametric_multiplier (n : ℕ) {α : ℝ} (hα : 0<α)
    (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(u 0 μ)^2) ψ≠0) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0<D χ μ) →
      (historyPrecision n j α u (multiplier (scaleIndex n (j+1)) (precisionFamily (fun μ=>(u (j+1) μ)^2) D))).PosDef →
      generatedPrecision n α u j (multiplier (scaleIndex n (j+1)) (precisionFamily (fun μ=>(u (j+1) μ)^2) D))=
        multiplier n (precisionFamily (fun μ=>(u 0 μ)^2) (diagonalFlow n α u j D)) := by
  have hζ (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1:=by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro D hD hH
    rw [historyPrecision_zero] at hH
    erw [generatedPrecision,eliminatedPrecision_eq_multiplier n α _ _ hH]
    refine congrArg (multiplier n) ?_
    funext ψ
    rw [generated_precisionFamily hα _ (hζ 1) D hD ψ
      (all_coarse_gradient_nonzero n u hu h0 0 ψ),chargedPhase_compat u hu 0]
    rfl
  | succ j ih=>
    intro D hD hH
    let A:=multiplier (scaleIndex n (j+2)) (precisionFamily (fun μ=>(u (j+2) μ)^2) D)
    let Dnext:=propagatorStep α (fun μ=>(u (j+2) μ)^2) D
    have hDnext : ∀χ μ,0<Dnext χ μ:=propagatorStep_pos hα _ D hD
    have hGen : generatedSymbol α (fun μ=>(u (j+2) μ)^2)
        (precisionFamily (fun μ=>(u (j+2) μ)^2) D)=
        precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext := by
      funext ψ
      rw [generated_precisionFamily hα _ (hζ (j+2)) D hD ψ
        (all_coarse_gradient_nonzero n u hu h0 (j+1) ψ),chargedPhase_compat u hu (j+1)]
    have hC:=SU2WilsonAveragedSchur.conditionalPrecision_posDef n j α u A hH
    have he:=eliminatedPrecision_eq_multiplier (scaleIndex n (j+1)) α _ _ hC
    rw [hGen] at he
    change eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A=
      multiplier (scaleIndex n (j+1)) (precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext) at he
    have hh:=historyPrecision_eliminated_posDef n j α u A hH
    rw [he] at hh
    change generatedPrecision n α u j (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)=_
    rw [he]
    exact ih Dnext hDnext hh

/-- Actual repeated Schur elimination at a nonresonant Cartan background. -/
theorem generatedPrecision_eq_cleared (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0) (j : ℕ) :
    generatedPrecision n 4 (fun k μ=>(b k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2))=
        multiplier n (clearedPrecision n (fun k μ=>(b k μ:ℂ)) j) := by
  let u:=fun k μ=>(b k μ:ℂ)
  have hunit (k : ℕ) (μ : Fin 4) : ‖u k μ‖=1:=(b k μ).norm_coe
  have hu (k : ℕ) (μ : Fin 4) : (u (k+1) μ)^2=u k μ:=by
    dsimp only [u]
    exact_mod_cast hb k μ
  have hf:=finer_gradient_nonzero n u hu h0 (j+1)
  let D:=barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)
  have hD : ∀χ μ,0<D χ μ:=barePropagator_pos _ hf
  have hK : multiplier (scaleIndex n (j+1)) (precisionFamily (fun μ=>(u (j+1) μ)^2) D)=
      maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2) := by
    rw [precisionFamily_bare _ hf]
    exact (maxwellPrecision_eq_multiplier _ _).symm
  have hH : (historyPrecision n j 4 u
      (multiplier (scaleIndex n (j+1)) (precisionFamily (fun μ=>(u (j+1) μ)^2) D))).PosDef := by
    rw [hK,←gramMatrix_eq_historyPrecision (by norm_num : (0:ℝ)≤4)]
    exact gramMatrix_posDef (by norm_num : (0:ℝ)<4) n j b hb
  have ht:=generatedPrecision_parametric_multiplier n (by norm_num : (0:ℝ)<4) u hunit hu h0 j D hD hH
  rw [hK] at ht
  refine ht.trans ?_
  refine congrArg (multiplier n) ?_
  funext ψ
  exact precisionFamily_eq_cleared n u hunit hu j ψ (h0 ψ)

private lemma step_congr_nontrivial {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (D E : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hDE : ∀χ : AddChar (Site 4 (doubleIndex n)) ℂ,χ≠1 →∀μ,D χ μ=E χ μ)
    (ψ : AddChar (Site 4 n) ℂ) (hψ : ψ≠1) (μ : Fin 4) :
    propagatorStep α ζ D ψ μ=propagatorStep α ζ E ψ μ := by
  unfold propagatorStep
  refine congrArg (fun z : ℂ => (α:ℂ)⁻¹ + (1/16:ℂ)*z) ?_
  apply sum_congr rfl
  intro χ _
  have hc : χ.val≠1 := by
    intro he
    apply hψ
    rw [←χ.property,he,restrictChar_one]
  rw [hDE χ.val hc μ]

theorem diagonalFlow_congr_nontrivial (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,χ≠1 →∀μ,D χ μ=E χ μ) →
      ∀ψ : AddChar (Site 4 n) ℂ,ψ≠1 →∀μ,diagonalFlow n α u j D ψ μ=diagonalFlow n α u j E ψ μ := by
  intro j
  induction j with
  | zero=>intro D E hDE ψ hψ μ;exact step_congr_nontrivial α _ D E hDE ψ hψ μ
  | succ j ih=>intro D E hDE;exact ih _ _ (fun ψ hψ μ=>step_congr_nontrivial α _ D E hDE ψ hψ μ)

theorem diagonalFlow_referenceBare (n j : ℕ) (α : ℝ) (ψ : AddChar (Site 4 n) ℂ)
    (hψ : ψ≠1) (μ : Fin 4) :
    diagonalFlow n α (fun _ _=>1) j referenceBarePropagator ψ μ=
      diagonalFlow n α (fun _ _=>1) j (barePropagator (fun _=>1)) ψ μ := by
  apply diagonalFlow_congr_nontrivial n α (fun _ _=>1) j _ _ _ ψ hψ μ
  intro χ hχ ν
  simp only [referenceBarePropagator,ite_eq_right hχ,barePropagator]

private theorem generatedPrecision_reference_multiplier (n : ℕ) {α : ℝ} (hα : 0<α) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0<D χ μ) →
      (historyPrecision n j α (fun _ _=>1) (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D))).PosDef →
      generatedPrecision n α (fun _ _=>1) j (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D))=
        multiplier n (referencePrecisionFamily (diagonalFlow n α (fun _ _=>1) j D)) := by
  intro j
  induction j with
  | zero=>
    intro D hD hH
    simp only [historyPrecision_zero,one_pow] at hH
    rw [generatedPrecision]
    simp only [one_pow]
    erw [eliminatedPrecision_eq_multiplier n α (fun _=>1) _ hH]
    rw [generated_referencePrecisionFamily hα D hD]
    simp only [diagonalFlow,one_pow]
  | succ j ih=>
    intro D hD hH
    let A:=multiplier (scaleIndex n (j+2)) (referencePrecisionFamily D)
    let Dnext:=propagatorStep α (fun _=>1) D
    have hDnext : ∀χ μ,0<Dnext χ μ:=propagatorStep_pos hα _ D hD
    have hC : (conditionalPrecision (scaleIndex n (j+1)) α (fun _=>1) A).PosDef := by
      simpa only [one_pow] using SU2WilsonAveragedSchur.conditionalPrecision_posDef n j α (fun _ _=>1) A hH
    have he:=eliminatedPrecision_eq_multiplier (scaleIndex n (j+1)) α (fun _=>1) _ hC
    rw [generated_referencePrecisionFamily hα D hD] at he
    change eliminatedPrecision (scaleIndex n (j+1)) α (fun _=>1) A=
      multiplier (scaleIndex n (j+1)) (referencePrecisionFamily Dnext) at he
    have hh:=historyPrecision_eliminated_posDef n j α (fun _ _=>1) A hH
    simp only [one_pow] at hh
    rw [he] at hh
    rw [generatedPrecision]
    simp only [one_pow]
    erw [he]
    simpa only [diagonalFlow,one_pow] using ih Dnext hDnext hh

/-- Actual identity-background elimination, including the harmonic zero symbol. -/
theorem generatedPrecision_identity_eq_cleared (n j : ℕ) :
    generatedPrecision n 4 (fun _ _=>1) j (maxwellPrecision (scaleIndex n (j+1)) (fun _=>1))=
      multiplier n (clearedPrecision n (fun _ _=>1) j) := by
  let u : ℕ → Fin 4 → ℂ:=fun _ _=>1
  have hunit : ∀k μ,‖u k μ‖=1:=fun _ _=>norm_one
  have hu : ∀k μ,(u (k+1) μ)^2=u k μ:=by intro k μ;norm_num [u]
  let D:=referenceBarePropagator (n:=scaleIndex n (j+1))
  have hD : ∀χ μ,0<D χ μ:=referenceBarePropagator_pos
  have hK : multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D)=
      maxwellPrecision (scaleIndex n (j+1)) (fun _=>1) := by
    rw [referencePrecisionFamily_bare]
    exact (maxwellPrecision_eq_multiplier _ _).symm
  have hH : (historyPrecision n j 4 u (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D))).PosDef := by
    rw [hK]
    have he:=gramMatrix_eq_historyPrecision (by norm_num : (0:ℝ)≤4) n j u
    simp only [u,one_pow] at he
    rw [←he]
    exact gramMatrix_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _=>1) (fun _ _=>by simp)
  have ht:=generatedPrecision_reference_multiplier n (by norm_num : (0:ℝ)<4) j D hD hH
  rw [hK] at ht
  refine ht.trans ?_
  refine congrArg (multiplier n) ?_
  funext ψ
  by_cases hψ : ψ=1
  · subst ψ
    rw [referencePrecisionFamily,ite_eq_left rfl]
    exact (clearedPrecision_zero n u hunit hu j 1 (by ext μ;simp [u,modeGradient])).symm
  · rw [referencePrecisionFamily,ite_eq_right hψ]
    have hDE : diagonalFlow n 4 u j D ψ=
        diagonalFlow n 4 u j (barePropagator (fun _=>1)) ψ := by
      funext μ
      exact diagonalFlow_referenceBare n j 4 ψ hψ μ
    have he : precisionFamily (fun _=>1) (diagonalFlow n 4 u j D) ψ=
        precisionFamily (fun _=>1) (diagonalFlow n 4 u j (barePropagator (fun _=>1))) ψ := by
      exact congrArg (fun v : Fin 4 → ℂ=>modePrecision (modeGradient (fun _=>1) ψ) (fun μ=>(v μ)⁻¹)) hDE
    rw [he]
    simpa only [u,one_pow] using precisionFamily_eq_cleared n u hunit hu j ψ
      (by simpa only [u,one_pow] using modeGradient_one_nonzero ψ hψ)

#print axioms principalMean_sq_bounds
#print axioms principalMean_gradient
#print axioms clearedDiagonal_bounds
#print axioms clearedGaugeFactor_bounds
#print axioms precisionFamily_eq_cleared
#print axioms generatedPrecision_eq_cleared
#print axioms generatedPrecision_identity_eq_cleared

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianPrecision
