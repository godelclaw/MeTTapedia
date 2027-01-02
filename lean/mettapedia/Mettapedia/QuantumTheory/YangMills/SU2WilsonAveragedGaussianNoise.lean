import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPropagatorChain
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights
/-!
# Exact accumulated Gaussian noise of the averaged Wilson block

The actual raw-average diagonal propagator recursion splits exactly into
transported fine data and added kernel noise. On compatible unit background
phases, the added part has the affine Fourier profile
`(A_J + B_J * cos(k_mu))/alpha`. Its coefficients are explicit at every
finite depth, with decay rates one quarter and one sixteenth.

For every positive alpha, every positive depth, every volume and every unit
background phase, this profile lies between `1/alpha` and `4/(3*alpha)`.
Its exact spatial kernel has range one in the existing torus pseudometric.
For every nonnegative eta its exponentially weighted row norm is at most
`4*exp(eta)/(3*alpha)`, with constants preceding volume and depth.

The transported fine Maxwell data are bounded by the coarse massless
propagator. At nonzero covariant modes, the complete actual parameter lies
between `1/alpha` and `4/(3*alpha) + 1/lambda_coarse`, with no loss in depth.
The complete coarse scalar gauge factor has the corresponding cubic bounds.
Algebraic inverse zero is used only as a bare zero-mode convention; the
physical harmonic reference remains the separate exact calculation.

These are diagonal propagator and per-mode scalar factor bounds. They do
not order products over twisted characters, bound the full conditional
covariance, or control nonlinear finite-temperature relative Haar entropy.
The complex Gaussian covariance convention remains the one in
`SU2WilsonAveragedPropagatorChain`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianNoise
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain

lemma cellMean_character_product {n : ℕ} (ζ : Fin 4 → ℂ)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) :
    cellMean ζ (fun δ=>χ (offset n δ))=(1/16:ℂ)*∏μ : Fin 4,(1+ζ μ*χ (step μ)) := by
  unfold cellMean
  have he (δ : Corner) : MaxwellAveragedBackground.cellPhase ζ δ*χ (offset n δ)=
      ∏μ : Fin 4,(ζ μ*χ (step μ))^((δ μ).val) := by
    rw [MaxwellAveragedBackground.cellPhase,char_offset,←prod_mul_distrib]
    apply prod_congr rfl
    intro μ _
    exact (mul_pow _ _ _).symm
  simp_rw [he]
  congr 1
  have h:=Fintype.prod_sum (fun (μ : Fin 4) (b : Fin 2)=>(ζ μ*χ (step μ))^(b.val))
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one] at h
  exact h.symm

lemma rawSymbol_character_product {n : ℕ} (ζ : Fin 4 → ℂ)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    rawSymbol ζ χ μ=(1/16:ℂ)*(∏ν : Fin 4,(1+ζ ν*χ (step ν)))*(1+ζ μ*χ (step μ)) := by
  rw [rawSymbol,cellMean_character_product]

def aliasPhase (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  ζ μ*aliasBasePhase n p μ

lemma aliasPhase_step (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) :
    ζ μ*momentumChar (doubleIndex n) (aliasMomentum n p ε) (step μ)=
      aliasPhase n p ζ μ*(-1:ℂ)^((ε μ).val) := by
  rw [aliasMomentum_step]
  simp only [aliasPhase,aliasBasePhase,mul_assoc]

lemma aliasPhase_square (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (μ : Fin 4) :
    (aliasPhase n p ζ μ)^2=(ζ μ)^2*momentumChar n p (step μ) := by
  have h:=restrictChar_step (momentumChar (doubleIndex n) (aliasMomentum n p 0)) μ
  rw [aliasMomentum_restrict] at h
  have he:=aliasPhase_step n p ζ 0 μ
  simp only [Pi.zero_apply,Fin.val_zero,pow_zero,mul_one] at he
  rw [←he,mul_pow,←h]

lemma aliasPhase_norm (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (μ : Fin 4) : ‖aliasPhase n p ζ μ‖=1 := by
  simp only [aliasPhase,norm_mul,hζ,aliasBasePhase,Circle.norm_coe,one_mul]

/-- Algebraic cosine, equal to the real part on complex scalars. -/
def phaseCos (z : ℂ) : ℂ:=(z+star z)/2

lemma phaseCos_eq_re (z : ℂ) : phaseCos z=(z.re:ℂ) := by
  apply Complex.ext <;> simp [phaseCos]

lemma phaseCos_double {z : ℂ} (hz : star z*z=1) :
    (z+star z)^2=2+2*phaseCos (z^2) := by
  unfold phaseCos
  rw [star_pow]
  linear_combination (2:ℂ)*hz

lemma binary_sum_product (g : Fin 4 → Fin 2 → ℂ) (h : Fin 2 → ℂ) (μ : Fin 4) :
    (∑ε : Corner,(∏ν : Fin 4,g ν (ε ν))*h (ε μ))=
      (∏ν ∈ univ.erase μ,∑b : Fin 2,g ν b)*(∑b : Fin 2,g μ b*h b) := by
  have he (ε : Corner) : (∏ν : Fin 4,g ν (ε ν))*h (ε μ)=
      ∏ν : Fin 4,g ν (ε ν)*(if ν=μ then h (ε ν) else 1) := by
    rw [prod_mul_distrib]
    congr 1
    simp only [Finset.prod_ite_eq',mem_univ,ite_true]
  simp_rw [he]
  rw [←Fintype.prod_sum (fun (ν : Fin 4) (b : Fin 2)=>g ν b*(if ν=μ then h b else 1))]
  rw [←prod_erase_mul _ _ (mem_univ μ)]
  simp only [ite_true]
  congr 1
  apply prod_congr rfl
  intro ν hν
  have hn : ν≠μ:=(mem_erase.mp hν).1
  simp only [hn,ite_false,mul_one]


def binaryPhase (z : ℂ) (b : Fin 2) : ℂ:=z*(-1:ℂ)^(b.val)

def binaryWeight (z : ℂ) (b : Fin 2) : ℂ:=2+binaryPhase z b+star (binaryPhase z b)

lemma binaryWeight_sum (z : ℂ) : (∑b : Fin 2,binaryWeight z b)=4 := by
  simp only [Fin.sum_univ_two,binaryWeight,binaryPhase,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    mul_one,mul_neg_one,star_neg]
  ring

lemma binaryWeight_affine (A B z : ℂ) (hz : star z*z=1) :
    (∑b : Fin 2,binaryWeight z b*(binaryWeight z b*(A+B*phaseCos (binaryPhase z b))))=
      16*(A*(3+phaseCos (z^2))/4+B*(1+phaseCos (z^2))/2) := by
  simp only [Fin.sum_univ_two,binaryWeight,binaryPhase,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    mul_one,mul_neg_one,star_neg,phaseCos,star_pow]
  linear_combination (4*A+8*B)*hz


lemma binaryPhase_unit (z : ℂ) (hz : star z*z=1) (b : Fin 2) :
    star (binaryPhase z b)*binaryPhase z b=1 := by
  fin_cases b <;> simpa [binaryPhase] using hz

lemma binaryWeight_eq (z : ℂ) (hz : star z*z=1) (b : Fin 2) :
    (1+binaryPhase z b)*star (1+binaryPhase z b)=binaryWeight z b := by
  simp only [star_add,star_one,binaryWeight]
  linear_combination binaryPhase_unit z hz b

def binaryRaw (u : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) : ℂ:=
  (1/16:ℂ)*(∏ν : Fin 4,(1+binaryPhase (u ν) (ε ν)))*(1+binaryPhase (u μ) (ε μ))

lemma rawSymbol_alias_binary (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) :
    rawSymbol ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ=
      binaryRaw (aliasPhase n p ζ) ε μ := by
  rw [rawSymbol_character_product]
  simp_rw [aliasPhase_step]
  rfl

lemma binaryRaw_sq (u : Fin 4 → ℂ) (hu : ∀ν,star (u ν)*u ν=1) (ε : Corner) (μ : Fin 4) :
    binaryRaw u ε μ*star (binaryRaw u ε μ)=
      (1/256:ℂ)*(∏ν : Fin 4,binaryWeight (u ν) (ε ν))*binaryWeight (u μ) (ε μ) := by
  have hp : (∏ν : Fin 4,(1+binaryPhase (u ν) (ε ν)))*
      star (∏ν : Fin 4,(1+binaryPhase (u ν) (ε ν)))=
      ∏ν : Fin 4,binaryWeight (u ν) (ε ν) := by
    rw [star_prod,←prod_mul_distrib]
    apply prod_congr rfl
    intro ν _
    exact binaryWeight_eq _ (hu ν) _
  have hm:=binaryWeight_eq (u μ) (hu μ) (ε μ)
  unfold binaryRaw
  rw [star_mul,star_mul]
  calc
    _=(1/256:ℂ)*((∏ν : Fin 4,(1+binaryPhase (u ν) (ε ν)))*
        star (∏ν : Fin 4,(1+binaryPhase (u ν) (ε ν))))*
          ((1+binaryPhase (u μ) (ε μ))*star (1+binaryPhase (u μ) (ε μ))):=by
      norm_num only [star_div₀,star_one,star_ofNat]
      ring
    _=_:=by rw [hp,hm]

lemma binaryRaw_affine_sum (A B : ℂ) (u : Fin 4 → ℂ)
    (hu : ∀ν,star (u ν)*u ν=1) (μ : Fin 4) :
    (1/16:ℂ)*∑ε : Corner,binaryRaw u ε μ*(A+B*phaseCos (binaryPhase (u μ) (ε μ)))*
      star (binaryRaw u ε μ)=A*(3+phaseCos ((u μ)^2))/16+B*(1+phaseCos ((u μ)^2))/8 := by
  have he (ε : Corner) :
      binaryRaw u ε μ*(A+B*phaseCos (binaryPhase (u μ) (ε μ)))*star (binaryRaw u ε μ)=
      (1/256:ℂ)*((∏ν : Fin 4,binaryWeight (u ν) (ε ν))*
        (binaryWeight (u μ) (ε μ)*(A+B*phaseCos (binaryPhase (u μ) (ε μ))))) := by
    calc
      _=(binaryRaw u ε μ*star (binaryRaw u ε μ))*(A+B*phaseCos (binaryPhase (u μ) (ε μ))):=by ring
      _=_:=by rw [binaryRaw_sq u hu];ring
  simp_rw [he]
  rw [←mul_sum,binary_sum_product (fun ν b=>binaryWeight (u ν) b)
    (fun b=>binaryWeight (u μ) b*(A+B*phaseCos (binaryPhase (u μ) b))) μ]
  simp only [binaryWeight_sum,prod_const,card_erase_of_mem (mem_univ μ),card_univ,Fintype.card_fin]
  rw [binaryWeight_affine A B (u μ) (hu μ)]
  norm_num
  ring


/-- A diagonal profile depending on one link phase. -/
def affineProfile {n : ℕ} (A B : ℂ) (ζ : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=A+B*phaseCos (ζ μ*ψ (step μ))

lemma rawAliasVariance_affine (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (A B : ℂ) (μ : Fin 4) :
    rawAliasVariance n p ζ
      (fun e=>affineProfile A B ζ (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2) μ=
      affineProfile (3*A/16+B/8) (A/16+B/8) (fun ν=>(ζ ν)^2) (momentumChar n p) μ := by
  have hu (ν : Fin 4) : star (aliasPhase n p ζ ν)*aliasPhase n p ζ ν=1 := by
    rw [Complex.star_def,Complex.conj_mul',aliasPhase_norm n p ζ hζ ν]
    norm_num
  unfold rawAliasVariance affineProfile
  simp_rw [rawSymbol_alias_binary,aliasPhase_step]
  change (1/16:ℂ)*∑ε : Corner,binaryRaw (aliasPhase n p ζ) ε μ*
      (A+B*phaseCos (binaryPhase (aliasPhase n p ζ μ) (ε μ)))*
        star (binaryRaw (aliasPhase n p ζ) ε μ)=_
  rw [binaryRaw_affine_sum A B _ hu μ,aliasPhase_square]
  ring

lemma propagatorStep_affine {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (A B : ℂ) :
    propagatorStep (n:=n) α ζ (affineProfile A B ζ)=
      affineProfile ((α:ℂ)⁻¹+3*A/16+B/8) (A/16+B/8) (fun μ=>(ζ μ)^2) := by
  funext ψ μ
  obtain ⟨p,hp⟩:=(momentumEquiv n).surjective ψ
  change momentumChar n p=ψ at hp
  subst ψ
  rw [propagatorStep_momentum,rawAliasVariance_affine n p ζ hζ A B μ]
  unfold affineProfile
  ring

lemma propagatorStep_add {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (D E : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) :
    propagatorStep α ζ (D+E)=propagatorStep α ζ D+propagatorStep 0 ζ E := by
  funext ψ μ
  simp only [propagatorStep,Pi.add_apply,mul_add,add_mul,sum_add_distrib,
    Complex.ofReal_zero,inv_zero,zero_add,mul_add]
  ring

lemma diagonalFlow_add (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      diagonalFlow n α u j (D+E)=diagonalFlow n α u j D+diagonalFlow n 0 u j E := by
  intro j
  induction j with
  | zero=>intro D E;exact propagatorStep_add α _ D E
  | succ j ih=>
    intro D E
    simp only [diagonalFlow]
    rw [propagatorStep_add]
    exact ih _ _

/-- Exact decomposition of the actual finite diagonal recursion into the
transported fine propagator and the added Gaussian noise. -/
lemma diagonalFlow_decompose (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (j : ℕ)
    (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ) :
    diagonalFlow n α u j D=diagonalFlow n α u j 0+diagonalFlow n 0 u j D := by
  simpa only [zero_add] using diagonalFlow_add n α u j 0 D


def affineCoefficientStep (α : ℝ) (ab : ℂ × ℂ) : ℂ × ℂ:=
  ((α:ℂ)⁻¹+3*ab.1/16+ab.2/8,ab.1/16+ab.2/8)

lemma diagonalFlow_affine (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀j (A B : ℂ),
      diagonalFlow n α u j (affineProfile A B (fun μ=>(u (j+1) μ)^2))=
        affineProfile (((affineCoefficientStep α)^[j+1] (A,B)).1)
          (((affineCoefficientStep α)^[j+1] (A,B)).2) (fun μ=>(u 0 μ)^2) := by
  have hζ (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1:=by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro A B
    have h:=propagatorStep_affine (n:=n) α (fun μ=>(u 1 μ)^2) (hζ 1) A B
    rw [chargedPhase_compat u hu 0] at h
    simpa only [diagonalFlow,Nat.zero_add,Function.iterate_one,affineCoefficientStep] using h
  | succ j ih=>
    intro A B
    have hs:=propagatorStep_affine (n:=scaleIndex n (j+1)) α
      (fun μ=>(u (j+2) μ)^2) (hζ (j+2)) A B
    rw [chargedPhase_compat u hu (j+1)] at hs
    simp only [diagonalFlow]
    rw [hs]
    have hi:=ih ((affineCoefficientStep α (A,B)).1) ((affineCoefficientStep α (A,B)).2)
    simpa only [Function.iterate_succ_apply,affineCoefficientStep] using hi

/-- Closed coefficients of the added diagonal noise after J actual steps. -/
def noiseA (J : ℕ) : ℝ:=
  (8/9:ℝ)*(1-(1/4:ℝ)^J)+(16/45:ℝ)*(1-(1/16:ℝ)^J)

def noiseB (J : ℕ) : ℝ:=
  (4/9:ℝ)*(1-(1/4:ℝ)^J)-(16/45:ℝ)*(1-(1/16:ℝ)^J)

lemma noiseA_zero : noiseA 0=0 := by norm_num [noiseA]
lemma noiseB_zero : noiseB 0=0 := by norm_num [noiseB]

lemma noiseA_succ (J : ℕ) : noiseA (J+1)=1+3*noiseA J/16+noiseB J/8 := by
  simp only [noiseA,noiseB,pow_succ]
  ring

lemma noiseB_succ (J : ℕ) : noiseB (J+1)=noiseA J/16+noiseB J/8 := by
  simp only [noiseA,noiseB,pow_succ]
  ring

lemma affineCoefficientStep_noise (α : ℝ) (J : ℕ) :
    affineCoefficientStep α ((α:ℂ)⁻¹*(noiseA J:ℂ),(α:ℂ)⁻¹*(noiseB J:ℂ))=
      ((α:ℂ)⁻¹*(noiseA (J+1):ℂ),(α:ℂ)⁻¹*(noiseB (J+1):ℂ)) := by
  simp only [affineCoefficientStep,noiseA_succ,noiseB_succ]
  push_cast
  apply Prod.ext <;> dsimp only <;> ring

lemma affineCoefficientStep_iterate_zero (α : ℝ) (J : ℕ) :
    (affineCoefficientStep α)^[J] (0,0)=
      ((α:ℂ)⁻¹*(noiseA J:ℂ),(α:ℂ)⁻¹*(noiseB J:ℂ)) := by
  induction J with
  | zero=>simp only [Function.iterate_zero_apply,noiseA_zero,noiseB_zero,Complex.ofReal_zero,mul_zero]
  | succ J ih=>rw [Function.iterate_succ_apply',ih,affineCoefficientStep_noise]

def noiseProfile {n : ℕ} (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ) :
    AddChar (Site 4 n) ℂ → Fin 4 → ℂ:=
  affineProfile ((α:ℂ)⁻¹*(noiseA J:ℂ)) ((α:ℂ)⁻¹*(noiseB J:ℂ)) ζ

lemma diagonalFlow_zero (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ) :
    diagonalFlow n α u j 0=noiseProfile α (j+1) (fun μ=>(u 0 μ)^2) := by
  have h:=diagonalFlow_affine n α u hunit hu j 0 0
  have hz : affineProfile (n:=scaleIndex n (j+1)) 0 0 (fun μ=>(u (j+1) μ)^2)=0 := by
    funext ψ μ
    simp only [affineProfile,zero_mul,zero_add,Pi.zero_apply]
  rw [hz,affineCoefficientStep_iterate_zero] at h
  exact h

/-- Actual complete diagonal transport has this exact added-noise term.
The transported fine propagator and every harmonic convention remain explicit. -/
theorem diagonalFlow_noise_decomposition (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ)
    (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ) :
    diagonalFlow n α u j D=noiseProfile α (j+1) (fun μ=>(u 0 μ)^2)+diagonalFlow n 0 u j D := by
  rw [diagonalFlow_decompose,diagonalFlow_zero n α u hunit hu j]

lemma noiseCoefficients_nonneg (J : ℕ) : 0≤noiseA J ∧ 0≤noiseB J := by
  induction J with
  | zero=>rw [noiseA_zero,noiseB_zero];constructor <;> rfl
  | succ J ih=>
    obtain ⟨hA,hB⟩:=ih
    rw [noiseA_succ,noiseB_succ]
    constructor <;> positivity

lemma noiseA_add_noiseB (J : ℕ) : noiseA J+noiseB J=(4/3:ℝ)*(1-(1/4:ℝ)^J) := by
  unfold noiseA noiseB
  ring

lemma noiseA_ge_fourteen_noiseB (J : ℕ) : 14*noiseB J≤noiseA J := by
  have hp : (1/16:ℝ)^J≤(1/4:ℝ)^J:=pow_le_pow_left₀ (by norm_num) (by norm_num) J
  unfold noiseA noiseB
  linarith

lemma noiseA_add_noiseB_le (J : ℕ) : noiseA J+noiseB J≤4/3 := by
  rw [noiseA_add_noiseB]
  have hp : 0≤(1/4:ℝ)^J:=by positivity
  linarith

lemma noiseA_sub_noiseB_ge (J : ℕ) (hJ : 1≤J) : 1≤noiseA J-noiseB J := by
  have h4 : (1/4:ℝ)^J≤1/4:=pow_le_of_le_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num) (by omega : J≠0)
  have h16 : (1/16:ℝ)^J≤1/16:=pow_le_of_le_one (by norm_num : 0≤(1/16:ℝ)) (by norm_num) (by omega : J≠0)
  unfold noiseA noiseB
  linarith


lemma noiseProfile_eq_real {n : ℕ} (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    noiseProfile α J ζ ψ μ=
      ((α⁻¹*(noiseA J+noiseB J*(ζ μ*ψ (step μ)).re):ℝ):ℂ) := by
  rw [noiseProfile,affineProfile,phaseCos_eq_re]
  push_cast
  ring

/-- Positive rates and finite bounds precede volume, depth and every unit
background phase. These bounds concern the added propagator term. -/
theorem noiseProfile_bounds {α : ℝ} (hα : 0<α) {n : ℕ} (J : ℕ) (hJ : 1≤J)
    (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (α:ℂ)⁻¹≤noiseProfile α J ζ ψ μ ∧ noiseProfile α J ζ ψ μ≤(4/3/α:ℝ) := by
  have hz : ‖ζ μ*ψ (step μ)‖=1:=by rw [norm_mul,hζ,AddChar.norm_apply,mul_one]
  have hcos : -1≤(ζ μ*ψ (step μ)).re ∧ (ζ μ*ψ (step μ)).re≤1 := by
    simpa only [hz] using abs_le.mp (Complex.abs_re_le_norm (ζ μ*ψ (step μ)))
  have hB:=(noiseCoefficients_nonneg J).2
  have hlow : 1≤noiseA J+noiseB J*(ζ μ*ψ (step μ)).re := by
    have hl:=noiseA_sub_noiseB_ge J hJ
    have hm:=mul_le_mul_of_nonneg_left hcos.1 hB
    linarith
  have hhigh : noiseA J+noiseB J*(ζ μ*ψ (step μ)).re≤4/3 := by
    have hh:=noiseA_add_noiseB_le J
    have hm:=mul_le_mul_of_nonneg_left hcos.2 hB
    linarith
  have hainv : 0≤α⁻¹:=inv_nonneg.mpr hα.le
  have hl : α⁻¹≤α⁻¹*(noiseA J+noiseB J*(ζ μ*ψ (step μ)).re) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlow hainv
  have hh : α⁻¹*(noiseA J+noiseB J*(ζ μ*ψ (step μ)).re)≤4/3/α := by
    calc
      _≤α⁻¹*(4/3):=mul_le_mul_of_nonneg_left hhigh hainv
      _=_:=by ring
  rw [noiseProfile_eq_real]
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hh


/-- Exact spatial kernel of the added propagator. Its only off-diagonal
entries translate one step in the direction of the link. -/
def noiseKernel (n : ℕ) (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ) :
    Matrix (Link 4 n) (Link 4 n) ℂ:=fun l m=>
  (noiseA J/α:ℝ)*(if m=l then (1:ℂ) else 0)+
    (noiseB J/(2*α):ℝ)*ζ l.2*(if m=(l.1+step l.2,l.2) then 1 else 0)+
    (noiseB J/(2*α):ℝ)*star (ζ l.2)*(if m=(l.1-step l.2,l.2) then 1 else 0)

lemma noiseKernel_mulVec (n : ℕ) (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ) (v : Link 4 n → ℂ)
    (l : Link 4 n) :
    (noiseKernel n α J ζ *ᵥ v) l=
      (noiseA J/α:ℝ)*v l+(noiseB J/(2*α):ℝ)*ζ l.2*v (l.1+step l.2,l.2)+
        (noiseB J/(2*α):ℝ)*star (ζ l.2)*v (l.1-step l.2,l.2) := by
  simp only [noiseKernel,Matrix.mulVec,dotProduct,add_mul,sum_add_distrib,mul_assoc,
    ite_mul,mul_ite,mul_one,mul_zero,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma character_sub_step {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (x : Site 4 n) (μ : Fin 4) :
    ψ (x-step μ)=ψ x*star (ψ (step μ)) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
    Complex.inv_eq_conj (AddChar.norm_apply ψ (step μ)),Complex.star_def]

lemma noiseKernel_linkMode (n : ℕ) (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (v : Fin 4 → ℂ) :
    noiseKernel n α J ζ *ᵥ linkMode ψ v=
      linkMode ψ (Matrix.diagonal (noiseProfile α J ζ ψ) *ᵥ v) := by
  funext l
  rw [noiseKernel_mulVec]
  simp only [linkMode,Matrix.mulVec_diagonal,AddChar.map_add_eq_mul,character_sub_step,
    noiseProfile,affineProfile,phaseCos,star_mul]
  push_cast
  ring

/-- Identification with the actual all-depth added diagonal Fourier term. -/
theorem noiseKernel_eq_multiplier (n : ℕ) (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ) :
    noiseKernel n α J ζ=multiplier n (fun ψ=>Matrix.diagonal (noiseProfile α J ζ ψ)) := by
  apply matrix_eq_of_linkMode n
  intro ψ v
  rw [noiseKernel_linkMode,multiplier_linkMode]

lemma dist_forward_link_le_one {n : ℕ} (l : Link 4 n) :
    dist l ((l.1+step l.2,l.2) : Link 4 n)≤1 := by
  rw [dist_comm]
  exact SU2WilsonAveragedStability.step_base_dist_le l.1 l.2 l.2 l.2

lemma dist_backward_link_le_one {n : ℕ} (l : Link 4 n) :
    dist l ((l.1-step l.2,l.2) : Link 4 n)≤1 := by
  have h:=SU2WilsonAveragedStability.step_base_dist_le (l.1-step l.2) l.2 l.2 l.2
  simpa only [sub_add_cancel] using h

/-- The added term has range one in the existing torus pseudometric. -/
theorem noiseKernel_eq_zero_of_dist_gt_one {n : ℕ} (α : ℝ) (J : ℕ) (ζ : Fin 4 → ℂ)
    (l m : Link 4 n) (hd : 1<dist l m) : noiseKernel n α J ζ l m=0 := by
  have h0 : m≠l:=by intro h;subst m;simp only [dist_self] at hd;linarith
  have hp : m≠(l.1+step l.2,l.2):=by
    intro h
    rw [h] at hd
    exact (not_lt_of_ge (dist_forward_link_le_one l)) hd
  have hm : m≠(l.1-step l.2,l.2):=by
    intro h
    rw [h] at hd
    exact (not_lt_of_ge (dist_backward_link_le_one l)) hd
  simp only [noiseKernel,h0,hp,hm,ite_false,mul_zero,add_zero]

/-- A volume- and depth-uniform spatially weighted row bound, including
both neighbors and the diagonal. The transported bare propagator is separate. -/
theorem noiseKernel_weighted_row_le {α : ℝ} (hα : 0<α) {η : ℝ} (hη : 0≤η)
    (n J : ℕ) (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) (l : Link 4 n) :
    (∑m : Link 4 n,Real.exp (η*dist l m)*‖noiseKernel n α J ζ l m‖)≤
      (4/(3*α))*Real.exp η := by
  let a:=noiseA J/α
  let b:=noiseB J/(2*α)
  have ha : 0≤a:=div_nonneg (noiseCoefficients_nonneg J).1 hα.le
  have hb : 0≤b:=div_nonneg (noiseCoefficients_nonneg J).2 (by positivity)
  have hnorm0 : ‖(a:ℂ)‖=a:=by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hnormp : ‖(b:ℂ)*ζ l.2‖=b:=by rw [norm_mul,hζ];simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,mul_one]
  have hnormm : ‖(b:ℂ)*star (ζ l.2)‖=b:=by rw [norm_mul,norm_star,hζ];simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,mul_one]
  have hind (c : ℂ) (r : ℝ) (hc : ‖c‖=r) (m k : Link 4 n) :
      ‖c*(if m=k then 1 else 0)‖=r*(if m=k then 1 else 0) := by
    by_cases h : m=k <;> simp only [h,ite_true,ite_false,mul_one,mul_zero,norm_zero,hc]
  have hn (m : Link 4 n) :
      ‖noiseKernel n α J ζ l m‖≤a*(if m=l then 1 else 0)+
        b*(if m=(l.1+step l.2,l.2) then 1 else 0)+b*(if m=(l.1-step l.2,l.2) then 1 else 0) := by
    change ‖(a:ℂ)*(if m=l then 1 else 0)+(b:ℂ)*ζ l.2*(if m=(l.1+step l.2,l.2) then 1 else 0)+
        (b:ℂ)*star (ζ l.2)*(if m=(l.1-step l.2,l.2) then 1 else 0)‖≤_
    let c₀ : ℂ:=(a:ℂ)*(if m=l then 1 else 0)
    let cp : ℂ:=(b:ℂ)*ζ l.2*(if m=(l.1+step l.2,l.2) then 1 else 0)
    let cm : ℂ:=(b:ℂ)*star (ζ l.2)*(if m=(l.1-step l.2,l.2) then 1 else 0)
    calc
      _≤‖c₀+cp‖+‖cm‖:=norm_add_le _ _
      _≤(‖c₀‖+‖cp‖)+‖cm‖:=add_le_add (norm_add_le c₀ cp) le_rfl
      _=_:=by dsimp only [c₀,cp,cm];rw [hind _ a hnorm0,hind _ b hnormp,hind _ b hnormm]
  have hsum (r : ℝ) (k : Link 4 n) :
      (∑m : Link 4 n,Real.exp (η*dist l m)*(r*(if m=k then 1 else 0)))=
        r*Real.exp (η*dist l k) := by
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  calc
    _≤∑m : Link 4 n,Real.exp (η*dist l m)*(a*(if m=l then 1 else 0)+
        b*(if m=(l.1+step l.2,l.2) then 1 else 0)+b*(if m=(l.1-step l.2,l.2) then 1 else 0)):=
      sum_le_sum (fun m _=>mul_le_mul_of_nonneg_left (hn m) (Real.exp_pos _).le)
    _=a+b*Real.exp (η*dist l ((l.1+step l.2,l.2) : Link 4 n))+
        b*Real.exp (η*dist l ((l.1-step l.2,l.2) : Link 4 n)):=by
      simp only [mul_add,sum_add_distrib,hsum,dist_self,mul_zero,Real.exp_zero,mul_one]
    _≤a+b*Real.exp η+b*Real.exp η:=by
      gcongr
      · exact mul_le_of_le_one_right hη (dist_forward_link_le_one l)
      · exact mul_le_of_le_one_right hη (dist_backward_link_le_one l)
    _≤((noiseA J+noiseB J)/α)*Real.exp η:=by
      have he : 1≤Real.exp η:=Real.one_le_exp_iff.mpr hη
      have hm : a≤a*Real.exp η:=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he ha
      calc
        _≤a*Real.exp η+b*Real.exp η+b*Real.exp η:=
          add_le_add (add_le_add hm le_rfl) le_rfl
        _=_:=by dsimp only [a,b];ring
    _≤(4/(3*α))*Real.exp η:=by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos η).le
      calc
        _≤(4/3)/α:=div_le_div_of_nonneg_right (noiseA_add_noiseB_le J) hα.le
        _=_:=by ring

lemma propagatorStep_fiber_mono {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (D E : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4)
    (hDE : ∀χ : CharFiber n ψ,D χ.val μ≤E χ.val μ) :
    propagatorStep α ζ D ψ μ≤propagatorStep α ζ E ψ μ := by
  unfold propagatorStep
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] : (0:ℂ)≤1/16)
  exact sum_le_sum (fun χ _=>star_right_conjugate_le_conjugate (hDE χ) _)

lemma propagatorStep_zero_constant_le {n : ℕ} {M : ℝ} (hM : 0≤M)
    (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    propagatorStep 0 ζ (fun _ _=>(M:ℂ)) ψ μ≤(M/4:ℝ) := by
  have he : (fun (_ : AddChar (Site 4 (doubleIndex n)) ℂ) (_ : Fin 4)=>(M:ℂ))=
      affineProfile (M:ℂ) 0 ζ := by
    funext χ ν
    simp only [affineProfile,zero_mul,add_zero]
  rw [he,propagatorStep_affine 0 ζ hζ]
  simp only [Complex.ofReal_zero,inv_zero,zero_add,zero_div,add_zero,
    affineProfile,phaseCos_eq_re]
  have hnorm : ‖(ζ μ)^2*ψ (step μ)‖=1:=by rw [norm_mul,norm_pow,hζ,AddChar.norm_apply,one_pow,one_mul]
  have hcos : ((ζ μ)^2*ψ (step μ)).re≤1 := (Complex.re_le_norm _).trans (le_of_eq hnorm)
  have hr : 3*M/16+(M/16)*((ζ μ)^2*ψ (step μ)).re≤M/4 := by
    have hm:=mul_le_mul_of_nonneg_left hcos (show 0≤M/16 by positivity)
    linarith
  exact_mod_cast hr

lemma coarse_modeGradient_norm_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    ‖modeGradient (fun ν=>(ζ ν)^2) (restrictChar χ) μ‖≤2*‖modeGradient ζ χ μ‖ := by
  change ‖coarseGradient (restrictChar χ) ζ μ‖≤_
  rw [coarseGradient_alias χ (restrictChar χ) rfl]
  have he : (modeGradient ζ χ μ+1)^2-1=
      (ζ μ*χ (step μ)+1)*modeGradient ζ χ μ := by unfold modeGradient;ring
  rw [he,norm_mul]
  have hn : ‖ζ μ*χ (step μ)+1‖≤2 := by
    calc
      _≤‖ζ μ*χ (step μ)‖+‖(1:ℂ)‖:=norm_add_le _ _
      _=2:=by rw [norm_mul,hζ,AddChar.norm_apply,norm_one];norm_num
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

lemma coarse_modeLaplacian_re_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) :
    (modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re≤4*(modeLaplacian ζ χ).re := by
  simp only [modeLaplacian_eq_normSum,Complex.ofReal_re]
  rw [mul_sum]
  apply sum_le_sum
  intro μ _
  have hn:=coarse_modeGradient_norm_le ζ hζ χ μ
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith

lemma modeLaplacian_eq_ofReal_re {n : ℕ} (ζ : Fin 4 → ℂ) (χ : AddChar (Site 4 n) ℂ) :
    modeLaplacian ζ χ=((modeLaplacian ζ χ).re:ℂ) := by
  simp only [modeLaplacian_eq_normSum,Complex.ofReal_re]

lemma fine_barePropagator_le_coarse {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (hd : modeGradient (fun ν=>(ζ ν)^2) (restrictChar χ)≠0) :
    (modeLaplacian ζ χ)⁻¹≤4*(modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ))⁻¹ := by
  have hc : 0<(modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re:=
    (modeLaplacian_pos _ _ hd).1
  have hl : (modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re/4≤
      (modeLaplacian ζ χ).re := by
    have h:=coarse_modeLaplacian_re_le ζ hζ χ
    linarith
  have hi:=one_div_le_one_div_of_le (show 0<(modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re/4 by positivity) hl
  rw [modeLaplacian_eq_ofReal_re ζ χ,modeLaplacian_eq_ofReal_re (fun ν=>(ζ ν)^2) (restrictChar χ)]
  have hh : (modeLaplacian ζ χ).re⁻¹≤4*(modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re⁻¹ := by
    calc
      _≤((modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)).re/4)⁻¹:=by
        simpa only [one_div] using hi
      _=_:=by rw [inv_div,div_eq_mul_inv]
  exact_mod_cast hh

lemma propagatorStep_zero_le_bare_of_ne_zero {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,D χ μ≤barePropagator ζ χ μ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun ν=>(ζ ν)^2) ψ≠0) (μ : Fin 4) :
    propagatorStep 0 ζ D ψ μ≤barePropagator (fun ν=>(ζ ν)^2) ψ μ := by
  have hc : 0<(modeLaplacian (fun ν=>(ζ ν)^2) ψ).re:=(modeLaplacian_pos _ _ hd).1
  let M : ℝ:=4*(modeLaplacian (fun ν=>(ζ ν)^2) ψ).re⁻¹
  have hM : 0≤M:=by dsimp only [M];positivity
  calc
    _≤propagatorStep 0 ζ (fun _ _=>(M:ℂ)) ψ μ := by
      apply propagatorStep_fiber_mono
      intro χ
      refine (hD χ.val μ).trans ?_
      have hf:=fine_barePropagator_le_coarse ζ hζ χ.val (by rw [χ.property];exact hd)
      rw [χ.property] at hf
      change (modeLaplacian ζ χ.val)⁻¹≤_
      refine hf.trans_eq ?_
      rw [modeLaplacian_eq_ofReal_re (fun ν=>(ζ ν)^2) ψ]
      simp only [M,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_inv]
    _≤(M/4:ℝ):=propagatorStep_zero_constant_le hM ζ hζ ψ μ
    _=barePropagator (fun ν=>(ζ ν)^2) ψ μ:=by
      rw [barePropagator,modeLaplacian_eq_ofReal_re (fun ν=>(ζ ν)^2) ψ]
      dsimp only [M]
      push_cast
      ring

lemma rawSymbol_zero_of_coarse_gradient_zero {n : ℕ}
    (ζ : Fin 4 → ℂ) (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (hc : coarseGradient (restrictChar χ) ζ=0) (hf : modeGradient ζ χ≠0) (μ : Fin 4) :
    rawSymbol ζ χ μ=0 := by
  obtain ⟨ν,hν⟩ : ∃ν,modeGradient ζ χ ν≠0 := by
    by_contra! h
    exact hf (funext h)
  have h:=congrFun hc ν
  rw [coarseGradient_alias χ (restrictChar χ) rfl,Pi.zero_apply] at h
  have hh : modeGradient ζ χ ν*(modeGradient ζ χ ν+2)=0 := by
    linear_combination h
  have ha : modeGradient ζ χ ν+2=0:=(mul_eq_zero.mp hh).resolve_left hν
  have hfactor : 1+ζ ν*χ (step ν)=0 := by
    unfold modeGradient at ha
    linear_combination ha
  have hp : (∏ν : Fin 4,(1+ζ ν*χ (step ν)))=0:=prod_eq_zero (mem_univ ν) hfactor
  rw [rawSymbol_character_product,hp]
  ring

lemma propagatorStep_zero_bare_at_zero_gradient {n : ℕ} (ζ : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hc : modeGradient (fun ν=>(ζ ν)^2) ψ=0) (μ : Fin 4) :
    propagatorStep 0 ζ (barePropagator ζ) ψ μ=0 := by
  simp only [propagatorStep,Complex.ofReal_zero,inv_zero,zero_add]
  suffices he : (∑χ : CharFiber n ψ,rawSymbol ζ χ.val μ*barePropagator ζ χ.val μ*
      star (rawSymbol ζ χ.val μ))=0 by rw [he,mul_zero]
  apply sum_eq_zero
  intro χ _
  by_cases hf : modeGradient ζ χ.val=0
  · have hl : modeLaplacian ζ χ.val=0 := by simp only [modeLaplacian,hf,Pi.zero_apply,star_zero,mul_zero,sum_const_zero]
    simp only [barePropagator,hl,inv_zero,mul_zero,zero_mul]
  · have hcz : coarseGradient (restrictChar χ.val) ζ=0:=by
      rw [χ.property,coarseGradient_eq_mode]
      exact hc
    rw [rawSymbol_zero_of_coarse_gradient_zero ζ χ.val hcz hf μ]
    ring

lemma propagatorStep_zero_le_bare {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,D χ μ≤barePropagator ζ χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    propagatorStep 0 ζ D ψ μ≤barePropagator (fun ν=>(ζ ν)^2) ψ μ := by
  by_cases hc : modeGradient (fun ν=>(ζ ν)^2) ψ=0
  · have hb : barePropagator (fun ν=>(ζ ν)^2) ψ μ=0 := by
      simp only [barePropagator,modeLaplacian,hc,Pi.zero_apply,star_zero,mul_zero,sum_const_zero,inv_zero]
    rw [hb]
    calc
      _≤propagatorStep 0 ζ (barePropagator ζ) ψ μ:=
        propagatorStep_fiber_mono 0 ζ D (barePropagator ζ) ψ μ (fun χ=>hD χ.val μ)
      _=0:=propagatorStep_zero_bare_at_zero_gradient ζ ψ hc μ
  · exact propagatorStep_zero_le_bare_of_ne_zero ζ hζ D hD ψ hc μ

lemma propagatorStep_zero_nonneg {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,0≤D χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤propagatorStep 0 ζ D ψ μ := by
  simp only [propagatorStep,Complex.ofReal_zero,inv_zero,zero_add]
  apply mul_nonneg (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] : (0:ℂ)≤1/16)
  exact sum_nonneg (fun χ _=>star_right_conjugate_nonneg (hD χ.val μ) _)

lemma diagonalFlow_zero_nonneg (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0≤D χ μ) →∀ψ μ,0≤diagonalFlow n 0 u j D ψ μ := by
  intro j
  induction j with
  | zero=>intro D hD;exact propagatorStep_zero_nonneg _ D hD
  | succ j ih=>intro D hD;exact ih _ (propagatorStep_zero_nonneg _ D hD)

lemma diagonalFlow_zero_le_bare (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,D χ μ≤barePropagator (fun ν=>(u (j+1) ν)^2) χ μ) →
      ∀ψ μ,diagonalFlow n 0 u j D ψ μ≤barePropagator (fun ν=>(u 0 ν)^2) ψ μ := by
  have hz (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1:=by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro D hD ψ μ
    have h:=propagatorStep_zero_le_bare (fun ν=>(u 1 ν)^2) (hz 1) D hD ψ μ
    rw [chargedPhase_compat u hu 0] at h
    exact h
  | succ j ih=>
    intro D hD
    apply ih
    intro χ μ
    have h:=propagatorStep_zero_le_bare (fun ν=>(u (j+2) ν)^2) (hz (j+2)) D hD χ μ
    rw [chargedPhase_compat u hu (j+1)] at h
    exact h

lemma barePropagator_nonneg {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤barePropagator ζ ψ μ := by
  unfold barePropagator
  apply inv_nonneg.mpr
  rw [modeLaplacian_eq_normSum]
  exact Complex.zero_le_real.mpr (sum_nonneg (fun ν _=>sq_nonneg _))

/-- The actual diagonal propagator parameter is bounded by uniform local
noise plus the coarse massless propagator. At a zero covariant mode the
bare inverse is the algebraic value zero; it is not a Gaussian inverse on
the physical harmonic subspace. -/
theorem diagonalFlow_bare_bounds (n : ℕ) {α : ℝ} (hα : 0<α) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (α:ℂ)⁻¹≤diagonalFlow n α u j
        (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ ∧
      diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ≤
        (4/3/α:ℝ)+(modeLaplacian (fun ν=>(u 0 ν)^2) ψ)⁻¹ := by
  have hz (ν : Fin 4) : ‖(u 0 ν)^2‖=1:=by rw [norm_pow,hunit,one_pow]
  have hn:=noiseProfile_bounds hα (j+1) (by omega) _ hz ψ μ
  have hlow:=diagonalFlow_zero_nonneg n u j (barePropagator (fun ν=>(u (j+1) ν)^2))
    (barePropagator_nonneg _) ψ μ
  have hhigh:=diagonalFlow_zero_le_bare n u hunit hu j
    (barePropagator (fun ν=>(u (j+1) ν)^2)) (fun _ _=>le_rfl) ψ μ
  rw [diagonalFlow_noise_decomposition n α u hunit hu j]
  simp only [Pi.add_apply]
  constructor
  · exact hn.1.trans (le_add_of_nonneg_right hlow)
  · exact add_le_add hn.2 hhigh

lemma modeDetFactor_mono (d D E : Fin 4 → ℂ)
    (hD : ∀μ,0≤D μ) (hDE : ∀μ,D μ≤E μ) :
    modeDetFactor d D≤modeDetFactor d E := by
  unfold modeDetFactor
  apply sum_le_sum
  intro μ _
  apply mul_le_mul_of_nonneg_left _ (star_mul_self_nonneg _)
  exact prod_le_prod₀ (fun ν _=>hD ν) (fun ν _=>hDE ν)

lemma modeDetFactor_constant (d : Fin 4 → ℂ) (c : ℂ) :
    modeDetFactor d (fun _=>c)=c^3*(∑μ : Fin 4,star (d μ)*d μ) := by
  simp only [modeDetFactor,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  norm_num only [Nat.reduceSub]
  rw [←sum_mul]
  ring

/-- Pointwise bounds on the complete coarse scalar gauge factor. They do
not compare twisted and untwisted products over characters. -/
theorem diagonalFlow_bare_factor_bounds (n : ℕ) {α : ℝ} (hα : 0<α)
    (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    (α:ℂ)⁻¹^3*modeLaplacian (fun ν=>(u 0 ν)^2) ψ≤
        modeDetFactor (modeGradient (fun ν=>(u 0 ν)^2) ψ)
          (diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ) ∧
      modeDetFactor (modeGradient (fun ν=>(u 0 ν)^2) ψ)
          (diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ)≤
        ((4/3/α:ℝ)+(modeLaplacian (fun ν=>(u 0 ν)^2) ψ)⁻¹)^3*
          modeLaplacian (fun ν=>(u 0 ν)^2) ψ := by
  have hb:=diagonalFlow_bare_bounds n hα u hunit hu j ψ
  have ha : (0:ℂ)≤(α:ℂ)⁻¹:=(inv_pos.mpr (Complex.zero_lt_real.mpr hα)).le
  have hlo:=modeDetFactor_mono (modeGradient (fun ν=>(u 0 ν)^2) ψ)
    (fun _=>(α:ℂ)⁻¹) _ (fun _=>ha) (fun μ=>(hb μ).1)
  have hhi:=modeDetFactor_mono (modeGradient (fun ν=>(u 0 ν)^2) ψ)
    _ (fun _=>(4/3/α:ℝ)+(modeLaplacian (fun ν=>(u 0 ν)^2) ψ)⁻¹)
    (fun μ=>ha.trans (hb μ).1) (fun μ=>(hb μ).2)
  rw [modeDetFactor_constant] at hlo hhi
  exact ⟨hlo,hhi⟩

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianNoise
