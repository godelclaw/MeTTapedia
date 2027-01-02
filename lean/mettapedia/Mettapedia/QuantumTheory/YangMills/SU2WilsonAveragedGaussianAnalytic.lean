import Mettapedia.Analysis.ComplexLatticeDispersion
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianPrecision
import Mettapedia.Analysis.HolomorphicDiskBounds
import Mettapedia.Analysis.FiniteFourierLocalization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianOrdering
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform analytic bounds for the actual averaged Gaussian precision

Keep the real principal alias selected by the actual finite-character
recursion. Perturb each coarse covariant momentum by a complex parameter
`t_mu`, dividing it by the true fine length `2^J` before exponentiating.
Reciprocal phases, rather than conjugation of the complex parameter, give
the polarized continuation of every raw averaging factor.

The complete alias weights have norm sum at most `4^(-J)*exp(5*delta)`
on the polydisc `norm(t_mu)<=delta`. Every nonprincipal fine alias has
rescaled real Maxwell symbol at least eight. On the fixed polydisc of
radius one quarter, its continued symbol has rescaled real part at least
four. The factors `4^J` and `4^(-J)` cancel before taking a depth supremum.

The complete regular parameter includes the exact accumulated kernel noise
at precision four. Its continuation agrees with `fullRemainder` at the
base point and is bounded by `M=exp(5/4)/4+exp(1/4)/3`, independently of
volume, depth and compatible unit Cartan roots. It is holomorphic in each
momentum coordinate on the same disc. Cauchy's estimate gives order-k
responses bounded by `k!*M*8^k`; on the inner disc the first derivative is
at most `16*M` and the variation from the actual real parameter is at most
`16*M*norm(z)`.

The retained alias is held fixed during this local continuation. The
canonical branch can change between base points; no globally continuous
principal choice is assumed.

The pole-cleared complete precision also has an explicit positive complex
radius independent of volume, depth and compatible unit roots. The diagonal
denominators have norm at least `1/2048`, and the cleared gauge factor has
norm at least `1/264`. Each precision entry is bounded by `10^10` and is
holomorphic in every momentum coordinate on that radius. Its order-k
response is at most `k!*10^10/(precisionRadius/2)^k`.

The continued complete parameter equals the actual diagonal transport at
all unit perturbations. On the precision disc this gives equality of the
continued matrix with the actual pointwise `precisionFamily` whenever the
perturbed coarse covariant gradient is nonzero. This agreement throughout
nearby physical phases is stronger than equality only at the base point.

The complete real diagonal flow and the cleared matrix depend only on
coarse covariant phases, across root choices and torus sizes. The precision
has a global `2*pi`-periodic momentum representative. Uniform real response
bounds and an exact finite-grid Fourier argument give multiplier entries
bounded by `2*10^10*exp(-eta*dist)`, where
`eta=precisionRadius/(2*pi)>0`. The half-rate weighted row sum is bounded
by `2*10^10*exponentialVolumeBound 4 (eta/2)`, before volume, depth and
compatible unit Cartan roots. Near and diagonal terms are included.

The actual repeated Schur operator satisfies these bounds for nonresonant
charged backgrounds and, separately, for the identity background including
its physical harmonic zero symbol. Continuity of the actual finite Schur
recursion extends the spatial precision inequalities to every compatible
Cartan background, including resonance, with unchanged constants. The proof
uses compatible unit-circle phase tilts and never selects a global principal
branch. Other resonant closed-form operator identifications remain separate
from these inequalities. Conditional inverse/source consequences are in
`SU2WilsonAveragedConditionalLocality`; nonlinear Haar response bounds and
inversion of a physical harmonic covariance are not asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open SU2WilsonAveragedGaussianRemainder SU2WilsonAveragedTemporal
open SU2WilsonAveragedGaussianPrecision
open Mettapedia.Analysis
open Mettapedia.Analysis.DyadicRootAveraging
open Mettapedia.Analysis.ComplexLatticeDispersion

def polarizedWeight (u : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) : ℂ :=
  (1/16:ℂ)*binaryRaw u ε μ*binaryRaw (fun ν=>(u ν)⁻¹) ε μ

lemma binaryPhase_inv (z : ℂ) (b : Fin 2) :
    binaryPhase z⁻¹ b=(binaryPhase z b)⁻¹ := by
  fin_cases b <;> simp [binaryPhase]

lemma polarizedWeight_eq (u : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) :
    polarizedWeight u ε μ=(1/4096:ℂ)*
      (∏ν : Fin 4,polarizedFactor (binaryPhase (u ν) (ε ν)))*
      polarizedFactor (binaryPhase (u μ) (ε μ)) := by
  unfold polarizedWeight binaryRaw polarizedFactor
  simp_rw [binaryPhase_inv]
  rw [prod_mul_distrib]
  ring

lemma norm_polarizedWeight (u : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) :
    ‖polarizedWeight u ε μ‖=(1/4096:ℝ)*
      (∏ν : Fin 4,‖polarizedFactor (binaryPhase (u ν) (ε ν))‖)*
      ‖polarizedFactor (binaryPhase (u μ) (ε μ))‖ := by
  rw [polarizedWeight_eq,norm_mul,norm_mul,norm_prod]
  norm_num

lemma binary_polarized_sum_le (u : ℂ) (hu : u≠0) {R : ℝ}
    (hr : ‖u‖≤R) (hi : ‖u‖⁻¹≤R) :
    (∑b : Fin 2,‖polarizedFactor (binaryPhase u b)‖)≤4*R := by
  simpa [Fin.sum_univ_two,binaryPhase] using norm_polarized_pair_le hu hr hi

lemma binary_polarized_sum_sq_le (u : ℂ) (hu : u≠0) {R : ℝ} (hR : 1≤R)
    (hr : ‖u‖≤R) (hi : ‖u‖⁻¹≤R) :
    (∑b : Fin 2,‖polarizedFactor (binaryPhase u b)‖^2)≤16*R^2 := by
  simpa [Fin.sum_univ_two,binaryPhase] using norm_polarized_pair_sq_le hu hR hr hi

private lemma real_binary_sum_product (g : Fin 4 → Fin 2 → ℝ) (h : Fin 2 → ℝ) (μ : Fin 4) :
    (∑ε : Corner,(∏ν : Fin 4,g ν (ε ν))*h (ε μ))=
      (∏ν ∈ univ.erase μ,∑b : Fin 2,g ν b)*(∑b : Fin 2,g μ b*h b) := by
  have h:=binary_sum_product (fun ν b=>(g ν b:ℂ)) (fun b=>(h b:ℂ)) μ
  exact_mod_cast h

/-- Off-circle norm bound for the actual normalized sixteen-alias transport. -/
theorem polarizedWeight_sum_norm_le (u : Fin 4 → ℂ) (hu : ∀ν,u ν≠0)
    (R : Fin 4 → ℝ) (hR : ∀ν,1≤R ν)
    (hr : ∀ν,‖u ν‖≤R ν) (hi : ∀ν,‖u ν‖⁻¹≤R ν) (μ : Fin 4) :
    (∑ε : Corner,‖polarizedWeight u ε μ‖)≤(1/4:ℝ)*(∏ν : Fin 4,R ν)*R μ := by
  simp_rw [norm_polarizedWeight,mul_assoc]
  rw [←mul_sum]
  have hs:=real_binary_sum_product (fun ν b=>‖polarizedFactor (binaryPhase (u ν) b)‖)
    (fun b=>‖polarizedFactor (binaryPhase (u μ) b)‖) μ
  have hs' : (∑ε : Corner,(∏ν : Fin 4,‖polarizedFactor (binaryPhase (u ν) (ε ν))‖)*
        ‖polarizedFactor (binaryPhase (u μ) (ε μ))‖)=
      (∏ν ∈ univ.erase μ,∑b : Fin 2,‖polarizedFactor (binaryPhase (u ν) b)‖)*
        (∑b : Fin 2,‖polarizedFactor (binaryPhase (u μ) b)‖^2) := by
    simpa only [pow_two] using hs
  have hp : (∏ν ∈ univ.erase μ,∑b : Fin 2,‖polarizedFactor (binaryPhase (u ν) b)‖)≤
      ∏ν ∈ univ.erase μ,4*R ν := by
    apply prod_le_prod₀
    · intro ν _; exact sum_nonneg (fun b _=>norm_nonneg _)
    · intro ν _; exact binary_polarized_sum_le (u ν) (hu ν) (hr ν) (hi ν)
  have hq:=binary_polarized_sum_sq_le (u μ) (hu μ) (hR μ) (hr μ) (hi μ)
  have hbound:=mul_le_mul hp hq (sum_nonneg (fun b _=>sq_nonneg _))
    (prod_nonneg (fun ν _=>mul_nonneg (by norm_num) (le_trans (by norm_num) (hR ν))))
  have he : (1/4096:ℝ)*(∏ν ∈ univ.erase μ,4*R ν)*(16*(R μ)^2)=
      (1/4:ℝ)*(∏ν : Fin 4,R ν)*R μ := by
    rw [prod_mul_distrib]
    have hc : (univ.erase μ : Finset (Fin 4)).card=3:=by simp
    simp only [prod_const,hc]
    rw [←prod_erase_mul univ (fun ν=>R ν) (mem_univ μ)]
    ring
  calc
    _=(1/4096:ℝ)*((∏ν ∈ univ.erase μ,∑b : Fin 2,‖polarizedFactor (binaryPhase (u ν) b)‖)*
        (∑b : Fin 2,‖polarizedFactor (binaryPhase (u μ) b)‖^2)) := by
      rw [←hs']
    _≤(1/4096:ℝ)*((∏ν ∈ univ.erase μ,4*R ν)*(16*(R μ)^2)):=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _=_:=by rw [←mul_assoc,he];ring

def rawPolarizedWeight {n : ℕ} (ζ : Fin 4 → ℂ)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) : ℂ:=
  (1/16:ℂ)*rawSymbol ζ χ μ*rawSymbol (fun ν=>(ζ ν)⁻¹) χ⁻¹ μ

lemma rawPolarizedWeight_binary (n : ℕ) (ζ : Fin 4 → ℂ) (p : Site 4 n) (ε : Corner) (μ : Fin 4) :
    rawPolarizedWeight ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ=
      polarizedWeight (aliasPhase n p ζ) ε μ := by
  unfold rawPolarizedWeight polarizedWeight
  rw [rawSymbol_alias_binary]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  rw [rawSymbol_character_product]
  simp only [AddChar.inv_apply',←mul_inv]
  unfold binaryRaw
  simp_rw [aliasPhase_step,binaryPhase_inv]
  rfl

lemma rawPolarized_sum_norm_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀ν,ζ ν≠0)
    (R : ℝ) (hR : 1≤R) (hr : ∀ν,‖ζ ν‖≤R) (hi : ∀ν,‖ζ ν‖⁻¹≤R)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (∑χ : CharFiber n ψ,‖rawPolarizedWeight ζ χ.val μ‖)≤(1/4:ℝ)*R^5 := by
  obtain ⟨p,rfl⟩:=(momentumEquiv n).surjective ψ
  have he:=Equiv.sum_comp (aliasEquiv n p)
    (fun χ : CharFiber n (momentumChar n p)=>‖rawPolarizedWeight ζ χ.val μ‖)
  change (∑χ : CharFiber n (momentumChar n p),‖rawPolarizedWeight (n:=n) ζ χ.val μ‖)≤_
  rw [←he]
  change (∑ε : Corner,‖rawPolarizedWeight ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ‖)≤_
  simp_rw [rawPolarizedWeight_binary]
  have hn (ν : Fin 4) : ‖aliasPhase n p ζ ν‖=‖ζ ν‖ := by
    rw [aliasPhase,norm_mul,aliasBasePhase,Circle.norm_coe,mul_one]
  have hz (ν : Fin 4) : aliasPhase n p ζ ν≠0:=by
    rw [←norm_ne_zero_iff,hn]
    exact norm_ne_zero_iff.mpr (hζ ν)
  have hb:=polarizedWeight_sum_norm_le _ hz (fun _=>R) (fun _=>hR)
    (fun ν=>by rw [hn];exact hr ν) (fun ν=>by rw [hn];exact hi ν) μ
  norm_num only [prod_const,card_univ,Fintype.card_fin] at hb
  convert hb using 1
  ring


lemma restrictChar_inv {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ) :
    restrictChar χ⁻¹=(restrictChar χ)⁻¹ := by
  ext x
  simp [restrictChar]

def longPolarizedWeight (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4) : ℂ:=
  (1/16:ℂ)^J*longRawSymbol n u J χ μ*
    longRawSymbol n (fun k ν=>(u k ν)⁻¹) J χ⁻¹ μ

lemma longPolarizedWeight_succ (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (χ : AddChar (Site 4 (scaleIndex n (J+1))) ℂ) (μ : Fin 4) :
    longPolarizedWeight n u (J+1) χ μ=
      longPolarizedWeight n u J (restrictChar χ) μ*rawPolarizedWeight (fun ν=>(u (J+1) ν)^2) χ μ := by
  unfold longPolarizedWeight
  rw [pow_succ]
  simp only [longRawSymbol,restrictChar_inv,inv_pow,rawPolarizedWeight]
  ring

/-- Complete finite alias norm; every raw filter and normalization is retained. -/
theorem longPolarized_sum_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k ν,u k ν≠0) (R : ℕ → ℝ) (hR : ∀k,1≤R k)
    (hr : ∀k ν,‖(u k ν)^2‖≤R k) (hi : ∀k ν,‖(u k ν)^2‖⁻¹≤R k) :
    ∀J (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4),
      (∑χ : LongFiber n J ψ,‖longPolarizedWeight n u J χ.val μ‖)≤
        (1/4:ℝ)^J*(radialProduct R J)^5 := by
  intro J
  induction J with
  | zero=>
    intro ψ μ
    simp only [longPolarizedWeight,longRawSymbol,pow_zero,norm_one,
      sum_const,card_univ,longFiber_card,nsmul_eq_mul,Nat.cast_one,radialProduct,range_zero,prod_empty,one_pow,mul_one]
    rfl
  | succ J ih=>
    intro ψ μ
    have he:=Equiv.sum_comp (longFiberSuccEquiv n J ψ)
      (fun ξ=>‖longPolarizedWeight n u (J+1) ξ.2.val μ‖)
    have he' : (∑χ : LongFiber n (J+1) ψ,‖longPolarizedWeight n u (J+1) χ.val μ‖)=
        ∑ξ : LongFiber n J ψ,∑χ : CharFiber (scaleIndex n J) ξ.val,
          ‖longPolarizedWeight n u J ξ.val μ‖*‖rawPolarizedWeight (fun ν=>(u (J+1) ν)^2) χ.val μ‖ := by
      have he0 : (∑χ : LongFiber n (J+1) ψ,‖longPolarizedWeight n u (J+1) χ.val μ‖)=
          ∑ξ : (Σξ : LongFiber n J ψ,CharFiber (scaleIndex n J) ξ.val),
            ‖longPolarizedWeight n u (J+1) ξ.2.val μ‖ := by
        simpa only [longFiberSuccEquiv,Equiv.coe_fn_mk] using he
      rw [he0,Fintype.sum_sigma]
      apply sum_congr rfl
      intro ξ _
      apply sum_congr rfl
      intro χ _
      simp only [longPolarizedWeight_succ,χ.property,norm_mul]
    rw [he']
    have hb (ξ : LongFiber n J ψ) :
        (∑χ : CharFiber (scaleIndex n J) ξ.val,
          ‖longPolarizedWeight n u J ξ.val μ‖*‖rawPolarizedWeight (fun ν=>(u (J+1) ν)^2) χ.val μ‖)≤
        ‖longPolarizedWeight n u J ξ.val μ‖*((1/4:ℝ)*(R (J+1))^5) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact rawPolarized_sum_norm_le _ (fun ν=>pow_ne_zero _ (hu (J+1) ν)) _ (hR (J+1)) (hr (J+1)) (hi (J+1)) ξ.val μ
    calc
      _≤∑ξ : LongFiber n J ψ,‖longPolarizedWeight n u J ξ.val μ‖*((1/4:ℝ)*(R (J+1))^5):=
        sum_le_sum (fun ξ _=>hb ξ)
      _=(∑ξ : LongFiber n J ψ,‖longPolarizedWeight n u J ξ.val μ‖)*((1/4:ℝ)*(R (J+1))^5):=by rw [sum_mul]
      _≤((1/4:ℝ)^J*(radialProduct R J)^5)*((1/4:ℝ)*(R (J+1))^5):=
        mul_le_mul_of_nonneg_right (ih ψ μ) (mul_nonneg (by norm_num) (pow_nonneg (le_trans (by norm_num) (hR (J+1))) _))
      _=(1/4:ℝ)^(J+1)*(radialProduct R (J+1))^5:=by
        simp only [radialProduct,prod_range_succ,pow_succ,mul_pow]
        ring

/-- The complex continuation loses a bounded radial factor, not a factor per depth. -/
theorem longPolarized_uniform (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k ν,u k ν≠0) (R : ℕ → ℝ) (hR : ∀k,1≤R k)
    (hr : ∀k ν,‖(u k ν)^2‖≤R k) (hi : ∀k ν,‖(u k ν)^2‖⁻¹≤R k)
    (hs : ∀k,(R (k+1))^2=R k) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (∑χ : LongFiber n J ψ,‖longPolarizedWeight n u J χ.val μ‖)≤
      (1/4:ℝ)^J*(R 0)^5 := by
  refine (longPolarized_sum_norm_le n u hu R hR hr hi J ψ μ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (prod_nonneg (fun k _=>le_trans (by norm_num) (hR (k+1)))) (radialProduct_le R hR hs J) 5


def perturbedRoots (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (k : ℕ) (μ : Fin 4) : ℂ:=
  u k μ*Complex.exp (t μ/(2:ℂ)^(k+1))

lemma perturbedRoots_square (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (k : ℕ) (μ : Fin 4) :
    (perturbedRoots u t k μ)^2=(u k μ)^2*Complex.exp (t μ/(2:ℂ)^k) := by
  unfold perturbedRoots
  rw [mul_pow,←Complex.exp_nat_mul]
  congr 2
  rw [pow_succ]
  field_simp
  ring

lemma perturbedRoots_zero (u : ℕ → Fin 4 → ℂ) (k : ℕ) (μ : Fin 4) :
    perturbedRoots u 0 k μ=u k μ := by simp [perturbedRoots]

lemma perturbedRoots_ne_zero (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (k : ℕ) (μ : Fin 4) : perturbedRoots u t k μ≠0 := by
  unfold perturbedRoots
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  intro he
  have hn:=hunit k μ
  rw [he,norm_zero] at hn
  norm_num at hn

lemma perturbedRoots_norm_bound (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) {δ : ℝ} (ht : ∀μ,‖t μ‖≤δ) (k : ℕ) (μ : Fin 4) :
    ‖(perturbedRoots u t k μ)^2‖≤radialRadius δ k ∧
      ‖(perturbedRoots u t k μ)^2‖⁻¹≤radialRadius δ k := by
  rw [perturbedRoots_square,norm_mul,norm_pow,hunit,one_pow,one_mul]
  have hz : ‖t μ/(2:ℂ)^k‖≤δ/(2:ℝ)^k := by
    simp only [norm_div,norm_pow,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (ht μ) (by positivity)
  constructor
  · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hz)
  · rw [←norm_inv,←Complex.exp_neg]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa only [norm_neg] using hz))

/-- Fixed-radius complex continuation of the complete actual raw transport. -/
theorem perturbed_longPolarized_uniform (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (t : Fin 4 → ℂ) {δ : ℝ} (hδ : 0≤δ) (ht : ∀μ,‖t μ‖≤δ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (∑χ : LongFiber n J ψ,‖longPolarizedWeight n (perturbedRoots u t) J χ.val μ‖)≤
      (1/4:ℝ)^J*Real.exp (5*δ) := by
  have hb:=longPolarized_uniform n (perturbedRoots u t) (perturbedRoots_ne_zero u hunit t)
    (radialRadius δ) (radialRadius_ge_one hδ)
    (fun k μ=>(perturbedRoots_norm_bound u hunit t ht k μ).1)
    (fun k μ=>(perturbedRoots_norm_bound u hunit t ht k μ).2)
    (radialRadius_square δ) J ψ μ
  simpa only [radialRadius,pow_zero,div_one,←Real.exp_nat_mul,Nat.cast_ofNat] using hb

lemma principalChar_longRestrict (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    longRestrictChar n J (principalChar n u J ψ)=ψ := by
  induction J with
  | zero=>rfl
  | succ J ih=>rw [longRestrictChar,principalChar_restrict,ih]

/-- Every excluded alias has a uniform gap after the true length rescaling. -/
theorem nonprincipal_scaled_laplacian_gap (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) :
    ∀J (χ : AddChar (Site 4 (scaleIndex n J)) ℂ),
      longRestrictChar n J χ=ψ → χ≠principalChar n u J ψ →
      8≤(4:ℝ)^J*(modeLaplacian (fun μ=>(u J μ)^2) χ).re := by
  intro J
  induction J with
  | zero=>
    intro χ hχ hn
    exact False.elim (hn hχ)
  | succ J ih=>
    intro χ hχ hn
    by_cases hc : restrictChar χ=principalChar n u J ψ
    · have hnot : χ≠principalLift (fun μ=>(u (J+1) μ)^2) (restrictChar χ) := by
        rw [hc]
        exact hn
      have hg:=nonprincipal_laplacian (fun μ=>(u (J+1) μ)^2)
        (fun μ=>by rw [norm_pow,hunit,one_pow]) (restrictChar χ) ⟨χ,rfl⟩ hnot
      have hg' : 2≤(modeLaplacian (fun μ=>(u (J+1) μ)^2) χ).re := by
        exact (Complex.le_def.mp hg).1
      have hp : (1:ℝ)≤4^J:=one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith
    · have hg:=ih (restrictChar χ) hχ hc
      have hs:=coarse_modeLaplacian_re_le (fun μ=>(u (J+1) μ)^2)
        (fun μ=>by rw [norm_pow,hunit,one_pow]) χ
      have hphase : (fun μ=>((u (J+1) μ)^2)^2)=(fun μ=>(u J μ)^2) := by
        funext μ
        rw [hu J μ]
      rw [hphase] at hs
      calc
        8≤(4:ℝ)^J*(modeLaplacian (fun μ=>(u J μ)^2) (restrictChar χ)).re:=hg
        _≤(4:ℝ)^J*(4*(modeLaplacian (fun μ=>(u (J+1) μ)^2) χ).re):=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _=(4:ℝ)^(J+1)*(modeLaplacian (fun μ=>(u (J+1) μ)^2) χ).re:=by rw [pow_succ];ring


def complexLaplacian {n : ℕ} (ζ : Fin 4 → ℂ) (χ : AddChar (Site 4 n) ℂ) : ℂ:=
  ∑μ : Fin 4,dispersion (ζ μ*χ (step μ))

lemma complexLaplacian_eq {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 n) ℂ) : complexLaplacian ζ χ=modeLaplacian ζ χ := by
  have hv (μ : Fin 4) : ‖ζ μ*χ (step μ)‖=1 := by simp only [norm_mul,hζ,AddChar.norm_apply,one_mul]
  unfold complexLaplacian
  simp_rw [dispersion_eq_real (hv _)]
  rw [modeLaplacian_eq_normSum,Complex.ofReal_sum]
  rfl

lemma scaled_perturbation_square (t : Fin 4 → ℂ) (J : ℕ) :
    (4:ℝ)^J*(∑μ : Fin 4,‖t μ/(2:ℂ)^J‖^2)=∑μ : Fin 4,‖t μ‖^2 := by
  have hp : ((2:ℝ)^J)^2=(4:ℝ)^J := by rw [←pow_mul,Nat.mul_comm J 2,pow_mul];norm_num
  simp only [norm_div,norm_pow,Complex.norm_ofNat,div_pow,hp]
  rw [←sum_div]
  exact mul_div_cancel₀ _ (by positivity)

lemma perturbation_norm_le (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (J : ℕ) (μ : Fin 4) :
    ‖t μ/(2:ℂ)^J‖≤1 := by
  simp only [norm_div,norm_pow,Complex.norm_ofNat]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^J)).mpr
  nlinarith [ht μ,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=J)]

/-- Nonprincipal poles stay uniformly away from a fixed complex neighborhood. -/
theorem complex_nonprincipal_scaled_gap (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ)
    (hχ : longRestrictChar n J χ=ψ) (hn : χ≠principalChar n u J ψ) :
    4≤(4:ℝ)^J*(complexLaplacian
      (fun μ=>(u J μ)^2*Complex.exp (t μ/(2:ℂ)^J)) χ).re := by
  have hg:=nonprincipal_scaled_laplacian_gap n u hunit hu ψ J χ hχ hn
  have hs:=sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>
    dispersion_exp_re_lower
      (show ‖(u J μ)^2*χ (step μ)‖=1 by rw [norm_mul,norm_pow,hunit,AddChar.norm_apply];norm_num)
      (perturbation_norm_le t ht J μ))
  have hs' : (3/4:ℝ)*(modeLaplacian (fun μ=>(u J μ)^2) χ).re-
      6*(∑μ : Fin 4,‖t μ/(2:ℂ)^J‖^2)≤
      (complexLaplacian (fun μ=>(u J μ)^2*Complex.exp (t μ/(2:ℂ)^J)) χ).re := by
    calc
      _=∑μ : Fin 4,((3/4:ℝ)*‖(u J μ)^2*χ (step μ)-1‖^2-6*‖t μ/(2:ℂ)^J‖^2):=by
        rw [modeLaplacian_eq_normSum,Complex.ofReal_re,sum_sub_distrib,←mul_sum,←mul_sum]
        rfl
      _≤∑μ : Fin 4,(dispersion ((u J μ)^2*χ (step μ)*Complex.exp (t μ/(2:ℂ)^J))).re:=hs
      _=_:=by
        rw [complexLaplacian,Complex.re_sum]
        apply sum_congr rfl
        intro μ _
        congr 2
        ring
  have ht' : (∑μ : Fin 4,‖t μ‖^2)≤1/4 := by
    calc
      _≤∑_ : Fin 4,(1/16:ℝ):=sum_le_sum (fun μ _=>by nlinarith [ht μ,norm_nonneg (t μ)])
      _=1/4:=by norm_num
  have hmul:=mul_le_mul_of_nonneg_left hs' (show (0:ℝ)≤4^J by positivity)
  have he:=scaled_perturbation_square t J
  nlinarith

def continuedLaplacian (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) : ℂ:=
  complexLaplacian (fun μ=>(u J μ)^2*Complex.exp (t μ/(2:ℂ)^J)) χ

lemma continuedLaplacian_inv_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ)
    (hχ : longRestrictChar n J χ=ψ) (hn : χ≠principalChar n u J ψ) :
    ‖(continuedLaplacian n u t J χ)⁻¹‖≤(4:ℝ)^J/4 := by
  have hg:=complex_nonprincipal_scaled_gap n u hunit hu ψ t ht J χ hχ hn
  have hnorm : 4≤(4:ℝ)^J*‖continuedLaplacian n u t J χ‖ :=
    hg.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))
  have hpos : 0<‖continuedLaplacian n u t J χ‖ := by
    by_contra! h
    have hz : ‖continuedLaplacian n u t J χ‖=0:=le_antisymm h (norm_nonneg _)
    rw [hz,mul_zero] at hnorm
    norm_num at hnorm
  rw [norm_inv]
  rw [←one_div]
  apply (div_le_iff₀ hpos).mpr
  nlinarith

def continuedBareRemainder (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  ∑χ : LongFiber n J ψ,if χ.val=principalChar n u J ψ then 0 else
    longPolarizedWeight n (perturbedRoots u t) J χ.val μ*(continuedLaplacian n u t J χ.val)⁻¹

/-- Complete nonprincipal alias remainder on a depth-independent polydisc. -/
theorem continuedBareRemainder_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedBareRemainder n u t J ψ μ‖≤Real.exp (5/4)/4 := by
  have hterm (χ : LongFiber n J ψ) :
      ‖if χ.val=principalChar n u J ψ then 0 else
        longPolarizedWeight n (perturbedRoots u t) J χ.val μ*(continuedLaplacian n u t J χ.val)⁻¹‖≤
      ‖longPolarizedWeight n (perturbedRoots u t) J χ.val μ‖*((4:ℝ)^J/4) := by
    by_cases hc : χ.val=principalChar n u J ψ
    · rw [ite_eq_left hc,norm_zero]
      positivity
    · rw [ite_eq_right hc,norm_mul]
      exact mul_le_mul_of_nonneg_left (continuedLaplacian_inv_norm_le n u hunit hu ψ t ht J χ.val χ.property hc) (norm_nonneg _)
  have hb:=perturbed_longPolarized_uniform n u hunit t (by norm_num : (0:ℝ)≤1/4) ht J ψ μ
  norm_num only [show (5:ℝ)*(1/4)=5/4 by ring] at hb
  have hcancel : (1/4:ℝ)^J*4^J=1 := by rw [←mul_pow];norm_num
  calc
    _≤∑χ : LongFiber n J ψ,‖if χ.val=principalChar n u J ψ then 0 else
        longPolarizedWeight n (perturbedRoots u t) J χ.val μ*(continuedLaplacian n u t J χ.val)⁻¹‖:=norm_sum_le _ _
    _≤∑χ : LongFiber n J ψ,‖longPolarizedWeight n (perturbedRoots u t) J χ.val μ‖*((4:ℝ)^J/4):=
      sum_le_sum (fun χ _=>hterm χ)
    _=(∑χ : LongFiber n J ψ,‖longPolarizedWeight n (perturbedRoots u t) J χ.val μ‖)*((4:ℝ)^J/4):=by rw [sum_mul]
    _≤((1/4:ℝ)^J*Real.exp (5/4))*((4:ℝ)^J/4):=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _=Real.exp (5/4)/4:=by
      calc
        _=((1/4:ℝ)^J*4^J)*Real.exp (5/4)/4:=by ring
        _=_:=by rw [hcancel,one_mul]


lemma rawSymbol_reciprocal {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    rawSymbol (fun ν=>(ζ ν)⁻¹) χ⁻¹ μ=star (rawSymbol ζ χ μ) := by
  rw [rawSymbol_character_product,rawSymbol_character_product]
  simp only [AddChar.inv_apply',star_mul,star_prod,star_add,star_one]
  simp_rw [Complex.inv_eq_conj (hζ _),Complex.inv_eq_conj (AddChar.norm_apply χ _)]
  norm_num only [Complex.star_def,map_div₀,map_ofNat,map_one]
  ac_rfl

lemma longRawSymbol_reciprocal (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1) :
    ∀J (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4),
      longRawSymbol n (fun k ν=>(u k ν)⁻¹) J χ⁻¹ μ=star (longRawSymbol n u J χ μ) := by
  intro J
  induction J with
  | zero=>intro χ μ;simp only [longRawSymbol,star_one]
  | succ J ih=>
    intro χ μ
    simp only [longRawSymbol,restrictChar_inv,inv_pow]
    rw [ih,rawSymbol_reciprocal (fun ν=>(u (J+1) ν)^2)
      (fun ν=>by rw [norm_pow,hunit,one_pow]),star_mul]
    ring

lemma longPolarizedWeight_unit (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4) :
    longPolarizedWeight n u J χ μ=(1/16:ℂ)^J*longRawSymbol n u J χ μ*star (longRawSymbol n u J χ μ) := by
  rw [longPolarizedWeight,longRawSymbol_reciprocal n u hunit]

lemma continuedLaplacian_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) :
    continuedLaplacian n u 0 J χ=modeLaplacian (fun μ=>(u J μ)^2) χ := by
  simp only [continuedLaplacian,Pi.zero_apply,zero_div,Complex.exp_zero,mul_one]
  exact complexLaplacian_eq _ (fun μ=>by rw [norm_pow,hunit,one_pow]) χ

private lemma sum_except_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (a : ι) :
    (∑i,if i=a then 0 else f i)=(∑i,f i)-f a := by
  have he (i : ι) : (if i=a then f i else 0)+(if i=a then 0 else f i)=f i := by split <;> simp
  have hs:=congrArg (fun g : ι → ℂ=>∑i,g i) (funext he)
  simp only [sum_add_distrib,Fintype.sum_ite_eq'] at hs
  linear_combination hs

/-- Exact agreement with the existing actual bare remainder at the real base point. -/
theorem continuedBareRemainder_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedBareRemainder n u 0 (j+1) ψ μ=bareRemainder n u j ψ μ := by
  let p : LongFiber n (j+1) ψ:=⟨principalChar n u (j+1) ψ,principalChar_longRestrict n u (j+1) ψ⟩
  let f : LongFiber n (j+1) ψ → ℂ:=fun χ=>
    longPolarizedWeight n u (j+1) χ.val μ*(modeLaplacian (fun ν=>(u (j+1) ν)^2) χ.val)⁻¹
  have hroots : perturbedRoots u 0=u:=by funext k ν;exact perturbedRoots_zero u k ν
  have heq (χ : LongFiber n (j+1) ψ) : (χ.val=principalChar n u (j+1) ψ)↔χ=p := by
    exact ⟨(fun h=>by apply Subtype.ext;exact h),fun h=>congrArg Subtype.val h⟩
  have hf : (∑χ : LongFiber n (j+1) ψ,f χ)=
      diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ := by
    rw [diagonalFlow_zero_long_alias,mul_sum]
    apply sum_congr rfl
    intro χ _
    dsimp only [f]
    rw [longPolarizedWeight_unit n u hunit]
    unfold barePropagator
    ring
  have hp : f p=barePole n u j ψ μ := by
    rw [barePole,poleFlow_eq_longRaw]
    dsimp only [f,p]
    rw [longPolarizedWeight_unit n u hunit]
    unfold barePropagator
    ring
  unfold continuedBareRemainder
  simp_rw [hroots,continuedLaplacian_zero n u hunit,heq]
  change (∑χ : LongFiber n (j+1) ψ,if χ=p then 0 else f χ)=_
  rw [sum_except_eq_sub,hf,hp]
  rfl

def continuedNoise {n : ℕ} (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  (1/4:ℂ)*((noiseA J:ℂ)+(noiseB J:ℂ)*
    (((u 0 μ)^2*ψ (step μ)*Complex.exp (t μ)+
      ((u 0 μ)^2*ψ (step μ))⁻¹*Complex.exp (-t μ))/2))

lemma continuedNoise_zero {n : ℕ} (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedNoise u 0 J ψ μ=noiseProfile 4 J (fun ν=>(u 0 ν)^2) ψ μ := by
  simp only [continuedNoise,Pi.zero_apply,neg_zero,Complex.exp_zero,mul_one]
  rw [Complex.inv_eq_conj (show ‖(u 0 μ)^2*ψ (step μ)‖=1 by rw [norm_mul,norm_pow,hunit,AddChar.norm_apply];norm_num)]
  unfold noiseProfile affineProfile phaseCos
  norm_num only [Complex.ofReal_ofNat,invOf_eq_inv,Complex.star_def]
  ring

lemma continuedNoise_norm_le {n : ℕ} (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) {δ : ℝ} (hδ : 0≤δ) (ht : ∀μ,‖t μ‖≤δ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedNoise u t J ψ μ‖≤Real.exp δ/3 := by
  let v:=(u 0 μ)^2*ψ (step μ)
  have hv : ‖v‖=1:=by dsimp only [v];rw [norm_mul,norm_pow,hunit,AddChar.norm_apply];norm_num
  have he : ‖Complex.exp (t μ)‖≤Real.exp δ :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (ht μ))
  have hm : ‖Complex.exp (-t μ)‖≤Real.exp δ :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa only [norm_neg] using ht μ))
  have hcos : ‖(v*Complex.exp (t μ)+v⁻¹*Complex.exp (-t μ))/2‖≤Real.exp δ := by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh:=norm_add_le (v*Complex.exp (t μ)) (v⁻¹*Complex.exp (-t μ))
    simp only [norm_mul,norm_inv,hv,inv_one,one_mul] at hh
    linarith
  have hA:=(noiseCoefficients_nonneg J).1
  have hB:=(noiseCoefficients_nonneg J).2
  have hsum:=noiseA_add_noiseB_le J
  have hE : 1≤Real.exp δ:=Real.one_le_exp_iff.mpr hδ
  unfold continuedNoise
  rw [norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  have hh:=norm_add_le (noiseA J:ℂ) ((noiseB J:ℂ)*((v*Complex.exp (t μ)+v⁻¹*Complex.exp (-t μ))/2))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA,abs_of_nonneg hB] at hh
  have hbound := mul_le_mul_of_nonneg_left hcos hB
  have hAB : noiseA J+noiseB J*Real.exp δ≤(4/3)*Real.exp δ := by nlinarith
  have hout : ‖(noiseA J:ℂ)+(noiseB J:ℂ)*((v*Complex.exp (t μ)+v⁻¹*Complex.exp (-t μ))/2)‖≤(4/3)*Real.exp δ :=
    by linarith
  change (1/4:ℝ)*‖(noiseA J:ℂ)+(noiseB J:ℂ)*((v*Complex.exp (t μ)+v⁻¹*Complex.exp (-t μ))/2)‖≤_
  nlinarith

def continuedRegularPart (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  continuedNoise u t (j+1) ψ μ+continuedBareRemainder n u t (j+1) ψ μ

/-- Actual regular parameter at the base point, without dropping added noise. -/
theorem continuedRegularPart_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedRegularPart n u 0 j ψ μ=fullRemainder n 4 u j ψ μ := by
  rw [continuedRegularPart,continuedNoise_zero u hunit,continuedBareRemainder_zero n u hunit]
  rfl

/-- A volume- and depth-independent bound on the complete complex regular part. -/
theorem continuedRegularPart_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedRegularPart n u t j ψ μ‖≤Real.exp (5/4)/4+Real.exp (1/4)/3 := by
  exact (norm_add_le _ _).trans ((add_le_add (continuedNoise_norm_le u hunit t (by norm_num) ht (j+1) ψ μ)
    (continuedBareRemainder_norm_le n u hunit hu t ht (j+1) ψ μ)).trans_eq (add_comm _ _))


def coordinatePerturb (ν : Fin 4) (z : ℂ) (μ : Fin 4) : ℂ:=if μ=ν then z else 0

lemma coordinatePerturb_norm {z : ℂ} (hz : ‖z‖≤1/4) (ν μ : Fin 4) :
    ‖coordinatePerturb ν z μ‖≤1/4 := by
  unfold coordinatePerturb
  split_ifs
  · exact hz
  · norm_num

lemma differentiable_coordinatePerturb (ν μ : Fin 4) :
    Differentiable ℂ (fun z=>coordinatePerturb ν z μ) := by
  unfold coordinatePerturb
  split_ifs <;> fun_prop

lemma differentiable_perturbedRoots (u : ℕ → Fin 4 → ℂ) (ν : Fin 4) (k : ℕ) (μ : Fin 4) :
    Differentiable ℂ (fun z=>perturbedRoots u (coordinatePerturb ν z) k μ) := by
  have ht:=differentiable_coordinatePerturb ν μ
  unfold perturbedRoots
  fun_prop

lemma differentiable_rawSymbol {n : ℕ} (ζ : ℂ → Fin 4 → ℂ)
    (hζ : ∀μ,Differentiable ℂ (fun z=>ζ z μ))
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    Differentiable ℂ (fun z=>rawSymbol (ζ z) χ μ) := by
  simp_rw [rawSymbol_character_product]
  fun_prop

lemma differentiable_longRawSymbol (n : ℕ) (u : ℂ → ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,Differentiable ℂ (fun z=>u z k μ)) :
    ∀J (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4),
      Differentiable ℂ (fun z=>longRawSymbol n (u z) J χ μ) := by
  intro J
  induction J with
  | zero=>intro χ μ;simp only [longRawSymbol];fun_prop
  | succ J ih=>
    intro χ μ
    simp only [longRawSymbol]
    exact (ih (restrictChar χ) μ).mul
      (differentiable_rawSymbol (fun z ν=>(u z (J+1) ν)^2) (fun ν=>(hu (J+1) ν).pow 2) χ μ)

lemma differentiable_longPolarizedWeight (n : ℕ) (u : ℂ → ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,Differentiable ℂ (fun z=>u z k μ)) (hzero : ∀z k μ,u z k μ≠0)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4) :
    Differentiable ℂ (fun z=>longPolarizedWeight n (u z) J χ μ) := by
  have hinv : ∀k ν,Differentiable ℂ (fun z=>(u z k ν)⁻¹):=fun k ν=>(hu k ν).inv (fun z=>hzero z k ν)
  unfold longPolarizedWeight
  exact ((differentiable_const ((1/16:ℂ)^J)).mul (differentiable_longRawSymbol n u hu J χ μ)).mul
    (differentiable_longRawSymbol n (fun z k ν=>(u z k ν)⁻¹) hinv J χ⁻¹ μ)

lemma differentiable_continuedLaplacian (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedLaplacian n u (coordinatePerturb ν z) J χ) := by
  unfold continuedLaplacian complexLaplacian dispersion
  apply Differentiable.fun_sum
  intro μ _
  have ht:=differentiable_coordinatePerturb ν μ
  have hphase : Differentiable ℂ (fun z=>(u J μ)^2*Complex.exp (coordinatePerturb ν z μ/(2:ℂ)^J)*χ (step μ)):=by fun_prop
  have hz : ∀z : ℂ,(u J μ)^2*Complex.exp (coordinatePerturb ν z μ/(2:ℂ)^J)*χ (step μ)≠0 := by
    intro z
    have hu0 : u J μ≠0:=by have h:=hunit J μ;intro he;rw [he,norm_zero] at h;norm_num at h
    have hc : χ (step μ)≠0:=by have h:=AddChar.norm_apply χ (step μ);intro he;rw [he,norm_zero] at h;norm_num at h
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) (Complex.exp_ne_zero _)) hc
  exact ((differentiable_const (2:ℂ)).sub hphase).sub (hphase.inv hz)

/-- Holomorphy in each momentum coordinate on the same fixed disc at every depth. -/
theorem differentiableOn_continuedBareRemainder (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    DifferentiableOn ℂ (fun z=>continuedBareRemainder n u (coordinatePerturb ν z) J ψ μ)
      (Metric.ball 0 (1/4)) := by
  unfold continuedBareRemainder
  apply DifferentiableOn.fun_sum
  intro χ _
  by_cases hc : χ.val=principalChar n u J ψ
  · simp only [ite_eq_left hc]
    fun_prop
  · simp only [ite_eq_right hc]
    apply DifferentiableOn.mul
    · exact (differentiable_longPolarizedWeight n (fun z=>perturbedRoots u (coordinatePerturb ν z))
        (differentiable_perturbedRoots u ν) (fun z=>perturbedRoots_ne_zero u hunit _) J χ.val μ).differentiableOn
    · apply (differentiable_continuedLaplacian n u hunit J χ.val ν).differentiableOn.inv
      intro z hz
      have ht : ∀κ,‖coordinatePerturb ν z κ‖≤1/4 :=
        coordinatePerturb_norm (show ‖z‖≤1/4 from (show ‖z‖<1/4 by simpa only [Metric.mem_ball,dist_zero_right] using hz).le) ν
      have hg:=complex_nonprincipal_scaled_gap n u hunit hu ψ (coordinatePerturb ν z) ht J χ.val χ.property hc
      intro he
      change 4≤(4:ℝ)^J*(continuedLaplacian n u (coordinatePerturb ν z) J χ.val).re at hg
      rw [he,Complex.zero_re,mul_zero] at hg
      norm_num at hg


lemma differentiable_continuedNoise {n : ℕ} (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedNoise u (coordinatePerturb ν z) J ψ μ) := by
  have ht:=differentiable_coordinatePerturb ν μ
  unfold continuedNoise
  fun_prop

/-- The complete regular parameter is holomorphic in each momentum coordinate. -/
theorem differentiableOn_continuedRegularPart (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    DifferentiableOn ℂ (fun z=>continuedRegularPart n u (coordinatePerturb ν z) j ψ μ)
      (Metric.ball 0 (1/4)) := by
  exact (differentiable_continuedNoise u (j+1) ψ μ ν).differentiableOn.add
    (differentiableOn_continuedBareRemainder n u hunit hu (j+1) ψ μ ν)


def regularMajorant : ℝ:=Real.exp (5/4)/4+Real.exp (1/4)/3

lemma coordinatePerturb_zero (ν : Fin 4) : coordinatePerturb ν 0=0 := by
  funext μ
  simp [coordinatePerturb]

/-- Gaussian regular responses of every order, with explicit order dependence. -/
theorem continuedRegularPart_iteratedDeriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) (k : ℕ) :
    ‖iteratedDeriv k (fun z=>continuedRegularPart n u (coordinatePerturb ν z) j ψ μ) 0‖≤
      (k.factorial:ℝ)*regularMajorant*8^k := by
  have hb:=HolomorphicDiskBounds.iteratedDeriv_bound _ (by norm_num : (0:ℝ)<1/4)
    (differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν)
    (fun z hz=>continuedRegularPart_norm_le n u hunit hu _ (coordinatePerturb_norm hz ν) j ψ μ) k
  norm_num only [show (1/4:ℝ)/2=1/8 by ring] at hb
  simpa only [regularMajorant,one_div,inv_pow,div_inv_eq_mul] using hb

/-- Uniform first response throughout the inner disc. -/
theorem continuedRegularPart_deriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤1/8) :
    ‖deriv (fun w=>continuedRegularPart n u (coordinatePerturb ν w) j ψ μ) z‖≤16*regularMajorant := by
  have hb:=HolomorphicDiskBounds.deriv_bound _ (by norm_num : (0:ℝ)<1/4)
    (differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν)
    (fun z hz=>continuedRegularPart_norm_le n u hunit hu _ (coordinatePerturb_norm hz ν) j ψ μ)
    (show ‖z‖≤(1/4:ℝ)/2 by norm_num only [show (1/4:ℝ)/2=1/8 by ring];exact hz)
  dsimp only [regularMajorant]
  linarith

/-- Quantitative variation around the actual complete real parameter. -/
theorem continuedRegularPart_sub_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤1/8) :
    ‖continuedRegularPart n u (coordinatePerturb ν z) j ψ μ-fullRemainder n 4 u j ψ μ‖≤
      16*regularMajorant*‖z‖ := by
  have hb:=HolomorphicDiskBounds.variation_bound _ (by norm_num : (0:ℝ)<1/4)
    (differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν)
    (fun z hz=>continuedRegularPart_norm_le n u hunit hu _ (coordinatePerturb_norm hz ν) j ψ μ)
    (show ‖z‖≤(1/4:ℝ)/2 by norm_num only [show (1/4:ℝ)/2=1/8 by ring];exact hz)
  simp only [coordinatePerturb_zero,continuedRegularPart_zero n u hunit] at hb
  dsimp only [regularMajorant]
  convert hb using 1 <;> ring

/-! ## Complete pole-cleared precision and its physical dictionary -/

def continuedScaledLaplacian (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) : ℂ:=
  (4:ℂ)^J*continuedLaplacian n u t J (principalChar n u J ψ)

lemma continuedScaledLaplacian_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    continuedScaledLaplacian n u 0 J ψ=(scaledLaplacian n u J ψ:ℂ) := by
  rw [continuedScaledLaplacian,continuedLaplacian_zero n u hunit]
  exact (scaledLaplacian_eq n J u ψ).symm

/-- Uniform complex bound on the normalized principal dispersion. -/
theorem continuedScaledLaplacian_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    ‖continuedScaledLaplacian n u t J ψ‖≤81 := by
  let L:ℝ:=(2:ℝ)^J
  let v:=fun μ=>(u J μ)^2*principalChar n u J ψ (step μ)
  let z:=fun μ=>t μ/(2:ℂ)^J
  have hL : 0<L:=by dsimp [L];positivity
  have hLsq : L^2=(4:ℝ)^J:=by dsimp [L];rw [←pow_mul,Nat.mul_comm J 2,pow_mul];norm_num
  have hv (μ : Fin 4) : ‖v μ‖=1:=by dsimp only [v];rw [norm_mul,norm_pow,hunit,AddChar.norm_apply];norm_num
  have he (μ : Fin 4) : L*‖v μ-1‖≤8 := by
    have h:=scaledGradient_norm_le_eight n u hunit hu J ψ μ
    simpa only [scaledGradient,modeGradient,norm_mul,norm_pow,Complex.norm_ofNat,L,v] using h
  have hz (μ : Fin 4) : L*‖z μ‖≤1/4 := by
    dsimp only [z]
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    change L*(‖t μ‖/L)≤1/4
    rw [mul_div_cancel₀ _ hL.ne']
    exact ht μ
  have hterm (μ : Fin 4) : (4:ℝ)^J*‖dispersion (v μ)-dispersion (v μ*Complex.exp (z μ))‖≤33/8 := by
    have hb:=dispersion_exp_sub_norm_le (hv μ) (perturbation_norm_le t ht J μ)
    change ‖dispersion (v μ)-dispersion (v μ*Complex.exp (z μ))‖≤2*‖v μ-1‖*‖z μ‖+2*‖z μ‖^2 at hb
    have hm:=mul_le_mul_of_nonneg_left hb (sq_nonneg L)
    have hp:=mul_le_mul (he μ) (hz μ) (mul_nonneg hL.le (norm_nonneg (z μ))) (by norm_num : (0:ℝ)≤8)
    have hq:=pow_le_pow_left₀ (mul_nonneg hL.le (norm_nonneg (z μ))) (hz μ) 2
    rw [←hLsq]
    nlinarith
  have hdiff : ‖continuedScaledLaplacian n u 0 J ψ-continuedScaledLaplacian n u t J ψ‖≤33/2 := by
    have hid : continuedScaledLaplacian n u 0 J ψ-continuedScaledLaplacian n u t J ψ=
        (4:ℂ)^J*∑μ : Fin 4,(dispersion (v μ)-dispersion (v μ*Complex.exp (z μ))) := by
      unfold continuedScaledLaplacian continuedLaplacian complexLaplacian
      simp only [Pi.zero_apply,zero_div,Complex.exp_zero,mul_one]
      rw [←mul_sub,←sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro μ _
      dsimp only [v,z]
      congr 2
      ring
    rw [hid,norm_mul,norm_pow]
    norm_num only [Complex.norm_ofNat]
    calc
      _≤(4:ℝ)^J*∑μ : Fin 4,‖dispersion (v μ)-dispersion (v μ*Complex.exp (z μ))‖:=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _=∑μ : Fin 4,(4:ℝ)^J*‖dispersion (v μ)-dispersion (v μ*Complex.exp (z μ))‖:=by rw [mul_sum]
      _≤∑_ : Fin 4,(33/8:ℝ):=sum_le_sum (fun μ _=>hterm μ)
      _=33/2:=by norm_num
  have hzero : ‖continuedScaledLaplacian n u 0 J ψ‖≤64 := by
    rw [continuedScaledLaplacian_zero n u hunit,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (scaledLaplacian_bounds n u hunit hu J ψ).1]
    exact (scaledLaplacian_bounds n u hunit hu J ψ).2
  have hh : ‖continuedScaledLaplacian n u t J ψ‖≤
      ‖continuedScaledLaplacian n u 0 J ψ‖+‖continuedScaledLaplacian n u 0 J ψ-continuedScaledLaplacian n u t J ψ‖ := by
    calc
      _=‖continuedScaledLaplacian n u 0 J ψ-
          (continuedScaledLaplacian n u 0 J ψ-continuedScaledLaplacian n u t J ψ)‖:=by congr 1;ring
      _≤_:=norm_sub_le _ _
  linarith


def continuedMean (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  continuedFilter (fun k=>principalPhase n u k ψ μ) (t μ) J

def continuedPartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  continuedFilter (fun k=>(principalPhase n u k ψ μ)⁻¹) (-t μ) J

lemma continuedMean_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedMean n u 0 J ψ μ=principalMean n u J ψ μ := by
  rw [continuedMean,Pi.zero_apply,continuedFilter_zero]
  rfl

lemma continuedPartner_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedPartner n u 0 J ψ μ=star (principalMean n u J ψ μ) := by
  rw [continuedPartner,Pi.zero_apply,neg_zero,continuedFilter_zero,filter_inverse _
    (fun k=>principalPhase_norm n u hunit k ψ μ)]
  rfl

lemma continuedMean_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) {δ : ℝ} (hδ : 0≤δ) (ht : ∀μ,‖t μ‖≤δ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedMean n u t J ψ μ‖≤Real.exp δ ∧ ‖continuedPartner n u t J ψ μ‖≤Real.exp δ := by
  constructor
  · exact continuedFilter_norm_le _ (fun k=>principalPhase_norm n u hunit k ψ μ) hδ (ht μ) J
  · exact continuedFilter_norm_le _
      (fun k=>by rw [norm_inv,principalPhase_norm n u hunit k ψ μ,inv_one]) hδ (by simpa only [norm_neg] using ht μ) J

lemma differentiable_continuedMean (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedMean n u (coordinatePerturb ν z) J ψ μ) := by
  exact (differentiable_continuedFilter _ J).comp (differentiable_coordinatePerturb ν μ)

lemma differentiable_continuedPartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedPartner n u (coordinatePerturb ν z) J ψ μ) := by
  exact (differentiable_continuedFilter _ J).comp (differentiable_coordinatePerturb ν μ).neg

def filterRadius : ℝ:=HolomorphicDiskBounds.nonzeroRadius (1/4) (Real.exp (1/4)) (1/2)

lemma filterRadius_pos : 0<filterRadius :=
  HolomorphicDiskBounds.nonzeroRadius_pos (by norm_num) (Real.exp_pos _) (by norm_num)

lemma continuedMean_norm_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤filterRadius) :
    1/4≤‖continuedMean n u (coordinatePerturb ν z) J ψ μ‖ ∧
      1/4≤‖continuedPartner n u (coordinatePerturb ν z) J ψ μ‖ := by
  have hbase : 1/2≤‖principalMean n u J ψ μ‖ := by
    nlinarith [(principalMean_sq_bounds n u hunit hu J ψ μ).1,norm_nonneg (principalMean n u J ψ μ)]
  constructor
  · have hb:=HolomorphicDiskBounds.norm_ge_half _ (by norm_num : (0:ℝ)<1/4)
      (Real.exp_pos (1/4)) (by norm_num : (0:ℝ)<1/2)
      (differentiable_continuedMean n u J ψ μ ν).differentiableOn
      (fun w hw=>(continuedMean_norm_le n u hunit _ (by norm_num : (0:ℝ)≤1/4) (coordinatePerturb_norm hw ν) J ψ μ).1)
      (show 1/2≤‖continuedMean n u (coordinatePerturb ν 0) J ψ μ‖ by rw [coordinatePerturb_zero,continuedMean_zero];exact hbase)
      hz
    norm_num only [show (1/2:ℝ)/2=1/4 by ring] at hb
    exact hb
  · have hb:=HolomorphicDiskBounds.norm_ge_half _ (by norm_num : (0:ℝ)<1/4)
      (Real.exp_pos (1/4)) (by norm_num : (0:ℝ)<1/2)
      (differentiable_continuedPartner n u J ψ μ ν).differentiableOn
      (fun w hw=>(continuedMean_norm_le n u hunit _ (by norm_num : (0:ℝ)≤1/4) (coordinatePerturb_norm hw ν) J ψ μ).2)
      (show 1/2≤‖continuedPartner n u (coordinatePerturb ν 0) J ψ μ‖ by
        rw [coordinatePerturb_zero,continuedPartner_zero n u hunit,norm_star];exact hbase)
      hz
    norm_num only [show (1/2:ℝ)/2=1/4 by ring] at hb
    exact hb

def continuedCellFilter (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) : ℂ:=
  ∏μ : Fin 4,continuedMean n u t J ψ μ*continuedPartner n u t J ψ μ

lemma continuedMean_pair_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedMean n u 0 J ψ μ*continuedPartner n u 0 J ψ μ=((‖principalMean n u J ψ μ‖^2:ℝ):ℂ) := by
  rw [continuedMean_zero,continuedPartner_zero n u hunit,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma continuedCellFilter_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    continuedCellFilter n u 0 J ψ=(cellFilter n u J ψ:ℂ) := by
  simp only [continuedCellFilter,continuedMean_pair_zero n u hunit]
  rw [←Complex.ofReal_prod]
  rfl

lemma continuedCellFilter_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) {δ : ℝ} (hδ : 0≤δ) (ht : ∀μ,‖t μ‖≤δ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) : ‖continuedCellFilter n u t J ψ‖≤(Real.exp δ)^8 := by
  rw [continuedCellFilter,norm_prod]
  calc
    _≤∏_ : Fin 4,(Real.exp δ)^2:=prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun μ _=>by
      rw [norm_mul,pow_two]
      exact mul_le_mul (continuedMean_norm_le n u hunit t hδ ht J ψ μ).1
        (continuedMean_norm_le n u hunit t hδ ht J ψ μ).2 (norm_nonneg _) (Real.exp_nonneg _))
    _=(Real.exp δ)^8:=by norm_num [←pow_mul]

lemma differentiable_continuedCellFilter (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedCellFilter n u (coordinatePerturb ν z) J ψ) := by
  apply Differentiable.fun_finsetProd
  intro μ _
  exact (differentiable_continuedMean n u J ψ μ ν).mul (differentiable_continuedPartner n u J ψ μ ν)

lemma continuedCellFilter_norm_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤filterRadius) :
    1/65536≤‖continuedCellFilter n u (coordinatePerturb ν z) J ψ‖ := by
  rw [continuedCellFilter,norm_prod]
  have hb : (∏_ : Fin 4,(1/16:ℝ))≤∏μ : Fin 4,
      ‖continuedMean n u (coordinatePerturb ν z) J ψ μ*continuedPartner n u (coordinatePerturb ν z) J ψ μ‖ := by
    apply prod_le_prod₀ (fun _ _=>by norm_num)
    intro μ _
    rw [norm_mul]
    have h:=continuedMean_norm_lower n u hunit hu J ψ μ ν hz
    have hp:=mul_le_mul h.1 h.2 (by norm_num : (0:ℝ)≤1/4) (norm_nonneg _)
    norm_num at hp
    exact hp
  norm_num only [prod_const,card_univ,Fintype.card_fin] at hb
  exact hb


def continuedDiagonal (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  continuedCellFilter n u t (j+1) ψ*(continuedMean n u t (j+1) ψ μ*continuedPartner n u t (j+1) ψ μ)+
    continuedScaledLaplacian n u t (j+1) ψ*continuedRegularPart n u t j ψ μ

def diagonalMajorant : ℝ:=(Real.exp (1/4))^10+81*regularMajorant

lemma regularMajorant_pos : 0<regularMajorant := by unfold regularMajorant;positivity
lemma diagonalMajorant_pos : 0<diagonalMajorant := by
  unfold diagonalMajorant
  have h:=regularMajorant_pos
  positivity

lemma continuedDiagonal_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedDiagonal n u t j ψ μ‖≤diagonalMajorant := by
  have hc:=continuedCellFilter_norm_le n u hunit t (by norm_num : (0:ℝ)≤1/4) ht (j+1) ψ
  have hf:=continuedMean_norm_le n u hunit t (by norm_num : (0:ℝ)≤1/4) ht (j+1) ψ μ
  have hp : ‖continuedCellFilter n u t (j+1) ψ*(continuedMean n u t (j+1) ψ μ*continuedPartner n u t (j+1) ψ μ)‖≤(Real.exp (1/4))^10 := by
    rw [norm_mul,norm_mul]
    have hh:=mul_le_mul hc (mul_le_mul hf.1 hf.2 (norm_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : (0:ℝ)≤(Real.exp (1/4))^8)
    refine hh.trans_eq ?_
    ring
  have hr:=continuedScaledLaplacian_norm_le n u hunit hu t ht (j+1) ψ
  have hb:=continuedRegularPart_norm_le n u hunit hu t ht j ψ μ
  have hq : ‖continuedScaledLaplacian n u t (j+1) ψ*continuedRegularPart n u t j ψ μ‖≤81*regularMajorant := by
    rw [norm_mul]
    exact mul_le_mul hr hb (norm_nonneg _) (by norm_num : (0:ℝ)≤81)
  exact (norm_add_le _ _).trans (add_le_add hp hq)

lemma differentiable_continuedScaledLaplacian (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedScaledLaplacian n u (coordinatePerturb ν z) J ψ) := by
  exact (differentiable_const ((4:ℂ)^J)).mul (differentiable_continuedLaplacian n u hunit J _ ν)

lemma differentiableOn_continuedDiagonal (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    DifferentiableOn ℂ (fun z=>continuedDiagonal n u (coordinatePerturb ν z) j ψ μ) (Metric.ball 0 (1/4)) := by
  exact ((differentiable_continuedCellFilter n u (j+1) ψ ν).mul
    ((differentiable_continuedMean n u (j+1) ψ μ ν).mul (differentiable_continuedPartner n u (j+1) ψ μ ν))).differentiableOn.add
    ((differentiable_continuedScaledLaplacian n u hunit (j+1) ψ ν).differentiableOn.mul
      (differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν))

lemma continuedDiagonal_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedDiagonal n u 0 j ψ μ=(clearedDiagonal n u j ψ μ:ℂ) := by
  rw [continuedDiagonal,continuedCellFilter_zero n u hunit,continuedMean_pair_zero n u hunit,
    continuedScaledLaplacian_zero n u hunit,continuedRegularPart_zero n u hunit,
    fullRemainder_eq_real n u hunit hu]
  simp only [clearedDiagonal,Complex.ofReal_add,Complex.ofReal_mul]

def diagonalRadius : ℝ:=HolomorphicDiskBounds.nonzeroRadius (1/4) diagonalMajorant (1/1024)

lemma diagonalRadius_pos : 0<diagonalRadius :=
  HolomorphicDiskBounds.nonzeroRadius_pos (by norm_num) diagonalMajorant_pos (by norm_num)

/-- The diagonal denominators stay nonzero on one explicit depth-independent disc. -/
theorem continuedDiagonal_norm_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤diagonalRadius) :
    1/2048≤‖continuedDiagonal n u (coordinatePerturb ν z) j ψ μ‖ := by
  have hh:=(clearedDiagonal_bounds n u hunit hu j ψ μ).1
  have hb:=HolomorphicDiskBounds.norm_ge_half _ (by norm_num : (0:ℝ)<1/4)
    diagonalMajorant_pos (by norm_num : (0:ℝ)<1/1024)
    (differentiableOn_continuedDiagonal n u hunit hu j ψ μ ν)
    (fun w hw=>continuedDiagonal_norm_le n u hunit hu _ (coordinatePerturb_norm hw ν) j ψ μ)
    (show 1/1024≤‖continuedDiagonal n u (coordinatePerturb ν 0) j ψ μ‖ by
      rw [coordinatePerturb_zero,continuedDiagonal_zero n u hunit hu,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) hh)]
      exact hh)
    hz
  norm_num only [show (1/1024:ℝ)/2=1/2048 by ring] at hb
  exact hb


def continuedLinkGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  rescaledGradient (fun k=>principalPhase n u k ψ μ) (t μ) J

def continuedGradientPartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  rescaledGradient (fun k=>(principalPhase n u k ψ μ)⁻¹) (-t μ) J

lemma continuedLinkGradient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedLinkGradient n u 0 J ψ μ=scaledGradient n u J ψ μ := by
  rw [continuedLinkGradient,Pi.zero_apply,rescaledGradient_zero]
  rfl

lemma continuedGradientPartner_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedGradientPartner n u 0 J ψ μ=star (scaledGradient n u J ψ μ) := by
  rw [continuedGradientPartner,Pi.zero_apply,neg_zero,rescaledGradient_inverse_zero _
    (fun k=>principalPhase_norm n u hunit k ψ μ),rescaledGradient_zero]
  rfl

lemma continuedGradient_pair_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedLinkGradient n u 0 J ψ μ*continuedGradientPartner n u 0 J ψ μ=((‖scaledGradient n u J ψ μ‖^2:ℝ):ℂ) := by
  rw [continuedLinkGradient_zero,continuedGradientPartner_zero n u hunit,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma continuedGradient_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedLinkGradient n u t J ψ μ‖≤9 ∧ ‖continuedGradientPartner n u t J ψ μ‖≤9 := by
  have hbase:=scaledGradient_norm_le_eight n u hunit hu J ψ μ
  have hvar:=rescaledGradient_variation (fun k=>principalPhase n u k ψ μ)
    (fun k=>principalPhase_norm n u hunit k ψ μ) (show ‖t μ‖≤1 by linarith [ht μ]) J
  have hv : ‖continuedLinkGradient n u t J ψ μ-continuedLinkGradient n u 0 J ψ μ‖≤2*‖t μ‖:=hvar
  rw [continuedLinkGradient_zero] at hv
  have hsub:=norm_sub_norm_le (continuedLinkGradient n u t J ψ μ) (scaledGradient n u J ψ μ)
  have hvar':=rescaledGradient_variation (fun k=>(principalPhase n u k ψ μ)⁻¹)
    (fun k=>by rw [norm_inv,principalPhase_norm n u hunit k ψ μ,inv_one])
    (show ‖-t μ‖≤1 by rw [norm_neg];linarith [ht μ]) J
  have hv' : ‖continuedGradientPartner n u t J ψ μ-continuedGradientPartner n u 0 J ψ μ‖≤2*‖t μ‖:=by simpa only [continuedGradientPartner,Pi.zero_apply,neg_zero,norm_neg] using hvar'
  rw [continuedGradientPartner_zero n u hunit] at hv'
  have hsub':=norm_sub_norm_le (continuedGradientPartner n u t J ψ μ) (star (scaledGradient n u J ψ μ))
  rw [norm_star] at hsub'
  constructor <;> nlinarith [ht μ]

lemma differentiable_continuedLinkGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedLinkGradient n u (coordinatePerturb ν z) J ψ μ) :=
  (differentiable_rescaledGradient _ J).comp (differentiable_coordinatePerturb ν μ)

lemma differentiable_continuedGradientPartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedGradientPartner n u (coordinatePerturb ν z) J ψ μ) :=
  (differentiable_rescaledGradient _ J).comp (differentiable_coordinatePerturb ν μ).neg

def referenceRadius : ℝ:=min filterRadius diagonalRadius

lemma referenceRadius_pos : 0<referenceRadius:=lt_min filterRadius_pos diagonalRadius_pos
lemma referenceRadius_le_eighth : referenceRadius≤1/8 := by
  have hh:=HolomorphicDiskBounds.nonzeroRadius_le_half (1/4) diagonalMajorant (1/1024)
  have hm : referenceRadius≤diagonalRadius:=min_le_right _ _
  change diagonalRadius≤(1/4:ℝ)/2 at hh
  linarith

def continuedGaugeFactor (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) : ℂ:=
  (1-∑μ : Fin 4,continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ*
    continuedRegularPart n u t j ψ μ/continuedDiagonal n u t j ψ μ)/continuedCellFilter n u t (j+1) ψ

lemma continuedGaugeFactor_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    continuedGaugeFactor n u 0 j ψ=(clearedGaugeFactor n u j ψ:ℂ) := by
  simp only [continuedGaugeFactor,continuedGradient_pair_zero n u hunit,
    continuedRegularPart_zero n u hunit,fullRemainder_eq_real n u hunit hu,
    continuedDiagonal_zero n u hunit hu,continuedCellFilter_zero n u hunit]
  simp only [clearedGaugeFactor,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_sum,Complex.ofReal_mul]


lemma continuedDiagonal_inv_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤referenceRadius) :
    ‖(continuedDiagonal n u (coordinatePerturb ν z) j ψ μ)⁻¹‖≤2048 := by
  have hh:=continuedDiagonal_norm_lower n u hunit hu j ψ μ ν (hz.trans (min_le_right _ _))
  have hp : 0<‖continuedDiagonal n u (coordinatePerturb ν z) j ψ μ‖:=lt_of_lt_of_le (by norm_num) hh
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hp).mpr
  nlinarith

lemma continuedCellFilter_inv_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤referenceRadius) :
    ‖(continuedCellFilter n u (coordinatePerturb ν z) J ψ)⁻¹‖≤65536 := by
  have hh:=continuedCellFilter_norm_lower n u hunit hu J ψ ν (hz.trans (min_le_left _ _))
  have hp : 0<‖continuedCellFilter n u (coordinatePerturb ν z) J ψ‖:=lt_of_lt_of_le (by norm_num) hh
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hp).mpr
  nlinarith

def gaugeMajorant : ℝ:=65536*(1+663552*regularMajorant)
lemma gaugeMajorant_pos : 0<gaugeMajorant := by
  unfold gaugeMajorant
  have h:=regularMajorant_pos
  positivity

lemma continuedGaugeFactor_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤referenceRadius) :
    ‖continuedGaugeFactor n u (coordinatePerturb ν z) j ψ‖≤gaugeMajorant := by
  let t:=coordinatePerturb ν z
  have hzq : ‖z‖≤1/4:=by have h:=hz.trans referenceRadius_le_eighth;linarith
  have ht : ∀μ,‖t μ‖≤1/4:=coordinatePerturb_norm hzq ν
  have hM : 0≤regularMajorant:=regularMajorant_pos.le
  have hterm (μ : Fin 4) :
      ‖continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ*
        continuedRegularPart n u t j ψ μ/continuedDiagonal n u t j ψ μ‖≤81*regularMajorant*2048 := by
    have hg:=continuedGradient_norm_le n u hunit hu t ht (j+1) ψ μ
    have hb:=continuedRegularPart_norm_le n u hunit hu t ht j ψ μ
    have hi:=continuedDiagonal_inv_norm_le n u hunit hu j ψ μ ν hz
    rw [div_eq_mul_inv,norm_mul,norm_mul,norm_mul]
    have hgg : ‖continuedLinkGradient n u t (j+1) ψ μ‖*‖continuedGradientPartner n u t (j+1) ψ μ‖≤81 := by
      have hh:=mul_le_mul hg.1 hg.2 (norm_nonneg (continuedGradientPartner n u t (j+1) ψ μ)) (by norm_num : (0:ℝ)≤9)
      nlinarith
    exact mul_le_mul (mul_le_mul hgg hb (norm_nonneg _) (by norm_num)) hi
      (norm_nonneg _) (mul_nonneg (by norm_num) hM)
  have hsum : ‖∑μ : Fin 4,continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ*
        continuedRegularPart n u t j ψ μ/continuedDiagonal n u t j ψ μ‖≤663552*regularMajorant := by
    calc
      _≤∑μ : Fin 4,‖continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ*
          continuedRegularPart n u t j ψ μ/continuedDiagonal n u t j ψ μ‖:=norm_sum_le _ _
      _≤∑_ : Fin 4,(81*regularMajorant*2048):=sum_le_sum (fun μ _=>hterm μ)
      _=663552*regularMajorant:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have houter : ‖1-∑μ : Fin 4,continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ*
        continuedRegularPart n u t j ψ μ/continuedDiagonal n u t j ψ μ‖≤1+663552*regularMajorant := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  rw [continuedGaugeFactor,div_eq_mul_inv,norm_mul]
  have hc:=continuedCellFilter_inv_norm_le n u hunit hu (j+1) ψ ν hz
  have hh:=mul_le_mul houter hc (norm_nonneg _) (show 0≤1+663552*regularMajorant by positivity)
  exact hh.trans_eq (by unfold gaugeMajorant;ring)

private lemma referenceRadius_subset : Metric.ball (0:ℂ) referenceRadius⊆Metric.ball 0 (1/4) := by
  intro z hz
  have hz' : ‖z‖<referenceRadius:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  simp only [Metric.mem_ball,dist_zero_right]
  linarith [referenceRadius_le_eighth]

lemma differentiableOn_continuedGaugeFactor (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) :
    DifferentiableOn ℂ (fun z=>continuedGaugeFactor n u (coordinatePerturb ν z) j ψ) (Metric.ball 0 referenceRadius) := by
  have hden (μ : Fin 4) : DifferentiableOn ℂ (fun z=>continuedDiagonal n u (coordinatePerturb ν z) j ψ μ) (Metric.ball 0 referenceRadius):=
    (differentiableOn_continuedDiagonal n u hunit hu j ψ μ ν).mono referenceRadius_subset
  have hdn (μ : Fin 4) (z : ℂ) (hz : z∈Metric.ball 0 referenceRadius) :
      continuedDiagonal n u (coordinatePerturb ν z) j ψ μ≠0 := by
    have hh : ‖z‖≤referenceRadius:=by exact (show ‖z‖<referenceRadius by simpa only [Metric.mem_ball,dist_zero_right] using hz).le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedDiagonal_norm_lower n u hunit hu j ψ μ ν (hh.trans (min_le_right _ _))))
  have hterms (μ : Fin 4) : DifferentiableOn ℂ (fun z=>continuedLinkGradient n u (coordinatePerturb ν z) (j+1) ψ μ*
      continuedGradientPartner n u (coordinatePerturb ν z) (j+1) ψ μ*
      continuedRegularPart n u (coordinatePerturb ν z) j ψ μ/continuedDiagonal n u (coordinatePerturb ν z) j ψ μ)
      (Metric.ball 0 referenceRadius) :=
    (((differentiable_continuedLinkGradient n u (j+1) ψ μ ν).mul
      (differentiable_continuedGradientPartner n u (j+1) ψ μ ν)).differentiableOn.mul
        ((differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν).mono referenceRadius_subset)).div (hden μ) (hdn μ)
  have hdiv {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 referenceRadius))
      (hg : DifferentiableOn ℂ g (Metric.ball 0 referenceRadius))
      (hne : ∀ z ∈ Metric.ball 0 referenceRadius, g z ≠ 0) :
      DifferentiableOn ℂ (fun z => f z / g z) (Metric.ball 0 referenceRadius) := hf.div hg hne
  unfold continuedGaugeFactor
  refine hdiv ?_ ?_ ?_
  · exact (differentiable_const (1:ℂ)).differentiableOn.sub (DifferentiableOn.fun_sum (fun μ _=>hterms μ))
  · exact (differentiable_continuedCellFilter n u (j+1) ψ ν).differentiableOn
  · intro z hz
    have hh : ‖z‖≤referenceRadius:=by exact (show ‖z‖<referenceRadius by simpa only [Metric.mem_ball,dist_zero_right] using hz).le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedCellFilter_norm_lower n u hunit hu (j+1) ψ ν (hh.trans (min_le_left _ _))))

def precisionRadius : ℝ:=HolomorphicDiskBounds.nonzeroRadius referenceRadius gaugeMajorant (1/132)

lemma precisionRadius_pos : 0<precisionRadius :=
  HolomorphicDiskBounds.nonzeroRadius_pos referenceRadius_pos gaugeMajorant_pos (by norm_num)

lemma precisionRadius_le_reference : precisionRadius≤referenceRadius := by
  have h:=HolomorphicDiskBounds.nonzeroRadius_le_half referenceRadius gaugeMajorant (1/132)
  change precisionRadius≤referenceRadius/2 at h
  linarith [referenceRadius_pos]

/-- The remaining gauge denominator stays nonzero at the same rate for all depths. -/
theorem continuedGaugeFactor_norm_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤precisionRadius) :
    1/264≤‖continuedGaugeFactor n u (coordinatePerturb ν z) j ψ‖ := by
  have hh:=(clearedGaugeFactor_bounds n u hunit hu j ψ).1
  have hb:=HolomorphicDiskBounds.norm_ge_half _ referenceRadius_pos gaugeMajorant_pos (by norm_num : (0:ℝ)<1/132)
    (differentiableOn_continuedGaugeFactor n u hunit hu j ψ ν)
    (fun w hw=>continuedGaugeFactor_norm_le n u hunit hu j ψ ν hw)
    (show 1/132≤‖continuedGaugeFactor n u (coordinatePerturb ν 0) j ψ‖ by
      rw [coordinatePerturb_zero,continuedGaugeFactor_zero n u hunit hu,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) hh)]
      exact hh)
    hz
  norm_num only [show (1/132:ℝ)/2=1/264 by ring] at hb
  exact hb


def continuedCoarseGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=principalPhase n u 0 ψ μ*Complex.exp (t μ)-1

def continuedCoarsePartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=(principalPhase n u 0 ψ μ)⁻¹*Complex.exp (-t μ)-1

lemma continuedCoarseGradient_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedCoarseGradient n u 0 ψ μ=modeGradient (fun κ=>(u 0 κ)^2) ψ μ := by
  simp only [continuedCoarseGradient,Pi.zero_apply,Complex.exp_zero,mul_one]
  rfl

lemma continuedCoarsePartner_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedCoarsePartner n u 0 ψ μ=star (modeGradient (fun κ=>(u 0 κ)^2) ψ μ) := by
  simp only [continuedCoarsePartner,Pi.zero_apply,neg_zero,Complex.exp_zero,mul_one]
  rw [Complex.inv_eq_conj (principalPhase_norm n u hunit 0 ψ μ)]
  simp only [modeGradient,principalPhase,principalChar,Complex.star_def,map_sub,map_one]
  rfl

private lemma unit_exponential_gradient_norm {v t : ℂ} (hv : ‖v‖=1) (ht : ‖t‖≤1/4) :
    ‖v*Complex.exp t-1‖≤3 := by
  have hid : v*Complex.exp t-1=(v-1)+v*(Complex.exp t-1) := by ring
  have hb:=Complex.norm_exp_sub_one_le (show ‖t‖≤1 by linarith)
  have hvb : ‖v-1‖≤2:=by have h:=norm_sub_le v (1:ℂ);rw [hv,norm_one] at h;norm_num at h;exact h
  rw [hid]
  have hh:=norm_add_le (v-1) (v*(Complex.exp t-1))
  rw [norm_mul,hv,one_mul] at hh
  linarith

lemma continuedCoarseGradient_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (ht : ∀μ,‖t μ‖≤1/4) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖continuedCoarseGradient n u t ψ μ‖≤3 ∧ ‖continuedCoarsePartner n u t ψ μ‖≤3 := by
  constructor
  · exact unit_exponential_gradient_norm (principalPhase_norm n u hunit 0 ψ μ) (ht μ)
  · exact unit_exponential_gradient_norm (by rw [norm_inv,principalPhase_norm n u hunit 0 ψ μ,inv_one])
      (by simpa only [norm_neg] using ht μ)

lemma differentiable_continuedCoarseGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedCoarseGradient n u (coordinatePerturb ν z) ψ μ) := by
  have ht:=differentiable_coordinatePerturb ν μ
  unfold continuedCoarseGradient
  fun_prop

lemma differentiable_continuedCoarsePartner (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    Differentiable ℂ (fun z=>continuedCoarsePartner n u (coordinatePerturb ν z) ψ μ) := by
  have ht:=differentiable_coordinatePerturb ν μ
  unfold continuedCoarsePartner
  fun_prop

lemma continuedGaugeFactor_inv_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤precisionRadius) :
    ‖(continuedGaugeFactor n u (coordinatePerturb ν z) j ψ)⁻¹‖≤264 := by
  have hh:=continuedGaugeFactor_norm_lower n u hunit hu j ψ ν hz
  have hp : 0<‖continuedGaugeFactor n u (coordinatePerturb ν z) j ψ‖:=lt_of_lt_of_le (by norm_num) hh
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hp).mpr
  nlinarith

def continuedPrecision (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) : Matrix (Fin 4) (Fin 4) ℂ:=
  Matrix.diagonal (fun μ=>continuedScaledLaplacian n u t (j+1) ψ/continuedDiagonal n u t j ψ μ)-
    Matrix.of (fun μ κ=>(continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*
      (continuedGaugeFactor n u t j ψ)⁻¹*(continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ))

lemma continuedPrecision_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    continuedPrecision n u 0 j ψ=clearedPrecision n u j ψ := by
  simp only [continuedPrecision,continuedScaledLaplacian_zero n u hunit,continuedDiagonal_zero n u hunit hu,
    continuedCoarseGradient_zero,continuedCoarsePartner_zero n u hunit,continuedGaugeFactor_zero n u hunit hu,
    clearedPrecision]

/-- Uniform boundedness of the explicit pole-cleared expression on one fixed disc. -/
theorem continuedPrecision_entry_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν μ κ : Fin 4) {z : ℂ} (hz : ‖z‖≤precisionRadius) :
    ‖continuedPrecision n u (coordinatePerturb ν z) j ψ μ κ‖≤10^10 := by
  let t:=coordinatePerturb ν z
  have hzr:=hz.trans precisionRadius_le_reference
  have hzq : ‖z‖≤1/4:=by have h:=hzr.trans referenceRadius_le_eighth;linarith
  have ht : ∀ι,‖t ι‖≤1/4:=coordinatePerturb_norm hzq ν
  have hr:=continuedScaledLaplacian_norm_le n u hunit hu t ht (j+1) ψ
  have hhi (ι : Fin 4) : ‖(continuedDiagonal n u t j ψ ι)⁻¹‖≤2048:=
    continuedDiagonal_inv_norm_le n u hunit hu j ψ ι ν hzr
  have ha:=continuedGaugeFactor_inv_norm_le n u hunit hu j ψ ν hz
  have hd (ι : Fin 4) :=continuedCoarseGradient_norm_le n u hunit t ht ψ ι
  have hq (ι : Fin 4) : ‖continuedCoarseGradient n u t ψ ι/continuedDiagonal n u t j ψ ι‖≤6144 ∧
      ‖continuedCoarsePartner n u t ψ ι/continuedDiagonal n u t j ψ ι‖≤6144 := by
    constructor
    · rw [div_eq_mul_inv,norm_mul]
      have h:=mul_le_mul (hd ι).1 (hhi ι) (norm_nonneg _) (by norm_num : (0:ℝ)≤3)
      norm_num at h
      simpa only [norm_inv] using h
    · rw [div_eq_mul_inv,norm_mul]
      have h:=mul_le_mul (hd ι).2 (hhi ι) (norm_nonneg _) (by norm_num : (0:ℝ)≤3)
      norm_num at h
      simpa only [norm_inv] using h
  have hdiag : ‖Matrix.diagonal (fun ι=>continuedScaledLaplacian n u t (j+1) ψ/continuedDiagonal n u t j ψ ι) μ κ‖≤128*2048 := by
    by_cases hmk : μ=κ
    · subst κ
      rw [Matrix.diagonal_apply_eq,div_eq_mul_inv,norm_mul]
      exact mul_le_mul (hr.trans (by norm_num)) (hhi μ) (norm_nonneg _) (by norm_num)
    · rw [Matrix.diagonal_apply_ne _ hmk,norm_zero]
      norm_num
  have houter : ‖(continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*
      (continuedGaugeFactor n u t j ψ)⁻¹*(continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ)‖≤6144*264*6144 := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hq μ).1 ha (norm_nonneg _) (by norm_num)) (hq κ).2 (norm_nonneg _) (by norm_num)
  have hh:=norm_sub_le (Matrix.diagonal (fun ι=>continuedScaledLaplacian n u t (j+1) ψ/continuedDiagonal n u t j ψ ι) μ κ)
    ((continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*
      (continuedGaugeFactor n u t j ψ)⁻¹*(continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ))
  change ‖continuedPrecision n u t j ψ μ κ‖≤_
  change ‖Matrix.diagonal (fun ι=>continuedScaledLaplacian n u t (j+1) ψ/continuedDiagonal n u t j ψ ι) μ κ-
    (continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*
      (continuedGaugeFactor n u t j ψ)⁻¹*(continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ)‖≤_
  nlinarith

private lemma precisionRadius_subset : Metric.ball (0:ℂ) precisionRadius⊆Metric.ball 0 referenceRadius := by
  intro z hz
  have hz' : ‖z‖<precisionRadius:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  simp only [Metric.mem_ball,dist_zero_right]
  exact hz'.trans_le precisionRadius_le_reference

/-- Holomorphy of every pole-cleared entry, without division by the massless scalar. -/
theorem differentiableOn_continuedPrecision (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν μ κ : Fin 4) :
    DifferentiableOn ℂ (fun z=>continuedPrecision n u (coordinatePerturb ν z) j ψ μ κ) (Metric.ball 0 precisionRadius) := by
  have hs : Metric.ball (0:ℂ) precisionRadius⊆Metric.ball 0 (1/4):=precisionRadius_subset.trans referenceRadius_subset
  have hd (ι : Fin 4) : DifferentiableOn ℂ (fun z=>continuedDiagonal n u (coordinatePerturb ν z) j ψ ι) (Metric.ball 0 precisionRadius):=
    (differentiableOn_continuedDiagonal n u hunit hu j ψ ι ν).mono hs
  have hdn (ι : Fin 4) (z : ℂ) (hz : z∈Metric.ball 0 precisionRadius) :
      continuedDiagonal n u (coordinatePerturb ν z) j ψ ι≠0 := by
    have hh : ‖z‖≤referenceRadius:=(show ‖z‖<precisionRadius by simpa only [Metric.mem_ball,dist_zero_right] using hz).le.trans precisionRadius_le_reference
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedDiagonal_norm_lower n u hunit hu j ψ ι ν (hh.trans (min_le_right _ _))))
  have had : DifferentiableOn ℂ (fun z=>continuedGaugeFactor n u (coordinatePerturb ν z) j ψ) (Metric.ball 0 precisionRadius):=
    (differentiableOn_continuedGaugeFactor n u hunit hu j ψ ν).mono precisionRadius_subset
  have han (z : ℂ) (hz : z∈Metric.ball 0 precisionRadius) : continuedGaugeFactor n u (coordinatePerturb ν z) j ψ≠0 := by
    have hh : ‖z‖≤precisionRadius:=(show ‖z‖<precisionRadius by simpa only [Metric.mem_ball,dist_zero_right] using hz).le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (continuedGaugeFactor_norm_lower n u hunit hu j ψ ν hh))
  have hplus : DifferentiableOn ℂ (fun z=>continuedCoarseGradient n u (coordinatePerturb ν z) ψ μ/
      continuedDiagonal n u (coordinatePerturb ν z) j ψ μ) (Metric.ball 0 precisionRadius) :=
    (differentiable_continuedCoarseGradient n u ψ μ ν).differentiableOn.div (hd μ) (hdn μ)
  have hminus : DifferentiableOn ℂ (fun z=>continuedCoarsePartner n u (coordinatePerturb ν z) ψ κ/
      continuedDiagonal n u (coordinatePerturb ν z) j ψ κ) (Metric.ball 0 precisionRadius) :=
    (differentiable_continuedCoarsePartner n u ψ κ ν).differentiableOn.div (hd κ) (hdn κ)
  have hout:= (hplus.mul (had.inv han)).mul hminus
  have hdiag : DifferentiableOn ℂ (fun z=>Matrix.diagonal (fun ι=>continuedScaledLaplacian n u (coordinatePerturb ν z) (j+1) ψ/
      continuedDiagonal n u (coordinatePerturb ν z) j ψ ι) μ κ) (Metric.ball 0 precisionRadius) := by
    by_cases hmk : μ=κ
    · subst κ
      simp only [Matrix.diagonal_apply_eq]
      exact (differentiable_continuedScaledLaplacian n u hunit (j+1) ψ ν).differentiableOn.div (hd μ) (hdn μ)
    · simp only [Matrix.diagonal_apply_ne _ hmk]
      change DifferentiableOn ℂ (fun _ : ℂ=>(0:ℂ)) (Metric.ball 0 precisionRadius)
      exact (differentiable_const (0:ℂ)).differentiableOn
  exact hdiag.sub hout

/-- Explicit order dependence for the continued pole-cleared matrix entries. -/
theorem continuedPrecision_iteratedDeriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν μ κ : Fin 4) (k : ℕ) :
    ‖iteratedDeriv k (fun z=>continuedPrecision n u (coordinatePerturb ν z) j ψ μ κ) 0‖≤
      (k.factorial:ℝ)*10^10/(precisionRadius/2)^k :=
  HolomorphicDiskBounds.iteratedDeriv_bound _ precisionRadius_pos
    (differentiableOn_continuedPrecision n u hunit hu j ψ ν μ κ)
    (fun _ hz=>continuedPrecision_entry_norm_le n u hunit hu j ψ ν μ κ hz) k


lemma continuedMean_gradient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedMean n u t J ψ μ*continuedLinkGradient n u t J ψ μ=continuedCoarseGradient n u t ψ μ :=
  continuedFilter_mul_rescaledGradient (fun k => principalPhase n u k ψ μ)
    (fun k => principalPhase_square n u hu k ψ μ) (t μ) J

lemma continuedPartner_gradient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedPartner n u t J ψ μ*continuedGradientPartner n u t J ψ μ=continuedCoarsePartner n u t ψ μ := by
  apply continuedFilter_mul_rescaledGradient
  intro k
  rw [inv_pow,principalPhase_square n u hu k ψ μ]

lemma continuedScaledLaplacian_eq_gradientPair (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (t : Fin 4 → ℂ) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    continuedScaledLaplacian n u t J ψ=∑μ : Fin 4,
      continuedLinkGradient n u t J ψ μ*continuedGradientPartner n u t J ψ μ := by
  rw [continuedScaledLaplacian,continuedLaplacian,complexLaplacian,mul_sum]
  apply sum_congr rfl
  intro μ _
  let q:=fun k=>principalPhase n u k ψ μ
  have hp : (u J μ)^2*Complex.exp (t μ/(2:ℂ)^J)*principalChar n u J ψ (step μ)=perturbedPhase q (t μ) J := by
    dsimp only [q,perturbedPhase,principalPhase]
    ring
  rw [hp]
  change (4:ℂ)^J*dispersion (perturbedPhase q (t μ) J)=
    rescaledGradient q (t μ) J*rescaledGradient (fun k=>(q k)⁻¹) (-t μ) J
  rw [rescaledGradient,rescaledGradient,perturbedPhase_reciprocal]
  have hz : perturbedPhase q (t μ) J≠0 := by
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    exact norm_ne_zero_iff.mp (by rw [principalPhase_norm n u hunit J ψ μ];norm_num)
  have hs : (2:ℂ)^J*(2:ℂ)^J=(4:ℂ)^J:=by rw [←mul_pow];norm_num
  unfold dispersion
  calc
    _=(4:ℂ)^J*((perturbedPhase q (t μ) J-1)*((perturbedPhase q (t μ) J)⁻¹-1)):=by field_simp [hz];ring
    _=_:=by rw [←hs];ring

lemma continuedGaugeFactor_identity (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤referenceRadius) :
    continuedScaledLaplacian n u (coordinatePerturb ν z) (j+1) ψ*continuedGaugeFactor n u (coordinatePerturb ν z) j ψ=
      ∑μ : Fin 4,continuedCoarsePartner n u (coordinatePerturb ν z) ψ μ*
        (continuedDiagonal n u (coordinatePerturb ν z) j ψ μ)⁻¹*continuedCoarseGradient n u (coordinatePerturb ν z) ψ μ := by
  let t:=coordinatePerturb ν z
  have hc : continuedCellFilter n u t (j+1) ψ≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
    (continuedCellFilter_norm_lower n u hunit hu (j+1) ψ ν (hz.trans (min_le_left _ _))))
  have hh (μ : Fin 4) : continuedDiagonal n u t j ψ μ≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
    (continuedDiagonal_norm_lower n u hunit hu j ψ μ ν (hz.trans (min_le_right _ _))))
  have he:=clearGaugeSum (continuedCellFilter n u t (j+1) ψ) (continuedScaledLaplacian n u t (j+1) ψ)
    (fun μ=>continuedLinkGradient n u t (j+1) ψ μ*continuedGradientPartner n u t (j+1) ψ μ)
    (fun μ=>continuedMean n u t (j+1) ψ μ*continuedPartner n u t (j+1) ψ μ)
    (fun μ=>continuedRegularPart n u t j ψ μ) hc hh (continuedScaledLaplacian_eq_gradientPair n u hunit t (j+1) ψ)
  refine he.trans ?_
  apply sum_congr rfl
  intro μ _
  rw [←continuedMean_gradient n u hu t (j+1) ψ μ,←continuedPartner_gradient n u hu t (j+1) ψ μ]
  dsimp only [t,continuedDiagonal]
  ring

lemma longRawSymbol_branch_filter (n : ℕ) (v : ℕ → Fin 4 → ℂ)
    (χ : (k : ℕ) → AddChar (Site 4 (scaleIndex n k)) ℂ)
    (hχ : ∀k,restrictChar (χ (k+1))=χ k) :
    ∀J (μ : Fin 4),longRawSymbol n v J (χ J) μ=
      (2:ℂ)^J*(∏κ : Fin 4,DyadicRootAveraging.filter (fun k=>(v k κ)^2*χ k (step κ)) J)*
        DyadicRootAveraging.filter (fun k=>(v k μ)^2*χ k (step μ)) J := by
  intro J
  induction J with
  | zero=>intro μ;simp only [longRawSymbol,pow_zero,DyadicRootAveraging.filter_zero,prod_const_one,one_mul]
  | succ J ih=>
    intro μ
    rw [longRawSymbol,hχ,ih,rawSymbol_character_product]
    simp only [DyadicRootAveraging.filter_succ,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [pow_succ]
    ring_nf; ac_rfl

lemma perturbedRoots_phase (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (perturbedRoots u t J μ)^2*principalChar n u J ψ (step μ)=
      perturbedPhase (fun k=>principalPhase n u k ψ μ) (t μ) J := by
  rw [perturbedRoots_square]
  dsimp only [perturbedPhase,principalPhase]
  ring

lemma longRaw_continuedMean (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    longRawSymbol n (perturbedRoots u t) J (principalChar n u J ψ) μ=
      (2:ℂ)^J*(∏κ : Fin 4,continuedMean n u t J ψ κ)*continuedMean n u t J ψ μ := by
  have h:=longRawSymbol_branch_filter n (perturbedRoots u t) (fun k=>principalChar n u k ψ)
    (fun k=>principalChar_restrict n k u ψ) J μ
  simp_rw [perturbedRoots_phase] at h
  exact h

lemma longRaw_continuedPartner (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    longRawSymbol n (fun k κ=>(perturbedRoots u t k κ)⁻¹) J (principalChar n u J ψ)⁻¹ μ=
      (2:ℂ)^J*(∏κ : Fin 4,continuedPartner n u t J ψ κ)*continuedPartner n u t J ψ μ := by
  have h:=longRawSymbol_branch_filter n (fun k κ=>(perturbedRoots u t k κ)⁻¹) (fun k=>(principalChar n u k ψ)⁻¹)
    (fun k=>by rw [restrictChar_inv,principalChar_restrict]) J μ
  simp only [inv_pow,AddChar.inv_apply',←mul_inv] at h
  simp_rw [perturbedRoots_phase,←perturbedPhase_reciprocal] at h
  exact h

def continuedPole (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  longPolarizedWeight n (perturbedRoots u t) J (principalChar n u J ψ) μ*
    (continuedLaplacian n u t J (principalChar n u J ψ))⁻¹

lemma continuedPole_eq_filter (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (J : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedPole n u t J ψ μ=
      continuedCellFilter n u t J ψ*(continuedMean n u t J ψ μ*continuedPartner n u t J ψ μ)/continuedScaledLaplacian n u t J ψ := by
  have hp : (1/16:ℂ)^J*(2:ℂ)^J*(2:ℂ)^J=((4:ℂ)^J)⁻¹ := by
    rw [←mul_pow,←mul_pow,←inv_pow]
    congr 1
    norm_num
  rw [continuedPole,longPolarizedWeight,longRaw_continuedMean,longRaw_continuedPartner]
  calc
    _=((1/16:ℂ)^J*(2:ℂ)^J*(2:ℂ)^J)*continuedCellFilter n u t J ψ*
        (continuedMean n u t J ψ μ*continuedPartner n u t J ψ μ)*
        (continuedLaplacian n u t J (principalChar n u J ψ))⁻¹ := by
      rw [continuedCellFilter,prod_mul_distrib]
      ring
    _=_:=by rw [hp,continuedScaledLaplacian,div_eq_mul_inv,mul_inv_rev];ring

lemma perturbedRoots_compatible (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (t : Fin 4 → ℂ) :
    ∀k μ,(perturbedRoots u t (k+1) μ)^2=perturbedRoots u t k μ := by
  intro k μ
  rw [perturbedRoots_square,hu k μ]
  rfl

lemma perturbedRoots_unit (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) : ∀k μ,‖perturbedRoots u t k μ‖=1 := by
  intro k μ
  rw [perturbedRoots,norm_mul,hunit,one_mul,Complex.norm_exp]
  have he : (t μ/(2:ℂ)^(k+1)).re=0 := by
    calc
      _=(t μ/Complex.ofReal ((2:ℝ)^(k+1))).re:=by congr 2;norm_cast
      _=(t μ).re/(2:ℝ)^(k+1):=Complex.div_ofReal_re _ _
      _=0:=by rw [ht,zero_div]
  rw [he,Real.exp_zero]

lemma continuedLaplacian_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) (J : ℕ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) :
    continuedLaplacian n u t J χ=modeLaplacian (fun μ=>(perturbedRoots u t J μ)^2) χ := by
  have he : (fun μ=>(perturbedRoots u t J μ)^2)=(fun μ=>(u J μ)^2*Complex.exp (t μ/(2:ℂ)^J)) := by
    funext μ
    exact perturbedRoots_square u t J μ
  rw [continuedLaplacian,←he]
  exact complexLaplacian_eq _ (fun μ=>by rw [norm_pow,perturbedRoots_unit u hunit t ht J μ,one_pow]) χ


lemma continuedNoise_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedNoise u t J ψ μ=noiseProfile 4 J (fun κ=>(perturbedRoots u t 0 κ)^2) ψ μ := by
  let v:=principalPhase n u 0 ψ μ
  have hv : ‖v*Complex.exp (t μ)‖=1:=by
    rw [norm_mul,principalPhase_norm n u hunit 0 ψ μ,one_mul,Complex.norm_exp,ht,Real.exp_zero]
  have hs : star (v*Complex.exp (t μ))=v⁻¹*Complex.exp (-t μ) := by
    rw [Complex.star_def,←Complex.inv_eq_conj hv,mul_inv,←Complex.exp_neg]
  unfold continuedNoise noiseProfile affineProfile phaseCos
  dsimp only
  rw [perturbedRoots_square]
  simp only [pow_zero,div_one]
  have he : (u 0 μ)^2*Complex.exp (t μ)*ψ (step μ)=v*Complex.exp (t μ) := by dsimp only [v,principalPhase,principalChar];ring_nf;rfl
  rw [he,hs]
  dsimp only [v,principalPhase,principalChar]
  norm_num only [Complex.ofReal_ofNat]
  ring_nf
  ac_rfl

def continuedParameter (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  continuedNoise u t (j+1) ψ μ+∑χ : LongFiber n (j+1) ψ,
    longPolarizedWeight n (perturbedRoots u t) (j+1) χ.val μ*(continuedLaplacian n u t (j+1) χ.val)⁻¹

/-- Agreement throughout nearby unit phases, not only at the real base point. -/
theorem continuedParameter_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedParameter n u t j ψ μ=
      diagonalFlow n 4 (perturbedRoots u t) j (barePropagator (fun κ=>(perturbedRoots u t (j+1) κ)^2)) ψ μ := by
  rw [diagonalFlow_noise_decomposition n 4 (perturbedRoots u t) (perturbedRoots_unit u hunit t ht)
    (perturbedRoots_compatible u hu t) j]
  simp only [Pi.add_apply]
  rw [diagonalFlow_zero_long_alias]
  unfold continuedParameter
  rw [continuedNoise_actual n u hunit t ht]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro χ _
  rw [continuedLaplacian_actual n u hunit t ht,longPolarizedWeight_unit n _ (perturbedRoots_unit u hunit t ht)]
  unfold barePropagator
  ring

lemma continuedParameter_decomposition (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedParameter n u t j ψ μ=continuedPole n u t (j+1) ψ μ+continuedRegularPart n u t j ψ μ := by
  let p : LongFiber n (j+1) ψ:=⟨principalChar n u (j+1) ψ,principalChar_longRestrict n u (j+1) ψ⟩
  have heq (χ : LongFiber n (j+1) ψ) : (χ.val=principalChar n u (j+1) ψ)↔χ=p:=
    ⟨(fun h=>by apply Subtype.ext;exact h),fun h=>congrArg Subtype.val h⟩
  unfold continuedParameter continuedRegularPart continuedBareRemainder
  simp_rw [heq]
  rw [sum_except_eq_sub]
  dsimp only [p,continuedPole]
  ring

lemma continuedParameter_fraction (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ) (j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (hr : continuedScaledLaplacian n u t (j+1) ψ≠0) (μ : Fin 4) :
    continuedParameter n u t j ψ μ=continuedDiagonal n u t j ψ μ/continuedScaledLaplacian n u t (j+1) ψ := by
  rw [continuedParameter_decomposition,continuedPole_eq_filter,continuedDiagonal]
  field_simp [hr]

lemma continuedCoarseGradient_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ) (t : Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedCoarseGradient n u t ψ μ=modeGradient (fun κ=>(perturbedRoots u t 0 κ)^2) ψ μ := by
  rw [modeGradient,perturbedRoots_square]
  simp only [pow_zero,div_one,continuedCoarseGradient,principalPhase,principalChar]
  ring_nf; ac_rfl

lemma continuedCoarsePartner_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    continuedCoarsePartner n u t ψ μ=star (continuedCoarseGradient n u t ψ μ) := by
  let v:=principalPhase n u 0 ψ μ
  have hv : ‖v*Complex.exp (t μ)‖=1:=by
    rw [norm_mul,principalPhase_norm n u hunit 0 ψ μ,one_mul,Complex.norm_exp,ht,Real.exp_zero]
  have hs : star (v*Complex.exp (t μ))=v⁻¹*Complex.exp (-t μ) := by
    rw [Complex.star_def,←Complex.inv_eq_conj hv,mul_inv,←Complex.exp_neg]
  rw [continuedCoarsePartner,continuedCoarseGradient,star_sub,star_one]
  exact congrArg (fun w : ℂ=>w-1) hs.symm


lemma continuedScaledLaplacian_ne_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (t : Fin 4 → ℂ) (ht : ∀μ,(t μ).re=0) (J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun μ=>(perturbedRoots u t 0 μ)^2) ψ≠0) :
    continuedScaledLaplacian n u t J ψ≠0 := by
  have hf : modeGradient (fun μ=>(perturbedRoots u t J μ)^2) (principalChar n u J ψ)≠0 := by
    intro he
    apply hd
    funext μ
    have h:=finePhase_power n J (perturbedRoots u t) (perturbedRoots_compatible u hu t) (principalChar n u J ψ) μ
    rw [principalChar_longRestrict] at h
    have heμ : (perturbedRoots u t J μ)^2*principalChar n u J ψ (step μ)=1 :=
      sub_eq_zero.mp (congrFun he μ)
    rw [heμ,one_pow] at h
    change (perturbedRoots u t 0 μ)^2*ψ (step μ)-1=0
    rw [←h,sub_self]
  rw [continuedScaledLaplacian,continuedLaplacian_actual n u hunit t ht]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (modeLaplacian_pos _ _ hf))

private lemma coordinatePerturb_re_zero {z : ℂ} (hz : z.re=0) (ν μ : Fin 4) :
    (coordinatePerturb ν z μ).re=0 := by
  unfold coordinatePerturb
  split_ifs
  · exact hz
  · rfl

lemma continuedPrecision_modePrecision (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ}
    (hz : ‖z‖≤precisionRadius) (hzreal : z.re=0)
    (hr : continuedScaledLaplacian n u (coordinatePerturb ν z) (j+1) ψ≠0) :
    modePrecision (continuedCoarseGradient n u (coordinatePerturb ν z) ψ)
      (fun μ=>(continuedParameter n u (coordinatePerturb ν z) j ψ μ)⁻¹)=
      continuedPrecision n u (coordinatePerturb ν z) j ψ := by
  let t:=coordinatePerturb ν z
  let r:=continuedScaledLaplacian n u t (j+1) ψ
  let a:=continuedGaugeFactor n u t j ψ
  have ht : ∀μ,(t μ).re=0:=coordinatePerturb_re_zero hzreal ν
  have hinv (μ : Fin 4) : (continuedParameter n u t j ψ μ)⁻¹=r/continuedDiagonal n u t j ψ μ := by
    rw [continuedParameter_fraction n u t j ψ hr μ,inv_div]
  have hstar (μ : Fin 4) : star (continuedCoarseGradient n u t ψ μ)=continuedCoarsePartner n u t ψ μ:=
    (continuedCoarsePartner_actual n u hunit t ht ψ μ).symm
  have hsum : (∑μ : Fin 4,star (continuedCoarseGradient n u t ψ μ)*(continuedParameter n u t j ψ μ)⁻¹*
      continuedCoarseGradient n u t ψ μ)=r^2*a := by
    simp_rw [hinv,hstar]
    calc
      _=r*∑μ : Fin 4,continuedCoarsePartner n u t ψ μ*(continuedDiagonal n u t j ψ μ)⁻¹*continuedCoarseGradient n u t ψ μ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro μ _
        ring
      _=r*(r*a):=by rw [←continuedGaugeFactor_identity n u hunit hu j ψ ν (hz.trans precisionRadius_le_reference)]
      _=r^2*a:=by ring
  have hcancel : r*r*(r^2*a)⁻¹=a⁻¹ := by
    calc
      _=(r^2*(r^2)⁻¹)*a⁻¹:=by rw [mul_inv_rev];ring
      _=_:=by rw [mul_inv_cancel₀ (pow_ne_zero _ hr),one_mul]
  ext μ κ
  change Matrix.diagonal (fun ι=>(continuedParameter n u t j ψ ι)⁻¹) μ κ-
      ((continuedParameter n u t j ψ μ)⁻¹*continuedCoarseGradient n u t ψ μ*
        (∑ι : Fin 4,star (continuedCoarseGradient n u t ψ ι)*(continuedParameter n u t j ψ ι)⁻¹*
          continuedCoarseGradient n u t ψ ι)⁻¹*star (continuedCoarseGradient n u t ψ κ)*
        (continuedParameter n u t j ψ κ)⁻¹)=
    Matrix.diagonal (fun ι=>r/continuedDiagonal n u t j ψ ι) μ κ-
      (continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*a⁻¹*
        (continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ)
  rw [hsum]
  simp_rw [hinv,hstar]
  refine congrArg₂ (fun x y : ℂ => x - y) rfl ?_
  calc
    _=(continuedCoarseGradient n u t ψ μ/continuedDiagonal n u t j ψ μ)*
        (r*r*(r^2*a)⁻¹)*(continuedCoarsePartner n u t ψ κ/continuedDiagonal n u t j ψ κ):=by ring
    _=_:=by rw [hcancel]

/-- Exact pointwise agreement with the actual generated diagonal family at nearby unit phases. -/
theorem continuedPrecision_actual (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ}
    (hz : ‖z‖≤precisionRadius) (hzreal : z.re=0)
    (hd : modeGradient (fun μ=>(perturbedRoots u (coordinatePerturb ν z) 0 μ)^2) ψ≠0) :
    precisionFamily (fun μ=>(perturbedRoots u (coordinatePerturb ν z) 0 μ)^2)
      (diagonalFlow n 4 (perturbedRoots u (coordinatePerturb ν z)) j
        (barePropagator (fun μ=>(perturbedRoots u (coordinatePerturb ν z) (j+1) μ)^2))) ψ=
      continuedPrecision n u (coordinatePerturb ν z) j ψ := by
  let t:=coordinatePerturb ν z
  have ht : ∀μ,(t μ).re=0:=coordinatePerturb_re_zero hzreal ν
  have hD : diagonalFlow n 4 (perturbedRoots u t) j (barePropagator (fun μ=>(perturbedRoots u t (j+1) μ)^2)) ψ=
      continuedParameter n u t j ψ := by
    funext μ
    exact (continuedParameter_actual n u hunit hu t ht j ψ μ).symm
  have hg : modeGradient (fun μ=>(perturbedRoots u t 0 μ)^2) ψ=continuedCoarseGradient n u t ψ := by
    funext μ
    exact (continuedCoarseGradient_actual n u t ψ μ).symm
  unfold precisionFamily
  rw [hD,hg]
  exact continuedPrecision_modePrecision n u hunit hu j ψ ν hz hzreal
    (continuedScaledLaplacian_ne_zero n u hunit hu t ht (j+1) ψ hd)

/-- First response throughout the half-radius precision disc. -/
theorem continuedPrecision_deriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν μ κ : Fin 4) {z : ℂ}
    (hz : ‖z‖≤precisionRadius/2) :
    ‖deriv (fun w=>continuedPrecision n u (coordinatePerturb ν w) j ψ μ κ) z‖≤
      4*10^10/precisionRadius :=
  HolomorphicDiskBounds.deriv_bound _ precisionRadius_pos
    (differentiableOn_continuedPrecision n u hunit hu j ψ ν μ κ)
    (fun _ hw=>continuedPrecision_entry_norm_le n u hunit hu j ψ ν μ κ hw) hz

/-- A uniform perturbation bound around the actual real pole-cleared precision. -/
theorem continuedPrecision_sub_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν μ κ : Fin 4) {z : ℂ}
    (hz : ‖z‖≤precisionRadius/2) :
    ‖continuedPrecision n u (coordinatePerturb ν z) j ψ μ κ-clearedPrecision n u j ψ μ κ‖≤
      (4*10^10/precisionRadius)*‖z‖ := by
  have hb:=HolomorphicDiskBounds.variation_bound _ precisionRadius_pos
    (differentiableOn_continuedPrecision n u hunit hu j ψ ν μ κ)
    (fun _ hw=>continuedPrecision_entry_norm_le n u hunit hu j ψ ν μ κ hw) hz
  simpa only [coordinatePerturb_zero,continuedPrecision_zero n u hunit hu] using hb

/-! ## Periodic physical symbol and finite-torus spatial precision bounds -/

open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open SU2WilsonAveragedGaussianRemainder SU2WilsonAveragedTemporal
open SU2WilsonAveragedGaussianPrecision SU2WilsonAveragedGaussianAnalytic
open SU2WilsonAveragedGaussianOrdering

theorem diagonalFlow_eq_of_phase (n m j : ℕ) (α : ℝ) (u v : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (hvunit : ∀k μ,‖v k μ‖=1) (hv : ∀k μ,(v (k+1) μ)^2=v k μ)
    (ψ : AddChar (Site 4 n) ℂ) (φ : AddChar (Site 4 m) ℂ)
    (hphase : ∀μ,(u 0 μ)^2*ψ (step μ)=(v 0 μ)^2*φ (step μ)) :
    diagonalFlow n α u j (barePropagator (fun μ=>(u (j+1) μ)^2)) ψ=
      diagonalFlow m α v j (barePropagator (fun μ=>(v (j+1) μ)^2)) φ := by
  let : NeZero ((2:ℕ)^(j+1)):=⟨pow_ne_zero _ (by decide)⟩
  funext μ
  rw [diagonalFlow_bare_geometric n j α u hu hunit ψ μ,
    diagonalFlow_bare_geometric m j α v hv hvunit φ μ]
  apply congrFun (geometricPropagator_branch (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
    (baseFinePhase n (j+1) ψ u) (baseFinePhase m (j+1) φ v)
    (baseFinePhase_norm n (j+1) ψ u hunit) _) μ
  intro κ
  rw [baseFinePhase_power n (j+1) ψ u hu,baseFinePhase_power m (j+1) φ v hv,hphase]

theorem clearedPrecision_eq_of_phase (n m j : ℕ) (u v : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (hvunit : ∀k μ,‖v k μ‖=1) (hv : ∀k μ,(v (k+1) μ)^2=v k μ)
    (ψ : AddChar (Site 4 n) ℂ) (φ : AddChar (Site 4 m) ℂ)
    (hphase : ∀μ,(u 0 μ)^2*ψ (step μ)=(v 0 μ)^2*φ (step μ)) :
    clearedPrecision n u j ψ=clearedPrecision m v j φ := by
  have hd : modeGradient (fun μ=>(u 0 μ)^2) ψ=modeGradient (fun μ=>(v 0 μ)^2) φ := by
    funext μ
    exact congrArg (fun z : ℂ=>z-1) (hphase μ)
  by_cases hzero : modeGradient (fun μ=>(u 0 μ)^2) ψ=0
  · rw [clearedPrecision_zero n u hunit hu j ψ hzero,
      clearedPrecision_zero m v hvunit hv j φ (by rw [←hd];exact hzero)]
  · have hvzero : modeGradient (fun μ=>(v 0 μ)^2) φ≠0:=by rw [←hd];exact hzero
    rw [←precisionFamily_eq_cleared n u hunit hu j ψ hzero,
      ←precisionFamily_eq_cleared m v hvunit hv j φ hvzero]
    unfold precisionFamily
    rw [diagonalFlow_eq_of_phase n m j 4 u v hunit hu hvunit hv ψ φ hphase,hd]

theorem continuedPrecision_zero_of_coarseGradient (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ} (hz : ‖z‖≤precisionRadius)
    (hd : continuedCoarseGradient n u (coordinatePerturb ν z) ψ=0) :
    continuedPrecision n u (coordinatePerturb ν z) j ψ=0 := by
  let t:=coordinatePerturb ν z
  have he (μ : Fin 4) : continuedLinkGradient n u t (j+1) ψ μ=0 := by
    have hf : continuedMean n u t (j+1) ψ μ≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (continuedMean_norm_lower n u hunit hu (j+1) ψ μ ν
        (hz.trans (precisionRadius_le_reference.trans (min_le_left _ _)))).1)
    have h:=continuedMean_gradient n u hu t (j+1) ψ μ
    rw [show continuedCoarseGradient n u t ψ μ=0 from congrFun hd μ] at h
    exact (mul_eq_zero.mp h).resolve_left hf
  have hr : continuedScaledLaplacian n u t (j+1) ψ=0 := by
    rw [continuedScaledLaplacian_eq_gradientPair n u hunit]
    simp only [he,zero_mul,sum_const_zero]
  change continuedScaledLaplacian n u (coordinatePerturb ν z) (j+1) ψ=0 at hr
  ext μ κ
  simp only [continuedPrecision,hr,zero_div,hd,Pi.zero_apply,zero_mul,Matrix.sub_apply,
    Matrix.diagonal_zero,Matrix.zero_apply,Matrix.of_apply,sub_zero]

theorem continuedPrecision_eq_perturbed_cleared (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ν : Fin 4) {z : ℂ}
    (hz : ‖z‖≤precisionRadius) (hzreal : z.re=0) :
    continuedPrecision n u (coordinatePerturb ν z) j ψ=
      clearedPrecision n (perturbedRoots u (coordinatePerturb ν z)) j ψ := by
  let t:=coordinatePerturb ν z
  have ht : ∀μ,(t μ).re=0:=by intro μ;unfold t coordinatePerturb;split_ifs;exact hzreal;rfl
  have hvunit:=perturbedRoots_unit u hunit t ht
  have hv:=perturbedRoots_compatible u hu t
  by_cases hd : modeGradient (fun μ=>(perturbedRoots u t 0 μ)^2) ψ=0
  · have hg : continuedCoarseGradient n u t ψ=0 := by
      funext μ
      rw [continuedCoarseGradient_actual]
      exact congrFun hd μ
    rw [continuedPrecision_zero_of_coarseGradient n u hunit hu j ψ ν hz hg,
      clearedPrecision_zero n (perturbedRoots u t) hvunit hv j ψ hd]
  · rw [←continuedPrecision_actual n u hunit hu j ψ ν hz hzreal hd]
    exact precisionFamily_eq_cleared n (perturbedRoots u t) hvunit hv j ψ hd

def momentumRoots (p : Fin 4 → ℝ) : ℕ → Fin 4 → ℂ:=
  perturbedRoots (fun _ _=>1) (fun μ=>(p μ:ℂ)*Complex.I)

lemma momentumRoots_unit (p : Fin 4 → ℝ) : ∀k μ,‖momentumRoots p k μ‖=1 :=
  perturbedRoots_unit _ (by intros;simp) _ (by intro μ;simp)

lemma momentumRoots_compatible (p : Fin 4 → ℝ) : ∀k μ,(momentumRoots p (k+1) μ)^2=momentumRoots p k μ :=
  perturbedRoots_compatible _ (by intros;simp) _

lemma momentumRoots_coarse (p : Fin 4 → ℝ) (μ : Fin 4) :
    (momentumRoots p 0 μ)^2=Complex.exp ((p μ:ℂ)*Complex.I) := by
  rw [momentumRoots,perturbedRoots_square]
  simp

def momentumPrecision (j : ℕ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ:=
  clearedPrecision 0 (momentumRoots p) j 1

lemma momentumPrecision_eq_of_phases (j : ℕ) (p q : Fin 4 → ℝ)
    (h : ∀μ,Complex.exp ((p μ:ℂ)*Complex.I)=Complex.exp ((q μ:ℂ)*Complex.I)) :
    momentumPrecision j p=momentumPrecision j q := by
  apply clearedPrecision_eq_of_phase 0 0 j (momentumRoots p) (momentumRoots q)
    (momentumRoots_unit p) (momentumRoots_compatible p) (momentumRoots_unit q) (momentumRoots_compatible q) 1 1
  simpa only [momentumRoots_coarse,AddChar.one_apply,mul_one] using h

theorem momentumPrecision_periodic (j : ℕ) (p : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    momentumPrecision j (fun μ=>p μ+2*Real.pi*(k μ:ℝ))=momentumPrecision j p := by
  apply momentumPrecision_eq_of_phases
  intro μ
  push_cast
  have he : ((p μ:ℂ)+2*(Real.pi:ℂ)*(k μ:ℂ))*Complex.I=
      (p μ:ℂ)*Complex.I+(k μ:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem clearedPrecision_eq_momentumPrecision (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (ψ : AddChar (Site 4 n) ℂ) (p : Fin 4 → ℝ)
    (hphase : ∀μ,(u 0 μ)^2*ψ (step μ)=Complex.exp ((p μ:ℂ)*Complex.I)) :
    clearedPrecision n u j ψ=momentumPrecision j p := by
  apply clearedPrecision_eq_of_phase n 0 j u (momentumRoots p) hunit hu
    (momentumRoots_unit p) (momentumRoots_compatible p) ψ 1
  simpa only [momentumRoots_coarse,AddChar.one_apply,mul_one] using hphase

lemma momentumRoots_perturbed_coarse (p : Fin 4 → ℝ) (t : Fin 4 → ℂ) (μ : Fin 4) :
    (perturbedRoots (momentumRoots p) t 0 μ)^2=Complex.exp ((p μ:ℂ)*Complex.I)*Complex.exp (t μ) := by
  rw [perturbedRoots_square,momentumRoots_coarse]
  simp

theorem momentumPrecision_update (j : ℕ) (p : Fin 4 → ℝ) (ν : Fin 4) {s : ℝ}
    (hs : |s|≤precisionRadius) :
    momentumPrecision j (Function.update p ν (p ν+s))=
      continuedPrecision 0 (momentumRoots p) (coordinatePerturb ν ((s:ℂ)*Complex.I)) j 1 := by
  let t:=coordinatePerturb ν ((s:ℂ)*Complex.I)
  have ht : ∀μ,(t μ).re=0 := by intro μ;unfold t coordinatePerturb;split_ifs <;> simp
  have hvunit:=perturbedRoots_unit (momentumRoots p) (momentumRoots_unit p) t ht
  have hv:=perturbedRoots_compatible (momentumRoots p) (momentumRoots_compatible p) t
  have hphase (μ : Fin 4) : (momentumRoots (Function.update p ν (p ν+s)) 0 μ)^2*(1 : AddChar (Site 4 0) ℂ) (step μ)=
      (perturbedRoots (momentumRoots p) t 0 μ)^2*(1 : AddChar (Site 4 0) ℂ) (step μ) := by
    simp only [AddChar.one_apply,mul_one,momentumRoots_coarse,momentumRoots_perturbed_coarse]
    by_cases h : μ=ν
    · subst μ
      simp only [Function.update_self,t,coordinatePerturb]
      change Complex.exp (((p ν+s:ℝ):ℂ)*Complex.I)=Complex.exp ((p ν:ℂ)*Complex.I)*Complex.exp ((s:ℂ)*Complex.I)
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [t,coordinatePerturb,h]
  calc
    _=clearedPrecision 0 (perturbedRoots (momentumRoots p) t) j 1 :=
      clearedPrecision_eq_of_phase 0 0 j _ _ (momentumRoots_unit _) (momentumRoots_compatible _)
        hvunit hv 1 1 hphase
    _=_:=(continuedPrecision_eq_perturbed_cleared 0 (momentumRoots p) (momentumRoots_unit p)
      (momentumRoots_compatible p) j 1 ν (by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using hs) (by simp)).symm

open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedGaussianAnalytic
open Metric
open scoped Topology ContDiff

theorem momentumPrecision_germs (j : ℕ) (p : Fin 4 → ℝ) (ν μ κ : Fin 4) (x : ℝ) :
    ∃F : ℂ → ℂ,DifferentiableOn ℂ F (ball 0 precisionRadius) ∧
      (∀z : ℂ,‖z‖≤precisionRadius → ‖F z‖≤10^10) ∧
      (∀t : ℝ,|t|≤precisionRadius → momentumPrecision j (Function.update p ν (x+t)) μ κ=F (t:ℂ)) := by
  let q:=Function.update p ν x
  let F:=fun z : ℂ=>continuedPrecision 0 (momentumRoots q) (coordinatePerturb ν (z*Complex.I)) j 1 μ κ
  refine ⟨F,?_,?_,?_⟩
  · have houter:=differentiableOn_continuedPrecision 0 (momentumRoots q) (momentumRoots_unit q)
      (momentumRoots_compatible q) j 1 ν μ κ
    apply houter.comp (differentiable_id.mul_const Complex.I).differentiableOn
    intro z hz
    simpa only [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_I,mul_one,id_eq] using hz
  · intro z hz
    exact continuedPrecision_entry_norm_le 0 (momentumRoots q) (momentumRoots_unit q)
      (momentumRoots_compatible q) j 1 ν μ κ (by simpa only [norm_mul,Complex.norm_I,mul_one] using hz)
  · intro t ht
    have h:=congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ=>A μ κ) (momentumPrecision_update j q ν ht)
    simpa only [q,Function.update_self,Function.update_idem,F] using h

theorem contDiff_momentumPrecision_coordinate (j : ℕ) (p : Fin 4 → ℝ) (ν μ κ : Fin 4) :
    ContDiff ℝ ∞ (fun x : ℝ=>momentumPrecision j (Function.update p ν x) μ κ) := by
  apply HolomorphicDiskBounds.contDiff_of_germs _ precisionRadius_pos
  intro x
  obtain ⟨F,hF,_,hmatch⟩:=momentumPrecision_germs j p ν μ κ x
  exact ⟨F,hF,hmatch⟩

theorem real_momentumPrecision_iteratedDeriv_bound (j : ℕ) (p : Fin 4 → ℝ) (ν μ κ : Fin 4) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y : ℝ=>momentumPrecision j (Function.update p ν y) μ κ) x‖≤
      (k.factorial:ℝ)*10^10/(precisionRadius/2)^k :=
  HolomorphicDiskBounds.real_iteratedDeriv_bound _ precisionRadius_pos (momentumPrecision_germs j p ν μ κ) k x

open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedGaussianAnalytic
open Mettapedia.Analysis.FiniteFourierLocalization
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedGaussianPrecision
open SU2WilsonAveragedGaugePropagator SU2WilsonAveragedPropagatorChain

theorem momentumPrecision_coordinate_periodic (j : ℕ) (p : Fin 4 → ℝ) (ν μ κ : Fin 4) :
    Function.Periodic (fun x : ℝ=>momentumPrecision j (Function.update p ν x) μ κ) (2*Real.pi) := by
  intro x
  apply congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ=>A μ κ)
  apply momentumPrecision_eq_of_phases
  intro ι
  by_cases h : ι=ν
  · subst ι
    simp only [Function.update_self]
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · simp [h]

theorem momentumPrecision_multiCoefficient_decay (N j : ℕ) [NeZero N]
    (r : Fin 4 → ZMod N) (θ : Fin 4 → ℝ) (ν μ κ : Fin 4) :
    ‖multiCoefficient (2*Real.pi) N 3 r (fun p : Fin 4 → ℝ=>momentumPrecision j p μ κ) θ‖≤
      2*10^10*Real.exp (-(precisionRadius/(2*Real.pi))*((r ν).valMinAbs.natAbs:ℝ)) := by
  apply multiCoefficient_zmod_exp_decay N 3 r _ θ ν precisionRadius_pos
  · intro b
    simpa only [Fin.update_insertNth] using contDiff_momentumPrecision_coordinate j (ν.insertNth 0 b) ν μ κ
  · intro b
    simpa only [Fin.update_insertNth] using momentumPrecision_coordinate_periodic j (ν.insertNth 0 b) ν μ κ
  · intro b k x
    simpa only [Fin.update_insertNth] using real_momentumPrecision_iteratedDeriv_bound j (ν.insertNth 0 b) ν μ κ k x

lemma complexCharacter_comm (N : ℕ) [NeZero N] (r t : ZMod N) :
    complexCharacter N r t=complexCharacter N t r := by
  change (AddCircle.toCircle (ZMod.toAddCircle (r*t)):ℂ)=(AddCircle.toCircle (ZMod.toAddCircle (t*r)):ℂ)
  rw [mul_comm r t]

lemma momentumChar_pair (n : ℕ) (p x y : Site 4 n) :
    momentumChar n p x*star (momentumChar n p y)=
      ∏ν : Fin 4,star (complexCharacter (n+3) (y ν-x ν) (p ν)) := by
  have he : momentumChar n p x*star (momentumChar n p y)=star (momentumChar n p (y-x)) := by
    simp only [Complex.star_def]
    rw [←Complex.inv_eq_conj (AddChar.norm_apply (momentumChar n p) y),
      ←Complex.inv_eq_conj (AddChar.norm_apply (momentumChar n p) (y-x)),
      AddChar.map_sub_eq_div,inv_div,div_eq_mul_inv]
  rw [he]
  change star (∏ν : Fin 4,((AddChar.zmod (n+3) (p ν)) (y ν-x ν):ℂ))=_
  rw [star_prod]
  apply prod_congr rfl
  intro ν _
  change star (complexCharacter (n+3) (p ν) (y ν-x ν))=star (complexCharacter (n+3) (y ν-x ν) (p ν))
  rw [complexCharacter_comm]

theorem multiplier_cleared_eq_multiCoefficient (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (θ : Fin 4 → ℝ) (hθ : ∀μ,(u 0 μ)^2=Complex.exp ((θ μ:ℂ)*Complex.I)) (e f : Link 4 n) :
    multiplier n (clearedPrecision n u j) e f=
      multiCoefficient (2*Real.pi) (n+3) 3 (fun ν=>f.1 ν-e.1 ν)
        (fun p : Fin 4 → ℝ=>momentumPrecision j p e.2 f.2) θ := by
  have hc : Fintype.card (Site 4 n)=(n+3)^4:=by simp [Site]
  unfold multiplier multiCoefficient
  rw [hc,Nat.cast_pow]
  have hs:=Equiv.sum_comp (momentumEquiv n) (fun χ : AddChar (Site 4 n) ℂ=>χ e.1*star (χ f.1)*clearedPrecision n u j χ e.2 f.2)
  rw [←hs]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change momentumChar n p e.1*star (momentumChar n p f.1)*clearedPrecision n u j (momentumChar n p) e.2 f.2=_
  rw [momentumChar_pair]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ=>A e.2 f.2)
  apply clearedPrecision_eq_momentumPrecision n j u hunit hu (momentumChar n p)
  intro μ
  rw [hθ,momentumChar_step_exp,Circle.coe_exp,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  unfold mesh
  push_cast
  ring

private lemma link_dist_coordinate (n : ℕ) (e f : Link 4 n) :
    ∃ν : Fin 4,dist e f=((f.1 ν-e.1 ν).valMinAbs.natAbs:ℝ) := by
  obtain ⟨ν,_,hν⟩:=Finset.exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
    (fun ν=>nndist (position e ν) (position f ν))
  refine ⟨ν,?_⟩
  rw [dist_link_eq,dist_pi_def,hν]
  change dist (position e ν) (position f ν)=_
  rw [dist_comm,dist_eq_norm]
  change ‖coordinateCircle n (f.1 ν)-coordinateCircle n (e.1 ν)‖=_
  rw [←map_sub,norm_coordinateCircle_eq]

def precisionDecayRate : ℝ:=precisionRadius/(2*Real.pi)
lemma precisionDecayRate_pos : 0<precisionDecayRate:=div_pos precisionRadius_pos (by positivity)

theorem multiplier_cleared_entry_exp_decay (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (e f : Link 4 n) :
    ‖multiplier n (clearedPrecision n u j) e f‖≤2*10^10*Real.exp (-precisionDecayRate*dist e f) := by
  let θ:=fun μ : Fin 4=>Complex.arg ((u 0 μ)^2)
  have hθ (μ : Fin 4) : (u 0 μ)^2=Complex.exp ((θ μ:ℂ)*Complex.I) := by
    have h:=Complex.norm_mul_exp_arg_mul_I ((u 0 μ)^2)
    rw [norm_pow,hunit,one_pow,Complex.ofReal_one,one_mul] at h
    exact h.symm
  obtain ⟨ν,hν⟩:=link_dist_coordinate n e f
  rw [multiplier_cleared_eq_multiCoefficient n j u hunit hu θ hθ e f,hν]
  exact momentumPrecision_multiCoefficient_decay (n+3) j (fun κ=>f.1 κ-e.1 κ) θ ν e.2 f.2

theorem multiplier_cleared_weighted_row_le (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (e : Link 4 n) :
    (∑f : Link 4 n,Real.exp ((precisionDecayRate/2)*dist e f)*‖multiplier n (clearedPrecision n u j) e f‖)≤
      2*10^10*exponentialVolumeBound 4 (precisionDecayRate/2) := by
  have hp (f : Link 4 n) : Real.exp ((precisionDecayRate/2)*dist e f)*‖multiplier n (clearedPrecision n u j) e f‖≤
      2*10^10*Real.exp (-(precisionDecayRate/2)*dist e f) := by
    calc
      _≤Real.exp ((precisionDecayRate/2)*dist e f)*(2*10^10*Real.exp (-precisionDecayRate*dist e f)):=
        mul_le_mul_of_nonneg_left (multiplier_cleared_entry_exp_decay n j u hunit hu e f) (Real.exp_nonneg _)
      _=2*10^10*Real.exp (-(precisionDecayRate/2)*dist e f):=by
        rw [mul_left_comm,←Real.exp_add]
        congr 2
        ring
  calc
    _≤∑f : Link 4 n,2*10^10*Real.exp (-(precisionDecayRate/2)*dist e f):=sum_le_sum (fun f _=>hp f)
    _=2*10^10*∑f : Link 4 n,Real.exp (-(precisionDecayRate/2)*dist e f):=by rw [mul_sum]
    _≤2*10^10*exponentialVolumeBound 4 (precisionDecayRate/2):=
      mul_le_mul_of_nonneg_left (sum_exp_dist_le (by decide) (by have h:=precisionDecayRate_pos;linarith) e) (by norm_num)

theorem generatedPrecision_entry_exp_decay_of_nonresonant (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0)
    (j : ℕ) (e f : Link 4 n) :
    ‖SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun k μ=>(b k μ:ℂ)) j
      (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2)) e f‖≤
      2*10^10*Real.exp (-precisionDecayRate*dist e f) := by
  rw [generatedPrecision_eq_cleared n b hb h0 j]
  exact multiplier_cleared_entry_exp_decay n j _ (fun k μ=>(b k μ).norm_coe)
    (fun k μ=>by exact_mod_cast hb k μ) e f

theorem generatedPrecision_weighted_row_le_of_nonresonant (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0)
    (j : ℕ) (e : Link 4 n) :
    (∑f : Link 4 n,Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun k μ=>(b k μ:ℂ)) j
        (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2)) e f‖)≤
      2*10^10*exponentialVolumeBound 4 (precisionDecayRate/2) := by
  rw [generatedPrecision_eq_cleared n b hb h0 j]
  exact multiplier_cleared_weighted_row_le n j _ (fun k μ=>(b k μ).norm_coe)
    (fun k μ=>by exact_mod_cast hb k μ) e

theorem generatedPrecision_identity_weighted_row_le (n j : ℕ) (e : Link 4 n) :
    (∑f : Link 4 n,Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖SU2WilsonAveragedStiffness.generatedPrecision n 4 (fun _ _=>1) j
        (SU2WilsonAveragedSchur.maxwellPrecision (scaleIndex n (j+1)) (fun _=>1)) e f‖)≤
      2*10^10*exponentialVolumeBound 4 (precisionDecayRate/2) := by
  rw [generatedPrecision_identity_eq_cleared]
  exact multiplier_cleared_weighted_row_le n j _ (by intros;norm_num) (by intros;norm_num) e

section BackgroundContinuity
open Filter Matrix
open scoped Topology
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedGaussian
open SU2WilsonAveragedSchur SU2WilsonAveragedStiffness SU2WilsonAveragedGaussianOrdering
set_option synthInstance.maxSize 512

/-- Continuity uses only the positive conditional matrix. An external
precision may retain gauge or harmonic zero modes. -/
lemma continuousAt_eliminatedPrecision {X : Type*} [TopologicalSpace X] {x : X}
    (n : ℕ) (α : ℝ) (ζ : X → Fin 4 → ℂ)
    (A : X → Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hζ : ContinuousAt ζ x) (hA : ContinuousAt A x)
    (hH : (conditionalPrecision n α (ζ x) (A x)).PosDef) :
    ContinuousAt (fun t=>eliminatedPrecision n α (ζ t) (A t)) x := by
  have hQ : ContinuousAt (fun t=>rootBlockMatrix n (ζ t)) x :=
    (continuous_rootBlockMatrix n).continuousAt.comp hζ
  have hCond : Continuous (fun p : (Fin 4 → ℂ) ×
      Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ=>
      conditionalPrecision n α p.1 p.2) := by
    have hq : Continuous (fun p : (Fin 4 → ℂ) ×
        Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ=>rootBlockMatrix n p.1) :=
      (continuous_rootBlockMatrix n).comp continuous_fst
    exact ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const).add
      ((hq.matrix_conjTranspose.matrix_mul hq).const_smul (α:ℂ))
  have hpair : ContinuousAt (fun t=>(ζ t,A t)) x:=hζ.prodMk hA
  have hHp : ContinuousAt (fun t=>conditionalPrecision n α (ζ t) (A t)) x := by
    exact (hCond.continuousAt (x:=(ζ x,A x))).comp (f:=fun t=>(ζ t,A t)) (x:=x) hpair
  have hd : (conditionalPrecision n α (ζ x) (A x)).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit).ne_zero
  have hi : ContinuousAt (fun t=>(conditionalPrecision n α (ζ t) (A t))⁻¹) x :=
    (continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)).comp (f:=fun t=>conditionalPrecision n α (ζ t) (A t)) (x:=x) hHp
  have hPoly : Continuous (fun p : Matrix (Link 4 n) (RootIndex n) ℂ ×
      Matrix (RootIndex n) (RootIndex n) ℂ=>
      (α:ℂ) • (1 : Matrix (Link 4 n) (Link 4 n) ℂ)-(α:ℂ)^2 • (p.1*p.2*p.1.conjTranspose)) := by
    exact continuous_const.sub
      (((continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose).const_smul ((α:ℂ)^2))
  have hpair' : ContinuousAt (fun t=>(rootBlockMatrix n (ζ t),
      (conditionalPrecision n α (ζ t) (A t))⁻¹)) x:=hQ.prodMk hi
  exact (hPoly.continuousAt (x:=(rootBlockMatrix n (ζ x),
    (conditionalPrecision n α (ζ x) (A x))⁻¹))).comp
      (f:=fun t=>(rootBlockMatrix n (ζ t),(conditionalPrecision n α (ζ t) (A t))⁻¹)) (x:=x) hpair'

lemma continuousAt_generatedPrecision {X : Type*} [TopologicalSpace X] {x : X}
    (n : ℕ) (α : ℝ) (u : X → ℕ → Fin 4 → ℂ) (hu : ContinuousAt u x) :
    ∀j (A : X → Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      ContinuousAt A x → (historyPrecision n j α (u x) (A x)).PosDef →
      ContinuousAt (fun t=>generatedPrecision n α (u t) j (A t)) x := by
  intro j
  induction j with
  | zero=>
    intro A hA hH
    exact continuousAt_eliminatedPrecision n α _ A
      ((continuous_phaseSquare 1).continuousAt.comp hu) hA (by simpa only [historyPrecision_zero] using hH)
  | succ j ih=>
    intro A hA hH
    let K := fun t=>eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u t (j+2) μ)^2) (A t)
    have hK : ContinuousAt K x := continuousAt_eliminatedPrecision _ α _ A
      ((continuous_phaseSquare (j+2)).continuousAt.comp hu) hA
      (conditionalPrecision_posDef n j α (u x) (A x) hH)
    change ContinuousAt (fun t=>generatedPrecision n α (u t) j (K t)) x
    exact ih K hK (historyPrecision_eliminated_posDef n j α (u x) (A x) hH)

def phaseTilt (b : ℕ → Fin 4 → Circle) (t : ℝ) (k : ℕ) (μ : Fin 4) : Circle:=
  b k μ*Circle.exp (if μ=0 then t/(2:ℝ)^k else 0)

lemma phaseTilt_zero (b : ℕ → Fin 4 → Circle) : phaseTilt b 0=b := by
  funext k μ
  simp only [phaseTilt,zero_div,ite_self,Circle.exp_zero,mul_one]

lemma phaseTilt_compatible (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (t : ℝ) :
    ∀k μ,(phaseTilt b t (k+1) μ)^2=phaseTilt b t k μ := by
  intro k μ
  rw [phaseTilt,mul_pow,hb]
  change b k μ*(Circle.exp (if μ=0 then t/(2:ℝ)^(k+1) else 0))^2=
    b k μ*Circle.exp (if μ=0 then t/(2:ℝ)^k else 0)
  congr 1
  rw [←Circle.exp_natCast_mul]
  congr 1
  split_ifs
  · rw [pow_succ]
    field_simp
    ring
  · simp

lemma continuous_phaseTilt (b : ℕ → Fin 4 → Circle) : Continuous (phaseTilt b) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro μ
  unfold phaseTilt
  apply continuous_const.mul
  apply Circle.exp.continuous.comp
  by_cases h : μ=0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma continuous_phaseTilt_complex (b : ℕ → Fin 4 → Circle) :
    Continuous (fun t=>fun k μ=>(phaseTilt b t k μ:ℂ)) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro μ
  simp only [phaseTilt,Circle.coe_mul,Circle.coe_exp]
  by_cases h : μ=0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma continuous_generatedPrecision_tilt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Continuous (fun t=>generatedPrecision n α (fun k μ=>(phaseTilt b t k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(phaseTilt b t (j+1) μ:ℂ)^2))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_generatedPrecision n α _ (continuous_phaseTilt_complex b).continuousAt j
  · have hc : Continuous (fun t=>curlMatrix (scaleIndex n (j+1)) (fun μ=>(phaseTilt b t (j+1) μ:ℂ)^2)) :=
      (continuous_curlMatrix _).comp ((continuous_phaseSquare (j+1)).comp (continuous_phaseTilt_complex b))
    exact (hc.matrix_conjTranspose.matrix_mul hc).continuousAt
  · have hh:=gramMatrix_posDef hα n j (phaseTilt b t) (phaseTilt_compatible b hb t)
    rw [gramMatrix_eq_historyPrecision hα.le] at hh
    exact hh


lemma phaseTilt_holonomy (n : ℕ) (b : ℕ → Fin 4 → Circle) (t : ℝ) :
    ((phaseTilt b t 0 0)^2)^(n+3)=((b 0 0)^2)^(n+3)*Circle.exp (2*(n+3:ℝ)*t) := by
  have he : ((Circle.exp t)^2)^(n+3)=Circle.exp (2*(n+3:ℝ)*t) := by
    rw [←pow_mul,←Circle.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [phaseTilt,ite_true,pow_zero,div_one,mul_pow]
  rw [he]

lemma phaseTilt_nonresonant (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hwind : ((b 0 0)^2)^(n+3)=1) {t : ℝ} (ht : 0<t) (hsmall : t<Real.pi/(2*(n+3)))
    (ψ : AddChar (Site 4 n) ℂ) :
    modeGradient (fun μ=>(phaseTilt b t 0 μ:ℂ)^2) ψ≠0 := by
  apply nonzero_modes_of_holonomy (ψ:=ψ)
  refine ⟨0,?_⟩
  have hr : 0<2*(n+3:ℝ)*t:=by positivity
  have hrpi : 2*(n+3:ℝ)*t<Real.pi := by
    have h:=(lt_div_iff₀ (by positivity : (0:ℝ)<2*(n+3))).mp hsmall
    nlinarith
  have hne : Circle.exp (2*(n+3:ℝ)*t)≠1 := by
    intro he
    have ha:=congrArg (fun z : Circle=>Complex.arg (z:ℂ)) he
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) hrpi.le] at ha
    simp only [Circle.coe_one,Complex.arg_one] at ha
    linarith
  intro he
  have hcircle : ((phaseTilt b t 0 0)^2)^(n+3)=1 := by
    apply Subtype.ext
    simpa only [Circle.coe_pow,Circle.coe_one] using he
  rw [phaseTilt_holonomy,hwind,one_mul] at hcircle
  exact hne hcircle

/-- A continuous scalar inequality on compatible nonresonant phase tilts
extends to every Cartan background. The approach interval may depend on
volume; the inequality constant is unchanged. -/
lemma bound_of_nonresonant (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (f : (ℕ → Fin 4 → Circle) → ℝ) (B : ℝ)
    (hf : ContinuousAt (fun t=>f (phaseTilt b t)) 0)
    (hbound : ∀c : ℕ → Fin 4 → Circle,
      (∀k μ,(c (k+1) μ)^2=c k μ) →
      (∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(c 0 μ:ℂ)^2) ψ≠0) → f c≤B) :
    f b≤B := by
  by_cases hw : ((b 0 0)^2)^(n+3)=1
  · have hR : 0<Real.pi/(2*(n+3:ℝ)):=by positivity
    have hsmall : ∀ᶠt in 𝓝[>] (0:ℝ), 0<t ∧ t<Real.pi/(2*(n+3)) := by
      have hlt : ∀ᶠt in 𝓝 (0:ℝ), t<Real.pi/(2*(n+3)):=Iio_mem_nhds hR
      have hlt' : ∀ᶠt in 𝓝[>] (0:ℝ), t<Real.pi/(2*(n+3)):=Filter.Eventually.filter_mono nhdsWithin_le_nhds hlt
      filter_upwards [self_mem_nhdsWithin,hlt'] with t ht0 htR
      exact ⟨ht0,htR⟩
    have hlim : Tendsto (fun t=>f (phaseTilt b t)) (𝓝[>] (0:ℝ)) (𝓝 (f (phaseTilt b 0))) :=hf.mono_left nhdsWithin_le_nhds
    have hh:=le_of_tendsto hlim (hsmall.mono (fun t ht=>
      hbound (phaseTilt b t) (phaseTilt_compatible b hb t) (phaseTilt_nonresonant n b hw ht.1 ht.2)))
    simpa only [phaseTilt_zero] using hh
  · apply hbound b hb
    intro ψ
    apply nonzero_modes_of_holonomy (ψ:=ψ)
    refine ⟨0,?_⟩
    intro he
    apply hw
    apply Subtype.ext
    simpa only [Circle.coe_pow,Circle.coe_one] using he


theorem generatedPrecision_entry_exp_decay (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (j : ℕ) (e f : Link 4 n) :
    ‖generatedPrecision n 4 (fun k μ=>(b k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2)) e f‖≤
      2*10^10*Real.exp (-precisionDecayRate*dist e f) := by
  apply bound_of_nonresonant n b hb
    (fun c=>‖generatedPrecision n 4 (fun k μ=>(c k μ:ℂ)) j
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(c (j+1) μ:ℂ)^2)) e f‖) _
  · exact ((continuous_generatedPrecision_tilt (by norm_num) n j b hb).matrix_elem e f).norm.continuousAt
  · intro c hc h0
    exact generatedPrecision_entry_exp_decay_of_nonresonant n c hc h0 j e f

theorem generatedPrecision_weighted_row_le (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (j : ℕ) (e : Link 4 n) :
    (∑f : Link 4 n,Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖generatedPrecision n 4 (fun k μ=>(b k μ:ℂ)) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2)) e f‖)≤
      2*10^10*exponentialVolumeBound 4 (precisionDecayRate/2) := by
  apply bound_of_nonresonant n b hb
    (fun c=>∑f : Link 4 n,Real.exp ((precisionDecayRate/2)*dist e f)*
      ‖generatedPrecision n 4 (fun k μ=>(c k μ:ℂ)) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(c (j+1) μ:ℂ)^2)) e f‖) _
  · exact (continuous_finsetSum _ (fun f _=>continuous_const.mul
      (((continuous_generatedPrecision_tilt (by norm_num) n j b hb).matrix_elem e f).norm))).continuousAt
  · intro c hc h0
    exact generatedPrecision_weighted_row_le_of_nonresonant n c hc h0 j e
end BackgroundContinuity

#print axioms continuous_generatedPrecision_tilt
#print axioms bound_of_nonresonant
#print axioms generatedPrecision_entry_exp_decay
#print axioms perturbed_longPolarized_uniform
#print axioms complex_nonprincipal_scaled_gap
#print axioms continuedRegularPart_zero
#print axioms continuedRegularPart_norm_le
#print axioms differentiableOn_continuedRegularPart
#print axioms continuedRegularPart_iteratedDeriv_bound
#print axioms continuedRegularPart_sub_norm_le

#print axioms precisionRadius_pos
#print axioms continuedDiagonal_norm_lower
#print axioms continuedGaugeFactor_norm_lower
#print axioms continuedPrecision_entry_norm_le
#print axioms differentiableOn_continuedPrecision
#print axioms continuedPrecision_iteratedDeriv_bound
#print axioms continuedParameter_actual
#print axioms continuedPrecision_actual
#print axioms continuedPrecision_sub_norm_le

#print axioms clearedPrecision_eq_of_phase
#print axioms continuedPrecision_eq_perturbed_cleared
#print axioms momentumPrecision_periodic
#print axioms real_momentumPrecision_iteratedDeriv_bound
#print axioms multiplier_cleared_eq_multiCoefficient
#print axioms multiplier_cleared_entry_exp_decay
#print axioms multiplier_cleared_weighted_row_le
#print axioms generatedPrecision_weighted_row_le
#print axioms generatedPrecision_identity_weighted_row_le

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
