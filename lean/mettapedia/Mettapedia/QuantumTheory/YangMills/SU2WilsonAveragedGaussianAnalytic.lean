import Mettapedia.Analysis.ComplexLatticeDispersion
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianPrecision
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform analytic regular part of the actual averaged Gaussian reference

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
principal choice is assumed. These are Gaussian regular-part estimates,
not yet an analytic bound for the complete physical precision, spatial
conditional inverse decay, or nonlinear Haar response control. Physical
harmonic modes remain separate from the algebraic bare inverse convention.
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
    apply prod_le_prod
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
  congr 1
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

def radialRadius (δ : ℝ) (k : ℕ) : ℝ:=Real.exp (δ/(2:ℝ)^k)

lemma radialRadius_ge_one {δ : ℝ} (hδ : 0≤δ) (k : ℕ) : 1≤radialRadius δ k := by
  rw [radialRadius,Real.one_le_exp_iff]
  positivity

lemma radialRadius_square (δ : ℝ) (k : ℕ) : (radialRadius δ (k+1))^2=radialRadius δ k := by
  unfold radialRadius
  rw [←Real.exp_nat_mul]
  congr 1
  norm_num only [Nat.cast_ofNat]
  rw [pow_succ]
  field_simp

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
  have hd:=differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν
  have hsub : Metric.closedBall (0:ℂ) (1/8)⊆Metric.ball 0 (1/4) := by
    intro z hz
    have hz' : ‖z‖≤1/8:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    simp only [Metric.mem_ball,dist_zero_right]
    linarith
  have hb:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ)<1/8) (hd.diffContOnCl_ball hsub)
    (fun z hz=>continuedRegularPart_norm_le n u hunit hu _
      (coordinatePerturb_norm (by
        have hz' : ‖z‖=1/8:=by simpa only [Metric.mem_sphere,dist_zero_right] using hz
        linarith) ν) j ψ μ)
  simpa only [regularMajorant,one_div,inv_pow,div_inv_eq_mul] using hb

private lemma norm_lt_quarter_of_near {x y : ℂ} (hx : ‖x‖≤1/8) (hy : ‖y-x‖≤1/16) :
    ‖y‖<1/4 := by
  have h : ‖y‖≤‖y-x‖+‖x‖:=by simpa only [sub_add_cancel] using norm_add_le (y-x) x
  linarith

/-- Uniform first response throughout the inner disc. -/
theorem continuedRegularPart_deriv_bound (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤1/8) :
    ‖deriv (fun w=>continuedRegularPart n u (coordinatePerturb ν w) j ψ μ) z‖≤16*regularMajorant := by
  have hd:=differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν
  have hsub : Metric.closedBall z (1/16)⊆Metric.ball 0 (1/4) := by
    intro w hw
    simp only [Metric.mem_ball,dist_zero_right]
    apply norm_lt_quarter_of_near hz
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hb:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/16) (hd.diffContOnCl_ball hsub)
    (fun w hw=>continuedRegularPart_norm_le n u hunit hu _
      (coordinatePerturb_norm (by
        apply le_of_lt (norm_lt_quarter_of_near hz _)
        have hh : ‖w-z‖=1/16:=by simpa only [Metric.mem_sphere,dist_eq_norm] using hw
        exact hh.le) ν) j ψ μ)
  dsimp only [regularMajorant]
  linarith

/-- Quantitative variation around the actual complete real parameter. -/
theorem continuedRegularPart_sub_norm_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) {z : ℂ} (hz : ‖z‖≤1/8) :
    ‖continuedRegularPart n u (coordinatePerturb ν z) j ψ μ-fullRemainder n 4 u j ψ μ‖≤
      16*regularMajorant*‖z‖ := by
  have hd:=differentiableOn_continuedRegularPart n u hunit hu j ψ μ ν
  have hsub : Metric.closedBall (0:ℂ) (1/8)⊆Metric.ball 0 (1/4) := by
    intro w hw
    have hw' : ‖w‖≤1/8:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    simp only [Metric.mem_ball,dist_zero_right]
    linarith
  have he:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>hd.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hw)))
    (fun w hw=>continuedRegularPart_deriv_bound n u hunit hu j ψ μ ν
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw))
    (convex_closedBall (0:ℂ) (1/8))
    (show (0:ℂ)∈Metric.closedBall 0 (1/8) by simp)
    (show z∈Metric.closedBall 0 (1/8) by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  simpa only [coordinatePerturb_zero,continuedRegularPart_zero n u hunit,sub_zero] using he

#print axioms perturbed_longPolarized_uniform
#print axioms complex_nonprincipal_scaled_gap
#print axioms continuedRegularPart_zero
#print axioms continuedRegularPart_norm_le
#print axioms differentiableOn_continuedRegularPart
#print axioms continuedRegularPart_iteratedDeriv_bound
#print axioms continuedRegularPart_sub_norm_le

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
