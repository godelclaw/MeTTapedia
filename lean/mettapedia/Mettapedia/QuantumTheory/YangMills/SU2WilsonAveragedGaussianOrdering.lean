import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporalSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Gaussian free-energy ordering for the actual averaged Wilson kernel

The finite geometric averaging filter remains valid at every coarse phase.
It identifies the actual `diagonalFlow`, every finest Maxwell alias and the
coarse scalar gauge factor without imposing componentwise genericity. Fine
root choices permute the complete alias family. The character product and
coordinate-permutation identities retain every normalization.

The signed temporal comparison applies when the other three global
holonomies are generic. The actual finite Gram matrix is continuous in all
Cartan phases. Compatible circle-root perturbations therefore extend the
one-coordinate comparison through every degeneracy, using the physical
Gram determinant rather than a massless inverse convention. Unwinding all
four coordinates gives the complete physical charged determinant ordering.

For `0 < alpha <= 1/(104*exp(32))`, chosen before every volume, finite depth
and compatible constant Cartan background, the identity determinant is no
greater than the background determinant. Its logarithmic Gaussian
free-energy correction is nonnegative. The existing exact normalized SU(2)
Haar limit then has a nonnegative limit on these backgrounds. All physical
harmonic reference directions and conditional normalizations are retained.

The phase-continuity and Haar limits fix volume and depth. No uniform
finite-temperature relative error, eventual finite-temperature sign,
nonlinear stability barrier or weak-to-strong entrance follows here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Matrix ComplexOrder Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianOrdering
open SU2WilsonAveragedTemporal SU2WilsonAveragedTemporalSpectrum SU2WilsonAveragedGaussianNoise
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedGaugeCoordinates
open SU2WilsonAveragedGaugePropagator SU2WilsonAveragedPropagatorChain
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination
open Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant

def geometricAliasWeight (L : ℕ) (z : ℂ) (χ : AddChar (ZMod L) ℂ) : ℂ:=
  cycleMean L (z*χ 1)*star (cycleMean L (z*χ 1))

def geometricBarePropagator (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  ((L:ℂ)⁻¹)^2*∑ξ : Fin 4 → AddChar (ZMod L) ℂ,
    (∏ν : Fin 4,geometricAliasWeight L (z ν) (ξ ν))*geometricAliasWeight L (z μ) (ξ μ)*
      (∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))⁻¹

def geometricPropagator (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  geometricBarePropagator L z μ+((A:ℂ)+(B:ℂ)*cycleCos ((z μ)^L))/(α:ℂ)

def geometricFullAliasFactor (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) : ℂ:=
  (∏ξ : Fin 4 → AddChar (ZMod L) ℂ,(∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))^2)*
    modeDetFactor (fun μ=>(z μ)^L-1) (geometricPropagator L α A B z)

lemma geometricBarePropagator_eq (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (μ : Fin 4) :
    geometricBarePropagator L z μ=cyclicBarePropagator L z μ := by
  have he (ν : Fin 4) (χ : AddChar (ZMod L) ℂ) :
      geometricAliasWeight L (z ν) χ=cycleAliasWeight L (z ν) χ:=
    unit_cycleMean_aliasWeight L _ (hz ν) (hgeneric ν) χ
  unfold geometricBarePropagator cyclicBarePropagator
  simp_rw [he]

lemma geometricPropagator_eq (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    geometricPropagator L α A B z=cyclicPropagator L α A B z := by
  funext μ
  rw [geometricPropagator,cyclicPropagator,geometricBarePropagator_eq L z hz hgeneric μ]
  exact add_comm _ _

lemma geometricFullAliasFactor_eq (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    geometricFullAliasFactor L α A B z=2*(4:ℂ)^(L^3)*
      (blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z)
        (actualPoles L z) (cycleCos ((z 0)^L))).det := by
  rw [geometricFullAliasFactor,geometricPropagator_eq L α A B z hz hgeneric]
  exact actual_fineAlias_gauge_factor L α A B hα hAB z hz hgeneric

lemma temporalConstant_cons (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (q : ℂ) :
    temporalStieltjesConstant L α A B (Fin.cons q (Fin.tail z))=temporalStieltjesConstant L α A B z := rfl

lemma actualRows_cons (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (q : ℂ) :
    actualRows L α A B (Fin.cons q (Fin.tail z))=actualRows L α A B z := rfl

lemma actualPoles_cons (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (q : ℂ) :
    actualPoles L (Fin.cons q (Fin.tail z))=actualPoles L z := rfl

def rotatePhase (q : ℂ) (ε : ℝ) : ℂ:=q*Complex.exp ((ε:ℂ)*Complex.I)

lemma rotatePhase_norm (q : ℂ) (hq : ‖q‖=1) (ε : ℝ) : ‖rotatePhase q ε‖=1 := by
  rw [rotatePhase,norm_mul,hq,Complex.norm_exp_ofReal_mul_I,one_mul]

lemma rotatePhase_zero (q : ℂ) : rotatePhase q 0=q := by simp [rotatePhase]

lemma continuous_rotatePhase (q : ℂ) : Continuous (rotatePhase q) := by
  unfold rotatePhase
  fun_prop

lemma rotatePhase_eventually_generic (L : ℕ) [NeZero L] (q : ℂ) :
    ∀ᶠε : ℝ in 𝓝[>] 0,1-(rotatePhase q ε)^L≠0 := by
  by_cases hq : q^L=1
  · have hL : 0<(L:ℝ):=by exact_mod_cast NeZero.pos L
    have hsmall0 : ∀ᶠε : ℝ in 𝓝 0,ε<Real.pi/(L:ℝ):=
      Iio_mem_nhds (show (0:ℝ)<Real.pi/(L:ℝ) by positivity)
    have hsmall : ∀ᶠε : ℝ in 𝓝[>] 0,ε<Real.pi/(L:ℝ):=
      hsmall0.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεsmall
    intro he
    have heq : Complex.exp ((((L:ℝ)*ε:ℝ):ℂ)*Complex.I)=1 := by
      have hh:=sub_eq_zero.mp he
      rw [rotatePhase,mul_pow,hq,one_mul,←Complex.exp_nat_mul] at hh
      convert hh.symm using 1 <;> push_cast <;> congr 1 <;> ring
    have hangle : 0<(L:ℝ)*ε:=mul_pos hL hε
    have hangleπ : (L:ℝ)*ε<Real.pi:=by
      have h:=(lt_div_iff₀ hL).mp hεsmall
      simpa only [mul_comm] using h
    have hinj:=Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x:=((((L:ℝ)*ε:ℝ):ℂ)*Complex.I)) (y:=0)
      (by simp only [Complex.mul_I_im,Complex.ofReal_re];linarith [Real.pi_pos])
      (by simpa only [Complex.mul_I_im,Complex.ofReal_re] using hangleπ.le)
      (by simp only [Complex.zero_im];linarith [Real.pi_pos])
      (by simpa only [Complex.zero_im] using Real.pi_pos.le)
      (by simpa only [Complex.exp_zero] using heq)
    have hi:=congrArg Complex.im hinj
    simp only [Complex.mul_I_im,Complex.ofReal_re,Complex.zero_im] at hi
    linarith
  · have hc : ContinuousAt (fun ε : ℝ=>1-(rotatePhase q ε)^L) 0:=by
      have h:=(continuous_rotatePhase q).pow L
      exact (continuous_const.sub h).continuousAt
    exact (hc.eventually_ne (by simpa only [rotatePhase_zero] using sub_ne_zero.mpr (Ne.symm hq))).filter_mono nhdsWithin_le_nhds


lemma unit_fineAliasMass_nonneg (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (ξ : Fin 4 → AddChar (ZMod L) ℂ) (μ : Fin 4) :
    0≤cycleSymbol (z μ*ξ μ 1) := by
  rw [unit_cycleSymbol_eq_norm _ (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])]
  exact_mod_cast sq_nonneg ‖z μ*ξ μ 1-1‖

lemma unit_fineAliasMass_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0)
    (ξ : Fin 4 → AddChar (ZMod L) ℂ) : 0<∑μ : Fin 4,cycleSymbol (z μ*ξ μ 1) := by
  apply sum_pos' (fun μ _=>unit_fineAliasMass_nonneg L z hz ξ μ)
  refine ⟨(0:Fin 3).succ,mem_univ _,?_⟩
  exact unit_cycleSymbol_pos (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])
    (one_sub_mul_char_ne_zero L _ (hsp 0) (ξ (0:Fin 3).succ))

lemma continuous_geometricAliasWeight (L : ℕ) (χ : AddChar (ZMod L) ℂ) :
    Continuous (fun q : ℂ=>geometricAliasWeight L q χ) := by
  unfold geometricAliasWeight cycleMean
  fun_prop

lemma continuousAt_cycleSymbol_comp {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (x : X) (hf : ContinuousAt f x) (hn : f x≠0) :
    ContinuousAt (fun y=>cycleSymbol (f y)) x :=
  (continuousAt_const.sub hf).sub (hf.inv₀ hn)

lemma continuousAt_cycleCos_comp {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (x : X) (hf : ContinuousAt f x) (hn : f x≠0) :
    ContinuousAt (fun y=>cycleCos (f y)) x :=
  (hf.add (hf.inv₀ hn)).div_const 2

lemma continuousAt_fineAliasMass (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (ξ : Fin 4 → AddChar (ZMod L) ℂ) :
    ContinuousAt (fun w : Fin 4 → ℂ=>∑μ : Fin 4,cycleSymbol (w μ*ξ μ 1)) z := by
  apply tendsto_finsetSum
  intro μ _
  have hev : ContinuousAt (fun w : Fin 4 → ℂ=>w μ) z:=(continuous_apply μ).continuousAt
  exact continuousAt_cycleSymbol_comp _ _ (hev.mul continuousAt_const)
    (mul_ne_zero (unit_phase_ne_zero (hz μ)) ((ξ μ).val_isUnit 1).ne_zero)

lemma continuousAt_geometricBarePropagator (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (μ : Fin 4) :
    ContinuousAt (fun w : Fin 4 → ℂ=>geometricBarePropagator L w μ) z := by
  apply ContinuousAt.mul continuousAt_const
  apply tendsto_finsetSum
  intro ξ _
  have hw (ν : Fin 4) : ContinuousAt (fun w : Fin 4 → ℂ=>geometricAliasWeight L (w ν) (ξ ν)) z:=
    ((continuous_geometricAliasWeight L (ξ ν)).comp (continuous_apply ν)).continuousAt
  exact ((tendsto_finsetProd univ (fun ν _=>hw ν)).mul (hw μ)).mul
    ((continuousAt_fineAliasMass L z hz ξ).inv₀ (ne_of_gt (unit_fineAliasMass_pos L z hz hsp ξ)))

lemma continuousAt_geometricPropagator (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (μ : Fin 4) :
    ContinuousAt (fun w : Fin 4 → ℂ=>geometricPropagator L α A B w μ) z := by
  apply ContinuousAt.add (continuousAt_geometricBarePropagator L z hz hsp μ)
  apply ContinuousAt.div_const
  apply ContinuousAt.add continuousAt_const
  apply ContinuousAt.mul continuousAt_const
  exact continuousAt_cycleCos_comp _ _ ((continuous_apply μ).pow L).continuousAt
    (pow_ne_zero L (unit_phase_ne_zero (hz μ)))

lemma continuousAt_geometricFullAliasFactor (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) :
    ContinuousAt (fun w : Fin 4 → ℂ=>geometricFullAliasFactor L α A B w) z := by
  apply ContinuousAt.mul
  · exact tendsto_finsetProd univ (fun ξ _=>(continuousAt_fineAliasMass L z hz ξ).pow 2)
  · apply tendsto_finsetSum
    intro μ _
    have hev : ContinuousAt (fun w : Fin 4 → ℂ=>w μ) z:=(continuous_apply μ).continuousAt
    have hg : ContinuousAt (fun w : Fin 4 → ℂ=>(w μ)^L-1) z:=(hev.pow L).sub_const 1
    exact (hg.star.mul hg).mul
      (tendsto_finsetProd (univ.erase μ) (fun ν _=>continuousAt_geometricPropagator L α A B z hz hsp ν))

lemma continuous_blockDet_parameter {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) :
    Continuous (fun X : ℂ=>(blockMatrix C V t X).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i with
  | inl i=>
    cases j with
    | inl j=>exact continuous_const
    | inr j=>exact continuous_const
  | inr i=>
    cases j with
    | inl j=>exact continuous_const
    | inr j=>
      change Continuous (fun X : ℂ=>Matrix.diagonal (fun k=>(t k:ℂ)-X) i j)
      by_cases hij : i=j <;> simp only [Matrix.diagonal_apply,hij,ite_true,ite_false] <;> fun_prop

/-- The actual finite geometric filter identifies the cleared temporal
polynomial also at the periodic endpoint. Only spatial genericity is needed. -/
theorem geometricFullAliasFactor_eq_all_time (L : ℕ) [NeZero L] (α A B : ℝ)
    (hα : 0<α) (hAB : 0≤A+B) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (q : ℂ) (hq : ‖q‖=1) :
    geometricFullAliasFactor L α A B (Fin.cons q (Fin.tail z))=2*(4:ℂ)^(L^3)*
      (blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z)
        (actualPoles L z) (cycleCos (q^L))).det := by
  let Z : ℝ → Fin 4 → ℂ:=fun ε=>Fin.cons (rotatePhase q ε) (Fin.tail z)
  have hZ : Continuous Z := by
    apply continuous_pi
    intro μ
    refine Fin.cases ?_ (fun ν=>?_) μ
    · exact continuous_rotatePhase q
    · exact continuous_const
  have hZu (ε : ℝ) (μ : Fin 4) : ‖Z ε μ‖=1 := by
    refine Fin.cases ?_ (fun ν=>?_) μ
    · exact rotatePhase_norm q hq ε
    · exact hz ν.succ
  have hZsp (ε : ℝ) (μ : Fin 3) : 1-(Z ε μ.succ)^L≠0:=hsp μ
  have hleft : ContinuousAt (fun ε : ℝ=>geometricFullAliasFactor L α A B (Z ε)) 0:=
    (continuousAt_geometricFullAliasFactor L α A B (Z 0) (hZu 0) (hZsp 0)).comp hZ.continuousAt
  have harg : ContinuousAt (fun ε : ℝ=>cycleCos ((rotatePhase q ε)^L)) 0 := by
    apply continuousAt_cycleCos_comp
    · exact ((continuous_rotatePhase q).pow L).continuousAt
    · rw [rotatePhase_zero]
      exact pow_ne_zero L (unit_phase_ne_zero hq)
  have hright : ContinuousAt (fun ε : ℝ=>2*(4:ℂ)^(L^3)*
      (blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z)
        (actualPoles L z) (cycleCos ((rotatePhase q ε)^L))).det) 0:=
    continuousAt_const.mul ((continuous_blockDet_parameter _ _ _).continuousAt.comp harg)
  have heq : ∀ᶠε : ℝ in 𝓝[>] 0,geometricFullAliasFactor L α A B (Z ε)=2*(4:ℂ)^(L^3)*
      (blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z)
        (actualPoles L z) (cycleCos ((rotatePhase q ε)^L))).det := by
    filter_upwards [rotatePhase_eventually_generic L q] with ε hε
    have hgen (μ : Fin 4) : 1-(Z ε μ)^L≠0:=Fin.cases hε (fun ν=>hsp ν) μ
    have h:=geometricFullAliasFactor_eq L α A B hα hAB (Z ε) (hZu ε) hgen
    simpa only [Z,temporalConstant_cons,actualRows_cons,actualPoles_cons,Fin.cons_zero] using h
  have htleft:=hleft.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have htright:=hright.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have he:=tendsto_nhds_unique (htleft.congr' heq) htright
  simpa only [Z,rotatePhase_zero] using he

lemma longRawSymbol_geometric_star_product (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (χ : LongFiber n J ψ) (μ : Fin 4) :
    longRawSymbol n u J χ.val μ*star (longRawSymbol n u J χ.val μ)=
      ((2:ℂ)^J)^2*(∏ν : Fin 4,geometricAliasWeight (2^J) (baseFinePhase n J ψ u ν)
        (phaseAliasMap n J ψ χ ν))*
        geometricAliasWeight (2^J) (baseFinePhase n J ψ u μ) (phaseAliasMap n J ψ χ μ) := by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  have hw (ν : Fin 4) :
      cycleMean (2^J) ((u J ν)^2*χ.val (step ν))*
        star (cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))=
      geometricAliasWeight (2^J) (baseFinePhase n J ψ u ν) (phaseAliasMap n J ψ χ ν) := by
    rw [finePhase_eq_base_alias]
    rfl
  rw [longRawSymbol_eq_cycleMean n u hu J χ.val μ]
  simp only [star_mul,star_pow,star_ofNat,star_prod]
  calc
    _=((2:ℂ)^J)^2*
      ((∏ν : Fin 4,cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))*
        (∏ν : Fin 4,star (cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))))*
      (cycleMean (2^J) ((u J μ)^2*χ.val (step μ))*
        star (cycleMean (2^J) ((u J μ)^2*χ.val (step μ)))) := by ring
    _=_ := by rw [←prod_mul_distrib];simp_rw [hw]

theorem diagonalFlow_zero_bare_geometric (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ=
      geometricBarePropagator (2^(j+1)) (baseFinePhase n (j+1) ψ u) μ := by
  letI : NeZero ((2:ℕ)^(j+1)):=⟨pow_ne_zero (j+1) (by decide)⟩
  rw [diagonalFlow_zero_long_alias]
  have ht (χ : LongFiber n (j+1) ψ) :
      longRawSymbol n u (j+1) χ.val μ*
        barePropagator (fun ν=>(u (j+1) ν)^2) χ.val μ*
        star (longRawSymbol n u (j+1) χ.val μ)=
      ((2:ℂ)^(j+1))^2*
        ((∏ν : Fin 4,geometricAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u ν)
            (phaseAliasMap n (j+1) ψ χ ν))*
          geometricAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u μ)
            (phaseAliasMap n (j+1) ψ χ μ)*
          (∑ν : Fin 4,cycleSymbol (baseFinePhase n (j+1) ψ u ν*
            phaseAliasMap n (j+1) ψ χ ν 1))⁻¹) := by
    rw [mul_right_comm _ _ (star (longRawSymbol n u (j+1) χ.val μ)),
      longRawSymbol_geometric_star_product n (j+1) ψ u hu χ μ]
    rw [barePropagator,modeLaplacian_cycleSymbol _ (by intro ν;rw [norm_pow,hunit,one_pow])]
    have hph (ν : Fin 4) := finePhase_eq_base_alias n (j+1) ψ u χ ν
    simp_rw [hph]
    simp only [baseFinePhase]
    ring
  simp_rw [ht]
  rw [←mul_sum,←mul_assoc,longScale_coefficient]
  unfold geometricBarePropagator
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  have h:=Equiv.sum_comp (phaseAliasEquiv n (j+1) ψ)
    (fun ξ : Fin 4 → AddChar (ZMod (2^(j+1))) ℂ=>
      (∏ν : Fin 4,geometricAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u ν) (ξ ν))*
        geometricAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u μ) (ξ μ)*
        (∑ν : Fin 4,cycleSymbol (baseFinePhase n (j+1) ψ u ν*ξ ν 1))⁻¹)
  exact h


theorem diagonalFlow_bare_geometric (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ=
      geometricPropagator (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
        (baseFinePhase n (j+1) ψ u) μ := by
  rw [diagonalFlow_noise_decomposition n α u hunit hu]
  simp only [Pi.add_apply]
  rw [diagonalFlow_zero_bare_geometric n j u hu hunit ψ μ]
  unfold geometricPropagator
  rw [baseFinePhase_power n (j+1) ψ u hu]
  conv_lhs=>rw [add_comm]
  congr 1
  have hp : ‖(u 0 μ)^2*ψ (step μ)‖=1:=by
    rw [norm_mul,norm_pow,hunit,one_pow,AddChar.norm_apply,one_mul]
  rw [noiseProfile,affineProfile,phaseCos_eq_re,unit_cycleCos_eq_re _ hp]
  ring


lemma geometricAliasWeight_nonneg (L : ℕ) (q : ℂ) (χ : AddChar (ZMod L) ℂ) :
    0≤geometricAliasWeight L q χ:=mul_star_self_nonneg _

lemma geometricBarePropagator_nonneg (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (μ : Fin 4) : 0≤geometricBarePropagator L z μ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast NeZero.pos L
  apply mul_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) 2)
  apply sum_nonneg
  intro ξ _
  exact mul_nonneg (mul_nonneg
    (prod_nonneg (fun ν _=>geometricAliasWeight_nonneg L _ (ξ ν)))
    (geometricAliasWeight_nonneg L _ (ξ μ)))
    (inv_nonneg.mpr (sum_nonneg (fun ν _=>unit_fineAliasMass_nonneg L z hz ξ ν)))

lemma geometricPropagator_pos (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α)
    (hB : 0≤B) (hAB : 1≤A-B) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (μ : Fin 4) :
    0<geometricPropagator L α A B z μ := by
  apply add_pos_of_nonneg_of_pos (geometricBarePropagator_nonneg L z hz μ)
  have hq : ‖(z μ)^L‖=1:=by rw [norm_pow,hz,one_pow]
  have hc : -1≤((z μ)^L).re := by
    have h:=Complex.abs_re_le_norm ((z μ)^L)
    rw [hq] at h
    exact neg_le_of_abs_le h
  have hn : 0<A+B*((z μ)^L).re := by
    have hp:=mul_le_mul_of_nonneg_left hc hB
    nlinarith
  rw [unit_cycleCos_eq_re _ hq]
  exact_mod_cast div_pos hn hα

lemma geometricFullAliasFactor_pos (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α)
    (hB : 0≤B) (hAB : 1≤A-B) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) : 0<geometricFullAliasFactor L α A B z := by
  apply mul_pos
  · exact prod_pos (fun ξ _=>pow_pos (unit_fineAliasMass_pos L z hz hsp ξ) 2)
  · apply sum_pos'
    · intro μ _
      exact mul_nonneg (star_mul_self_nonneg _) (prod_nonneg
        (fun ν _=>(geometricPropagator_pos L α A B hα hB hAB z hz ν).le))
    · refine ⟨(0:Fin 3).succ,mem_univ _,mul_pos ?_ ?_⟩
      · rw [unit_gradient_square _ (by rw [norm_pow,hz,one_pow])]
        exact unit_cycleSymbol_pos (by rw [norm_pow,hz,one_pow]) (hsp 0)
      · exact prod_pos (fun ν _=>geometricPropagator_pos L α A B hα hB hAB z hz ν)

def cyclicGeometricProduct (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (N : ℕ) [NeZero N] (w : ℂ) : ℂ:=
  ∏χ : AddChar (ZMod N) ℂ,geometricFullAliasFactor L α A B
    (Fin.cons (principalFinePhase L (w*χ 1)) (Fin.tail z))

lemma cyclicGeometricProduct_eq (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0)
    (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    cyclicGeometricProduct L α A B z N w=(2*(4:ℂ)^(L^3))^N*
      cyclicBlockProduct N (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) w := by
  have he (χ : AddChar (ZMod N) ℂ) :
      geometricFullAliasFactor L α A B (Fin.cons (principalFinePhase L (w*χ 1)) (Fin.tail z))=
        2*(4:ℂ)^(L^3)*(blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z)
          (actualPoles L z) (cycleCos (w*χ 1))).det := by
    rw [geometricFullAliasFactor_eq_all_time L α A B hα hAB z hz hsp _ (principalFinePhase_norm _ _),
      principalFinePhase_power L _ (by rw [norm_mul,hw,AddChar.norm_apply,one_mul])]
  unfold cyclicGeometricProduct
  simp_rw [he]
  rw [prod_mul_distrib]
  simp only [prod_const,card_univ,AddChar.card_eq,ZMod.card,cyclicBlockProduct]

lemma cyclicGeometricProduct_pos (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α)
    (hB : 0≤B) (hAB : 1≤A-B) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (N : ℕ) [NeZero N] (w : ℂ) :
    0<cyclicGeometricProduct L α A B z N w := by
  apply prod_pos
  intro χ _
  apply geometricFullAliasFactor_pos L α A B hα hB hAB
    (Fin.cons (principalFinePhase L (w*χ 1)) (Fin.tail z)) _ (fun μ=>hsp μ)
  intro μ
  refine Fin.cases ?_ (fun ν=>?_) μ
  · exact principalFinePhase_norm L _
  · exact hz ν.succ

/-- The cyclic product of actual finite geometric filters, including the
periodic temporal modes, is minimized by its periodic reference. -/
theorem cyclicGeometricProduct_norm_mono (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (hL : 2≤L) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicGeometricProduct L α A B z N 1‖≤‖cyclicGeometricProduct L α A B z N w‖ := by
  obtain ⟨q,hq,_,hqgen⟩:=exists_unit_root_cos L 0 (by norm_num) (by norm_num)
  let z':=Fin.cons q (Fin.tail z)
  have hz' (μ : Fin 4) : ‖z' μ‖=1:=Fin.cases hq (fun ν=>hz ν.succ) μ
  have hg (μ : Fin 4) : 1-(z' μ)^L≠0:=Fin.cases hqgen (fun ν=>hsp ν) μ
  have h:=actual_cyclic_norm_mono α hα hsmall A B hB hA hAB L hL z' hz' hg N w hw
  simp only [z',temporalConstant_cons,actualRows_cons,actualPoles_cons] at h
  rw [cyclicGeometricProduct_eq L α A B hα (by linarith) z hz hsp N 1 (by norm_num),
    cyclicGeometricProduct_eq L α A B hα (by linarith) z hz hsp N w hw,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem cyclicGeometricProduct_le (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (hL : 2≤L) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0) (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    cyclicGeometricProduct L α A B z N 1≤cyclicGeometricProduct L α A B z N w := by
  have h:=cyclicGeometricProduct_norm_mono α hα hsmall A B hB hA hAB L hL z hz hsp N w hw
  have h1:=(cyclicGeometricProduct_pos L α A B hα hB hAB z hz hsp N 1).le
  have hw':=(cyclicGeometricProduct_pos L α A B hα hB hAB z hz hsp N w).le
  apply Complex.le_def.mpr
  constructor
  · simpa only [Complex.re_eq_norm.mpr h1,Complex.re_eq_norm.mpr hw'] using h
  · exact (Complex.le_def.mp h1).2.symm.trans (Complex.le_def.mp hw').2


def charMulEquiv (L : ℕ) [NeZero L] (δ : AddChar (ZMod L) ℂ) :
    AddChar (ZMod L) ℂ ≃ AddChar (ZMod L) ℂ where
  toFun χ:=δ*χ
  invFun χ:=negCharEquiv L δ*χ
  left_inv χ:=by
    ext x
    change δ (-x)*(δ x*χ x)=χ x
    rw [AddChar.map_neg_eq_inv]
    field_simp [(δ.val_isUnit x).ne_zero]
  right_inv χ:=by
    ext x
    change δ x*(δ (-x)*χ x)=χ x
    rw [AddChar.map_neg_eq_inv]
    field_simp [(δ.val_isUnit x).ne_zero]

def aliasTranslationEquiv (L : ℕ) [NeZero L] (δ : Fin 4 → AddChar (ZMod L) ℂ) :
    (Fin 4 → AddChar (ZMod L) ℂ) ≃ (Fin 4 → AddChar (ZMod L) ℂ) where
  toFun ξ μ:=charMulEquiv L (δ μ) (ξ μ)
  invFun ξ μ:=(charMulEquiv L (δ μ)).symm (ξ μ)
  left_inv ξ:=by funext μ;exact (charMulEquiv L (δ μ)).symm_apply_apply _
  right_inv ξ:=by funext μ;exact (charMulEquiv L (δ μ)).apply_symm_apply _

lemma branchRatio_power (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hp : ∀μ,(z μ)^L=(w μ)^L) (μ : Fin 4) : (w μ/z μ)^L=1 := by
  rw [div_pow,←hp μ]
  exact div_self (pow_ne_zero L (unit_phase_ne_zero (hz μ)))

def branchShift (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hp : ∀μ,(z μ)^L=(w μ)^L) (μ : Fin 4) : AddChar (ZMod L) ℂ:=
  (characterRootEquiv L).symm ⟨w μ/z μ,branchRatio_power L z w hz hp μ⟩

lemma branchShift_phase (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hp : ∀μ,(z μ)^L=(w μ)^L) (ξ : Fin 4 → AddChar (ZMod L) ℂ) (μ : Fin 4) :
    z μ*(aliasTranslationEquiv L (branchShift L z w hz hp) ξ) μ 1=w μ*ξ μ 1 := by
  change z μ*((branchShift L z w hz hp μ) 1*ξ μ 1)=w μ*ξ μ 1
  rw [branchShift,characterRootEquiv_symm_apply]
  field_simp [unit_phase_ne_zero (hz μ)]

/-- The finite geometric alias sum depends only on coarse phases. Fine
root choices permute the complete alias family without changing a factor. -/
theorem geometricBarePropagator_branch (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hp : ∀μ,(z μ)^L=(w μ)^L) (μ : Fin 4) :
    geometricBarePropagator L z μ=geometricBarePropagator L w μ := by
  let e:=aliasTranslationEquiv L (branchShift L z w hz hp)
  have hphase (ξ : Fin 4 → AddChar (ZMod L) ℂ) (ν : Fin 4) :
      z ν*(e ξ) ν 1=w ν*ξ ν 1:=branchShift_phase L z w hz hp ξ ν
  have hweight (ξ : Fin 4 → AddChar (ZMod L) ℂ) (ν : Fin 4) :
      geometricAliasWeight L (z ν) ((e ξ) ν)=geometricAliasWeight L (w ν) (ξ ν) := by
    unfold geometricAliasWeight
    rw [hphase]
  let f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ:=fun ξ=>
    (∏ν : Fin 4,geometricAliasWeight L (z ν) (ξ ν))*geometricAliasWeight L (z μ) (ξ μ)*
      (∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))⁻¹
  unfold geometricBarePropagator
  refine congrArg (fun x : ℂ => ((L:ℂ)⁻¹)^2 * x) ?_
  calc
    _=∑ξ : Fin 4 → AddChar (ZMod L) ℂ,f (e ξ):=(Equiv.sum_comp e f).symm
    _=_:=by
      apply sum_congr rfl
      intro ξ _
      dsimp only [f]
      simp_rw [hweight,hphase]

theorem geometricPropagator_branch (L : ℕ) [NeZero L] (α A B : ℝ) (z w : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hp : ∀μ,(z μ)^L=(w μ)^L) :
    geometricPropagator L α A B z=geometricPropagator L α A B w := by
  funext μ
  rw [geometricPropagator,geometricPropagator,geometricBarePropagator_branch L z w hz hp,hp]

lemma fineAliasProduct_branch (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hp : ∀μ,(z μ)^L=(w μ)^L) :
    (∏ξ : Fin 4 → AddChar (ZMod L) ℂ,(∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))^2)=
      ∏ξ : Fin 4 → AddChar (ZMod L) ℂ,(∑ν : Fin 4,cycleSymbol (w ν*ξ ν 1))^2 := by
  let e:=aliasTranslationEquiv L (branchShift L z w hz hp)
  let f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ:=fun ξ=>(∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))^2
  have hphase (ξ : Fin 4 → AddChar (ZMod L) ℂ) (ν : Fin 4) :
      z ν*(e ξ) ν 1=w ν*ξ ν 1:=branchShift_phase L z w hz hp ξ ν
  calc
    _=∏ξ : Fin 4 → AddChar (ZMod L) ℂ,f (e ξ):=(Equiv.prod_comp e f).symm
    _=_:=by
      apply prod_congr rfl
      intro ξ _
      dsimp only [f]
      simp_rw [hphase]

theorem geometricFullAliasFactor_branch (L : ℕ) [NeZero L] (α A B : ℝ) (z w : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hp : ∀μ,(z μ)^L=(w μ)^L) :
    geometricFullAliasFactor L α A B z=geometricFullAliasFactor L α A B w := by
  rw [geometricFullAliasFactor,geometricFullAliasFactor,fineAliasProduct_branch L z w hz hp,
    geometricPropagator_branch L α A B z w hz hp]
  simp_rw [hp]


def longAllFiberEquiv (n J : ℕ) : AddChar (Site 4 (scaleIndex n J)) ℂ ≃
    (ψ : AddChar (Site 4 n) ℂ) × LongFiber n J ψ where
  toFun χ:=⟨longRestrictChar n J χ,⟨χ,rfl⟩⟩
  invFun p:=p.2.val
  left_inv χ:=rfl
  right_inv p:=by
    rcases p with ⟨ψ,χ,hχ⟩
    cases hχ
    rfl

lemma longAllFiber_product (n J : ℕ) (f : AddChar (Site 4 (scaleIndex n J)) ℂ → ℂ) :
    (∏χ,f χ)=∏ψ : AddChar (Site 4 n) ℂ,∏ξ : LongFiber n J ψ,f ξ.val := by
  have h:=Equiv.prod_comp (longAllFiberEquiv n J)
    (fun p : (ψ : AddChar (Site 4 n) ℂ) × LongFiber n J ψ=>f p.2.val)
  simpa only [Fintype.prod_sigma,longAllFiberEquiv,Equiv.coe_fn_mk] using h

lemma longFiber_fineAlias_product (n J : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) :
    (∏χ : LongFiber n J ψ,(modeLaplacian (fun ν=>(u J ν)^2) χ.val)^2)=
      ∏ξ : Fin 4 → AddChar (ZMod (2^J)) ℂ,
        (∑ν : Fin 4,cycleSymbol (baseFinePhase n J ψ u ν*ξ ν 1))^2 := by
  let f : (Fin 4 → AddChar (ZMod (2^J)) ℂ) → ℂ:=fun ξ=>
    (∑ν : Fin 4,cycleSymbol (baseFinePhase n J ψ u ν*ξ ν 1))^2
  have he (χ : LongFiber n J ψ) : (modeLaplacian (fun ν=>(u J ν)^2) χ.val)^2=
      f (phaseAliasMap n J ψ χ) := by
    rw [modeLaplacian_cycleSymbol _ (by intro ν;rw [norm_pow,hunit,one_pow])]
    dsimp only [f]
    simp_rw [finePhase_eq_base_alias n J ψ u χ]
    rfl
  simp_rw [he]
  exact Equiv.prod_comp (phaseAliasEquiv n J ψ) f

/-- Complete actual diagonal determinant factorization without a
componentwise nonzero-phase assumption. The algebraic bare-zero convention
is retained; equality with the physical determinant has its own premise. -/
theorem diagonalDeterminant_geometric (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1) :
    diagonalDeterminant n α u j=(α:ℂ)^(4*historyCellCount n j)*
      ∏ψ : AddChar (Site 4 n) ℂ,geometricFullAliasFactor (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
        (baseFinePhase n (j+1) ψ u) := by
  have hpoint (ψ : AddChar (Site 4 n) ℂ) :
      (∏χ : LongFiber n (j+1) ψ,(modeLaplacian (fun ν=>(u (j+1) ν)^2) χ.val)^2)*
        modeDetFactor (modeGradient (fun μ=>(u 0 μ)^2) ψ)
          (diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ)=
        geometricFullAliasFactor (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
          (baseFinePhase n (j+1) ψ u) := by
    have hd : (fun μ=>(baseFinePhase n (j+1) ψ u μ)^(2^(j+1))-1)=
        modeGradient (fun μ=>(u 0 μ)^2) ψ := by
      funext μ
      rw [baseFinePhase_power n (j+1) ψ u hu]
      rfl
    have hD : geometricPropagator (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
        (baseFinePhase n (j+1) ψ u)=
        diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ:=
      funext (fun μ=>(diagonalFlow_bare_geometric n j α u hu hunit ψ μ).symm)
    rw [longFiber_fineAlias_product n (j+1) u hu hunit ψ,geometricFullAliasFactor,hd,hD]
  have hprod:=prod_congr (s₁:=univ) (s₂:=univ) rfl (fun ψ _=>hpoint ψ)
  rw [prod_mul_distrib] at hprod
  unfold diagonalDeterminant factorProduct
  rw [longAllFiber_product n (j+1)]
  rw [mul_assoc,hprod]

def coarseCharacterEquiv (n : ℕ) : (Fin 4 → AddChar (ZMod (n+3)) ℂ) ≃ AddChar (Site 4 n) ℂ:=
  (Equiv.piCongrRight (fun _ : Fin 4=>(AddChar.zmodAddEquiv (n:=n+3)).symm.toEquiv)).trans
    (momentumEquiv n)

lemma coarseCharacterEquiv_step (n : ℕ) (ξ : Fin 4 → AddChar (ZMod (n+3)) ℂ) (μ : Fin 4) :
    coarseCharacterEquiv n ξ (step μ)=ξ μ 1 := by
  change momentumChar n (fun ν=>(AddChar.zmodAddEquiv (n:=n+3)).symm (ξ ν)) (step μ)=ξ μ 1
  rw [momentumChar_step]
  have h:=(AddChar.zmodAddEquiv (n:=n+3)).apply_symm_apply (ξ μ)
  exact DFunLike.congr_fun h 1

def canonicalFinePhases (L : ℕ) {N : ℕ} (ζ : Fin 4 → ℂ) (ξ : Fin 4 → AddChar (ZMod N) ℂ)
    (μ : Fin 4) : ℂ:=principalFinePhase L (ζ μ*ξ μ 1)

lemma baseFinePhase_canonical_power (n J : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ξ : Fin 4 → AddChar (ZMod (n+3)) ℂ) (μ : Fin 4) :
    (baseFinePhase n J (coarseCharacterEquiv n ξ) u μ)^(2^J)=
      (canonicalFinePhases (2^J) (fun ν=>(u 0 ν)^2) ξ μ)^(2^J) := by
  rw [baseFinePhase_power n J _ u hu,coarseCharacterEquiv_step]
  symm
  apply principalFinePhase_power
  rw [norm_mul,norm_pow,hunit,one_pow,AddChar.norm_apply,one_mul]


def canonicalDeterminantProduct (L : ℕ) [NeZero L] (α A B : ℝ) (N : ℕ) [NeZero N] (ζ : Fin 4 → ℂ) : ℂ:=
  ∏ξ : Fin 4 → AddChar (ZMod N) ℂ,geometricFullAliasFactor L α A B (canonicalFinePhases L ζ ξ)

lemma diagonalDeterminant_canonical (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1) :
    diagonalDeterminant n α u j=(α:ℂ)^(4*historyCellCount n j)*
      canonicalDeterminantProduct (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) (n+3)
        (fun μ=>(u 0 μ)^2) := by
  rw [diagonalDeterminant_geometric n j α u hu hunit]
  congr 1
  unfold canonicalDeterminantProduct
  rw [←Equiv.prod_comp (coarseCharacterEquiv n) (fun ψ=>geometricFullAliasFactor (2^(j+1)) α
    (noiseA (j+1)) (noiseB (j+1)) (baseFinePhase n (j+1) ψ u))]
  apply prod_congr rfl
  intro ξ _
  exact geometricFullAliasFactor_branch _ _ _ _ _ _ (baseFinePhase_norm n (j+1) _ u hunit)
    (baseFinePhase_canonical_power n (j+1) u hu hunit ξ)

def spatialFinePhases (L : ℕ) {N : ℕ} (ζ : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod N) ℂ) : Fin 4 → ℂ:=
  Fin.cons 1 (fun μ=>principalFinePhase L (ζ μ.succ*σ μ 1))

lemma canonicalDeterminantProduct_time_split (L : ℕ) [NeZero L] (α A B : ℝ) (N : ℕ) [NeZero N]
    (ζ : Fin 4 → ℂ) :
    canonicalDeterminantProduct L α A B N ζ=
      ∏σ : Fin 3 → AddChar (ZMod N) ℂ,cyclicGeometricProduct L α A B
        (spatialFinePhases L ζ σ) N (ζ 0) := by
  unfold canonicalDeterminantProduct
  rw [cyclic_prod_split N]
  apply prod_congr rfl
  intro σ _
  unfold cyclicGeometricProduct
  apply prod_congr rfl
  intro χ _
  congr 1
  funext μ
  refine Fin.cases ?_ (fun ν=>?_) μ
  · rfl
  · rfl


lemma spatialFinePhases_norm (L : ℕ) {N : ℕ} (ζ : Fin 4 → ℂ)
    (σ : Fin 3 → AddChar (ZMod N) ℂ) (μ : Fin 4) : ‖spatialFinePhases L ζ σ μ‖=1 :=
  Fin.cases (by norm_num [spatialFinePhases]) (fun _=>principalFinePhase_norm _ _) μ

lemma spatialFinePhases_generic (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] (ζ : Fin 4 → ℂ)
    (hz : ∀μ,‖ζ μ‖=1) (hsp : ∀μ : Fin 3,1-(ζ μ.succ)^N≠0)
    (σ : Fin 3 → AddChar (ZMod N) ℂ) (μ : Fin 3) :
    1-(spatialFinePhases L ζ σ μ.succ)^L≠0 := by
  change 1-(principalFinePhase L (ζ μ.succ*σ μ 1))^L≠0
  rw [principalFinePhase_power L _ (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])]
  exact one_sub_mul_char_ne_zero N _ (hsp μ) (σ μ)

/-- All complete finest alias factors and the coarse scalar gauge factors
are retained in the one-direction comparison. Spatial holonomies are
generic; the temporal holonomy may be arbitrary, including periodic. -/
theorem canonicalDeterminantProduct_time_le (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (hL : 2≤L) (N : ℕ) [NeZero N] (ζ : Fin 4 → ℂ)
    (hz : ∀μ,‖ζ μ‖=1) (hsp : ∀μ : Fin 3,1-(ζ μ.succ)^N≠0) :
    canonicalDeterminantProduct L α A B N (Fin.cons 1 (Fin.tail ζ))≤
      canonicalDeterminantProduct L α A B N ζ := by
  rw [canonicalDeterminantProduct_time_split,canonicalDeterminantProduct_time_split]
  change (∏σ : Fin 3 → AddChar (ZMod N) ℂ,cyclicGeometricProduct L α A B
      (spatialFinePhases L ζ σ) N 1)≤
    ∏σ : Fin 3 → AddChar (ZMod N) ℂ,cyclicGeometricProduct L α A B
      (spatialFinePhases L ζ σ) N (ζ 0)
  apply Finset.prod_le_prod₀
  · intro σ _
    exact (cyclicGeometricProduct_pos L α A B hα hB hAB _ (spatialFinePhases_norm L ζ σ)
      (spatialFinePhases_generic L N ζ hz hsp σ) N 1).le
  · intro σ _
    exact cyclicGeometricProduct_le α hα hsmall A B hB hA hAB L hL _ (spatialFinePhases_norm L ζ σ)
      (spatialFinePhases_generic L N ζ hz hsp σ) N (ζ 0) (hz 0)


section GramContinuity
open SU2WilsonAveragedGaussian SU2WilsonAveragedSchur

lemma continuous_phaseSquare (k : ℕ) :
    Continuous (fun u : ℕ → Fin 4 → ℂ=>fun μ=>(u k μ)^2) :=
  continuous_pi (fun μ=>((continuous_apply μ).comp (continuous_apply k)).pow 2)

lemma continuous_rootBlockMatrix (n : ℕ) :
    Continuous (fun ζ : Fin 4 → ℂ=>rootBlockMatrix n ζ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun ζ : Fin 4 → ℂ=>blockL ζ (extendL n (Pi.single j 1)) i)
  simp only [blockL,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.add_apply,LinearMap.proj_apply,smul_eq_mul,MaxwellAveragedBackground.cellPhase]
  fun_prop

lemma continuous_curlMatrix (n : ℕ) : Continuous (fun ζ : Fin 4 → ℂ=>curlMatrix n ζ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h (A : Link 4 n → ℂ) : Continuous (fun ζ : Fin 4 → ℂ => curlL ζ A i) := by
    simp only [curlL,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    have hc (μ : Fin 4) : Continuous (fun ζ : Fin 4 → ℂ => ζ μ) := continuous_apply μ
    refine Continuous.sub (Continuous.sub (Continuous.add continuous_const ?_) ?_) continuous_const
    · exact (hc _).mul continuous_const
    · exact (hc _).mul continuous_const
  exact h (Pi.single j 1)

lemma continuous_penaltyMatrix (n : ℕ) : ∀j,Continuous (fun u : ℕ → Fin 4 → ℂ=>penaltyMatrix n j u) := by
  intro j
  induction j with
  | zero=>
    simp_rw [penaltyMatrix_zero]
    exact ((continuous_rootBlockMatrix n).comp (continuous_phaseSquare 1)).neg
  | succ j ih=>
    simp_rw [penaltyMatrix_succ]
    exact Continuous.matrix_fromBlocks continuous_const
      (((continuous_rootBlockMatrix (scaleIndex n (j+1))).comp (continuous_phaseSquare (j+2))).neg)
      ih continuous_const

lemma continuous_gramMatrix (n j : ℕ) (α : ℝ) (hα : 0≤α) :
    Continuous (fun u : ℕ → Fin 4 → ℂ=>gramMatrix n j α u) := by
  have hc:=(continuous_curlMatrix (scaleIndex n (j+1))).comp (continuous_phaseSquare (j+1))
  have hm : Continuous (fun u : ℕ → Fin 4 → ℂ=>
      maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)):=
    hc.matrix_conjTranspose.matrix_mul hc
  have hp:=continuous_penaltyMatrix n j
  simp_rw [gramMatrix_eq_historyPrecision hα]
  unfold historyPrecision
  exact ((continuous_const.matrix_mul hm).matrix_mul continuous_const).add
    ((hp.matrix_conjTranspose.matrix_mul hp).const_smul (α:ℂ))

end GramContinuity


lemma prod_erase_permute (π : Equiv.Perm (Fin 4)) (D : Fin 4 → ℂ) (μ : Fin 4) :
    (∏ν∈univ.erase μ,D (π ν))=∏ν∈univ.erase (π μ),D ν := by
  apply Finset.prod_equiv π
  · intro ν
    simp [π.injective.eq_iff]
  · intro ν _
    rfl

lemma modeDetFactor_permute (π : Equiv.Perm (Fin 4)) (d D : Fin 4 → ℂ) :
    modeDetFactor (fun μ=>d (π μ)) (fun μ=>D (π μ))=modeDetFactor d D := by
  unfold modeDetFactor
  simp_rw [prod_erase_permute]
  exact Equiv.sum_comp π (fun μ=>star (d μ)*d μ*∏ν∈univ.erase μ,D ν)

def coordinateAliasEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    (Fin 4 → AddChar (ZMod L) ℂ) ≃ (Fin 4 → AddChar (ZMod L) ℂ) where
  toFun ξ μ:=ξ (π μ)
  invFun ξ μ:=ξ (π.symm μ)
  left_inv ξ:=by funext μ;exact congrArg ξ (π.apply_symm_apply μ)
  right_inv ξ:=by funext μ;exact congrArg ξ (π.symm_apply_apply μ)

lemma geometricBarePropagator_permute (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (π : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    geometricBarePropagator L (fun ν=>z (π ν)) μ=geometricBarePropagator L z (π μ) := by
  let e:=coordinateAliasEquiv L π
  let f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ:=fun ξ=>
    (∏ν : Fin 4,geometricAliasWeight L (z (π ν)) (ξ ν))*geometricAliasWeight L (z (π μ)) (ξ μ)*
      (∑ν : Fin 4,cycleSymbol (z (π ν)*ξ ν 1))⁻¹
  unfold geometricBarePropagator
  refine congrArg (fun x : ℂ => ((L:ℂ)⁻¹)^2 * x) ?_
  calc
    _=∑ξ : Fin 4 → AddChar (ZMod L) ℂ,f (e ξ):=(Equiv.sum_comp e f).symm
    _=_:=by
      apply sum_congr rfl
      intro ξ _
      have hp:=Equiv.prod_comp π (fun ν=>geometricAliasWeight L (z ν) (ξ ν))
      have hs:=Equiv.sum_comp π (fun ν=>cycleSymbol (z ν*ξ ν 1))
      dsimp only [f,e,coordinateAliasEquiv,Equiv.coe_fn_mk]
      rw [hp,hs]

lemma geometricPropagator_permute (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (π : Equiv.Perm (Fin 4)) :
    geometricPropagator L α A B (fun ν=>z (π ν))=(fun μ=>geometricPropagator L α A B z (π μ)) := by
  funext μ
  rw [geometricPropagator,geometricPropagator,geometricBarePropagator_permute]

lemma fineAliasProduct_permute (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (π : Equiv.Perm (Fin 4)) :
    (∏ξ : Fin 4 → AddChar (ZMod L) ℂ,(∑ν : Fin 4,cycleSymbol (z (π ν)*ξ ν 1))^2)=
      ∏ξ : Fin 4 → AddChar (ZMod L) ℂ,(∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))^2 := by
  let e:=coordinateAliasEquiv L π
  let f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ:=fun ξ=>(∑ν : Fin 4,cycleSymbol (z (π ν)*ξ ν 1))^2
  calc
    _=∏ξ : Fin 4 → AddChar (ZMod L) ℂ,f (e ξ):=(Equiv.prod_comp e f).symm
    _=_:=by
      apply prod_congr rfl
      intro ξ _
      dsimp only [f,e,coordinateAliasEquiv,Equiv.coe_fn_mk]
      rw [Equiv.sum_comp π (fun ν=>cycleSymbol (z ν*ξ ν 1))]

lemma geometricFullAliasFactor_permute (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (π : Equiv.Perm (Fin 4)) :
    geometricFullAliasFactor L α A B (fun ν=>z (π ν))=geometricFullAliasFactor L α A B z := by
  rw [geometricFullAliasFactor,geometricFullAliasFactor,fineAliasProduct_permute,
    geometricPropagator_permute]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  exact modeDetFactor_permute π (fun μ=>(z μ)^L-1) (geometricPropagator L α A B z)

lemma canonicalDeterminantProduct_permute (L : ℕ) [NeZero L] (α A B : ℝ)
    (N : ℕ) [NeZero N] (ζ : Fin 4 → ℂ) (π : Equiv.Perm (Fin 4)) :
    canonicalDeterminantProduct L α A B N (fun ν=>ζ (π ν))=canonicalDeterminantProduct L α A B N ζ := by
  let e:=coordinateAliasEquiv N π
  let f : (Fin 4 → AddChar (ZMod N) ℂ) → ℂ:=fun ξ=>
    geometricFullAliasFactor L α A B (canonicalFinePhases L (fun ν=>ζ (π ν)) ξ)
  unfold canonicalDeterminantProduct
  calc
    _=∏ξ : Fin 4 → AddChar (ZMod N) ℂ,f (e ξ):=(Equiv.prod_comp e f).symm
    _=_:=by
      apply prod_congr rfl
      intro ξ _
      change geometricFullAliasFactor L α A B (fun μ=>canonicalFinePhases L ζ ξ (π μ))=_
      exact geometricFullAliasFactor_permute L α A B (canonicalFinePhases L ζ ξ) π


lemma update_zero_eq_cons {X : Type*} (ζ : Fin 4 → X) (x : X) :
    Function.update ζ 0 x=Fin.cons x (Fin.tail ζ) := by
  funext μ
  refine Fin.cases ?_ (fun ν=>?_) μ
  · simp
  · simp [Fin.succ_ne_zero]
    rfl

/-- The temporal comparison holds in any chosen coordinate, with the other
three global holonomies kept generic. No coordinate normalization is lost. -/
theorem canonicalDeterminantProduct_axis_le (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (hL : 2≤L) (N : ℕ) [NeZero N] (ζ : Fin 4 → ℂ)
    (hz : ∀ν,‖ζ ν‖=1) (μ : Fin 4) (hgeneric : ∀ν : Fin 4,ν≠μ →1-(ζ ν)^N≠0) :
    canonicalDeterminantProduct L α A B N (Function.update ζ μ 1)≤
      canonicalDeterminantProduct L α A B N ζ := by
  let π : Equiv.Perm (Fin 4):=Equiv.swap 0 μ
  have hπ0 : π 0=μ:=Equiv.swap_apply_left _ _
  have hfun : (Function.update ζ μ 1) ∘ π=Fin.cons 1 (Fin.tail (ζ ∘ π)) := by
    have h:=Function.update_comp_eq_of_injective ζ π.injective 0 (1:ℂ)
    rw [hπ0,update_zero_eq_cons] at h
    exact h
  have hg (ν : Fin 3) : 1-((ζ ∘ π) ν.succ)^N≠0 := by
    apply hgeneric (π ν.succ)
    intro he
    exact Fin.succ_ne_zero ν (π.injective (he.trans hπ0.symm))
  calc
    _=canonicalDeterminantProduct L α A B N ((Function.update ζ μ 1) ∘ π):=
      (canonicalDeterminantProduct_permute L α A B N _ π).symm
    _=canonicalDeterminantProduct L α A B N (Fin.cons 1 (Fin.tail (ζ ∘ π))):=congrArg _ hfun
    _≤canonicalDeterminantProduct L α A B N (ζ ∘ π):=
      canonicalDeterminantProduct_time_le α hα hsmall A B hB hA hAB L hL N _ (fun ν=>hz (π ν)) hg
    _=canonicalDeterminantProduct L α A B N ζ:=canonicalDeterminantProduct_permute L α A B N ζ π


lemma modeGradient_ne_zero_of_axis_generic (n : ℕ) (ζ : Fin 4 → ℂ) (μ : Fin 4)
    (hgeneric : ∀ν : Fin 4,ν≠μ →1-(ζ ν)^(n+3)≠0) (ψ : AddChar (Site 4 n) ℂ) :
    modeGradient ζ ψ≠0 := by
  let ν : Fin 4:=if μ=0 then 1 else 0
  have hν : ν≠μ := by
    dsimp only [ν]
    split_ifs with h
    · subst μ
      decide
    · exact Ne.symm h
  obtain ⟨ξ,rfl⟩:=(coarseCharacterEquiv n).surjective ψ
  intro he
  have hi:=congrFun he ν
  change ζ ν*coarseCharacterEquiv n ξ (step ν)-1=0 at hi
  rw [coarseCharacterEquiv_step] at hi
  have hn:=one_sub_mul_char_ne_zero (n+3) (ζ ν) (hgeneric ν hν) (ξ ν)
  exact hn (by rw [sub_eq_zero.mp hi,sub_self])

lemma chargedDeterminant_canonical {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k μ=>(b k μ:ℂ))=
      (α:ℂ)^(4*historyCellCount n j)*canonicalDeterminantProduct (2^(j+1)) α
        (noiseA (j+1)) (noiseB (j+1)) (n+3) (fun μ=>(b 0 μ:ℂ)^2) := by
  rw [chargedDeterminant_diagonalFlow hα n j b hb h0]
  exact diagonalDeterminant_canonical n j α _ (by intro k μ;exact_mod_cast hb k μ) (by intros;simp)

def unwindFamily (b : ℕ → Fin 4 → Circle) (μ : Fin 4) : ℕ → Fin 4 → Circle:=
  fun k=>Function.update (b k) μ 1

lemma unwindFamily_compatible (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (μ : Fin 4) (k : ℕ) (ν : Fin 4) : (unwindFamily b μ (k+1) ν)^2=unwindFamily b μ k ν := by
  by_cases hν : ν=μ
  · subst ν
    simp [unwindFamily]
  · simpa only [unwindFamily,Function.update_of_ne hν,Function.comp_def] using hb k ν

lemma unwindFamily_coarse (b : ℕ → Fin 4 → Circle) (μ : Fin 4) :
    (fun ν=>(unwindFamily b μ 0 ν:ℂ)^2)=Function.update (fun ν=>(b 0 ν:ℂ)^2) μ 1 := by
  funext ν
  by_cases hν : ν=μ
  · subst ν
    simp [unwindFamily]
  · simp only [unwindFamily,Function.update_of_ne hν]

/-- Actual charged Wilson determinant comparison for one untwisted
coordinate. The other holonomies are generic; every conditional and
harmonic normalization is inherited from the exact determinant telescope. -/
theorem chargedDeterminant_unwind_generic {α : ℝ} (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (n j : ℕ) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (μ : Fin 4) (hgeneric : ∀ν : Fin 4,ν≠μ →1-((b 0 ν:ℂ)^2)^(n+3)≠0) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(unwindFamily b μ k ν:ℂ))≤
      SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ)) := by
  have h0:=modeGradient_ne_zero_of_axis_generic n (fun ν=>(b 0 ν:ℂ)^2) μ hgeneric
  have hg' (ν : Fin 4) (hν : ν≠μ) : 1-((unwindFamily b μ 0 ν:ℂ)^2)^(n+3)≠0 := by
    simpa only [unwindFamily,Function.update_of_ne hν,Function.comp_def] using hgeneric ν hν
  have h0':=modeGradient_ne_zero_of_axis_generic n (fun ν=>(unwindFamily b μ 0 ν:ℂ)^2) μ hg'
  rw [chargedDeterminant_canonical hα n j (unwindFamily b μ) (unwindFamily_compatible b hb μ) h0',
    chargedDeterminant_canonical hα n j b hb h0,unwindFamily_coarse]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Complex.zero_lt_real.mpr hα).le _)
  have hL : 2≤2^(j+1) := by
    rw [pow_succ]
    have h:=pow_pos (show (0:ℕ)<2 by decide) j
    omega
  exact canonicalDeterminantProduct_axis_le α hα hsmall _ _ (noiseCoefficients_nonneg (j+1)).2
    (noiseA_ge_fourteen_noiseB (j+1)) (noiseA_sub_noiseB_ge (j+1) (by omega)) _ hL (n+3)
    (fun ν=>(b 0 ν:ℂ)^2) (by intro ν;rw [norm_pow];simp) μ hgeneric


open SU2WilsonAveragedCartanJets

def perturbAngles (μ : Fin 4) (ε : ℝ) (ν : Fin 4) : ℝ:=if ν=μ then 0 else ε/2

def perturbFamily (b : ℕ → Fin 4 → Circle) (μ : Fin 4) (ε : ℝ) (k : ℕ) (ν : Fin 4) : Circle:=
  b k ν*circleRoots (perturbAngles μ ε) k ν

lemma perturbFamily_compatible (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (μ : Fin 4) (ε : ℝ) (k : ℕ) (ν : Fin 4) :
    (perturbFamily b μ ε (k+1) ν)^2=perturbFamily b μ ε k ν := by
  simp only [perturbFamily,mul_pow,hb,circleRoots_square]

lemma perturbFamily_zero (b : ℕ → Fin 4 → Circle) (μ : Fin 4) : perturbFamily b μ 0=b := by
  funext k ν
  simp [perturbFamily,perturbAngles,circleRoots]

lemma continuous_perturbFamily_coe (b : ℕ → Fin 4 → Circle) (μ : Fin 4) :
    Continuous (fun ε : ℝ=>fun k ν=>(perturbFamily b μ ε k ν:ℂ)) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro ν
  by_cases hν : ν=μ
  · simp only [perturbFamily,circleRoots,perturbAngles,hν,ite_true,zero_div,Circle.exp_zero,mul_one]
    exact continuous_const
  · simp only [perturbFamily,circleRoots,perturbAngles,hν,ite_false,Circle.coe_mul,Circle.coe_exp]
    fun_prop

lemma perturbFamily_coarse_rotation (b : ℕ → Fin 4 → Circle) (μ : Fin 4) (ε : ℝ)
    (ν : Fin 4) (hν : ν≠μ) :
    (perturbFamily b μ ε 0 ν:ℂ)^2=rotatePhase ((b 0 ν:ℂ)^2) ε := by
  simp only [perturbFamily,circleRoots,perturbAngles,hν,ite_false,pow_zero,div_one,
    Circle.coe_mul,Circle.coe_exp,rotatePhase]
  rw [mul_pow,←Complex.exp_nat_mul]
  congr 1
  congr 1
  push_cast
  ring

lemma perturbFamily_eventually_generic (n : ℕ) (b : ℕ → Fin 4 → Circle) (μ : Fin 4) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀ν : Fin 4,ν≠μ →1-((perturbFamily b μ ε 0 ν:ℂ)^2)^(n+3)≠0 := by
  have heach (ν : Fin 4) : ∀ᶠε : ℝ in 𝓝[>] 0,ν≠μ →
      1-((perturbFamily b μ ε 0 ν:ℂ)^2)^(n+3)≠0 := by
    filter_upwards [rotatePhase_eventually_generic (n+3) ((b 0 ν:ℂ)^2)] with ε hε hν
    rwa [perturbFamily_coarse_rotation b μ ε ν hν]
  exact eventually_all.mpr heach

lemma continuous_unwindFamily_coe {X : Type*} [TopologicalSpace X]
    (b : X → ℕ → Fin 4 → Circle) (hc : Continuous (fun x=>fun k ν=>(b x k ν:ℂ))) (μ : Fin 4) :
    Continuous (fun x=>fun k ν=>(unwindFamily (b x) μ k ν:ℂ)) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro ν
  by_cases hν : ν=μ
  · simpa [unwindFamily,hν] using (continuous_const : Continuous (fun _ : X=>(1:ℂ)))
  · have hk:=(continuous_apply k).comp hc
    have h:=(continuous_apply ν).comp hk
    simpa only [unwindFamily,Function.update_of_ne hν,Function.comp_def] using h

lemma continuous_chargedDeterminant_family {X : Type*} [TopologicalSpace X]
    {α : ℝ} (hα : 0<α) (n j : ℕ) (b : X → ℕ → Fin 4 → Circle)
    (hc : Continuous (fun x=>fun k ν=>(b x k ν:ℂ)))
    (hb : ∀x k ν,(b x (k+1) ν)^2=b x k ν) :
    Continuous (fun x=>SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b x k ν:ℂ))) := by
  have h:=(continuous_gramMatrix n j α hα.le).comp hc |>.matrix_det
  have he : (fun x=>SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b x k ν:ℂ)))=
      (fun x=>(SU2WilsonAveragedGaussian.gramMatrix n j α (fun k ν=>(b x k ν:ℂ))).det):=
    funext (fun x=>(SU2WilsonAveragedSchur.det_gramMatrix hα n j (b x) (hb x)).symm)
  rw [he]
  exact h

/-- The actual finite Gram determinant, not a massless inverse convention,
extends the one-coordinate comparison through every degenerate phase. -/
theorem chargedDeterminant_unwind {α : ℝ} (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (n j : ℕ) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (μ : Fin 4) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(unwindFamily b μ k ν:ℂ))≤
      SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ)) := by
  have hR:=continuous_chargedDeterminant_family hα n j (perturbFamily b μ)
    (continuous_perturbFamily_coe b μ) (perturbFamily_compatible b hb μ)
  have hL:=continuous_chargedDeterminant_family hα n j (fun ε=>unwindFamily (perturbFamily b μ ε) μ)
    (continuous_unwindFamily_coe _ (continuous_perturbFamily_coe b μ) μ)
    (fun ε=>unwindFamily_compatible _ (perturbFamily_compatible b hb μ ε) μ)
  have he : ∀ᶠε : ℝ in 𝓝[>] 0,
      SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(unwindFamily (perturbFamily b μ ε) μ k ν:ℂ))≤
        SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(perturbFamily b μ ε k ν:ℂ)) := by
    filter_upwards [perturbFamily_eventually_generic n b μ] with ε hε
    exact chargedDeterminant_unwind_generic hα hsmall n j (perturbFamily b μ ε)
      (perturbFamily_compatible b hb μ ε) μ hε
  have htL:=(hL.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have htR:=(hR.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h:=le_of_tendsto_of_tendsto htL htR he
  simpa only [perturbFamily_zero] using h


/-- Complete physical charged Wilson Gaussian determinant ordering. The
same explicit alpha interval works before every volume, depth and compatible
Cartan background; every harmonic reference direction is retained. -/
theorem chargedDeterminant_reference_le {α : ℝ} (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (n j : ℕ) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)≤
      SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ)) := by
  let b1:=unwindFamily b 0
  let b2:=unwindFamily b1 1
  let b3:=unwindFamily b2 2
  let b4:=unwindFamily b3 3
  have hb1:=unwindFamily_compatible b hb 0
  have hb2:=unwindFamily_compatible b1 hb1 1
  have hb3:=unwindFamily_compatible b2 hb2 2
  have h1:=chargedDeterminant_unwind hα hsmall n j b hb 0
  have h2:=chargedDeterminant_unwind hα hsmall n j b1 hb1 1
  have h3:=chargedDeterminant_unwind hα hsmall n j b2 hb2 2
  have h4:=chargedDeterminant_unwind hα hsmall n j b3 hb3 3
  have he : b4=fun _ _=>1 := by
    funext k ν
    fin_cases ν <;> simp [b4,b3,b2,b1,unwindFamily]
  have h:=h4.trans (h3.trans (h2.trans h1))
  change SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b4 k ν:ℂ))≤_ at h
  simpa only [he,Circle.coe_one] using h

/-- Nonnegative actual flat Gaussian free-energy correction. This is a
fixed-volume Haar limit, not a volume-uniform finite-temperature estimate. -/
theorem flat_gaussian_entropy_nonneg {α : ℝ} (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (n j : ℕ) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    0≤Real.log (SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ))).re-
      Real.log (SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)).re := by
  have h:=(Complex.le_def.mp (chargedDeterminant_reference_le hα hsmall n j b hb)).1
  have hp : 0<(SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)).re := by
    have h:=SU2WilsonAveragedGaussian.gramMatrix_det_re_pos hα n j (fun _ _=>1) (by intros;simp)
    rw [SU2WilsonAveragedSchur.det_gramMatrix hα n j (fun _ _=>1) (by intros;simp)] at h
    exact h
  exact sub_nonneg.mpr (Real.log_le_log hp h)


/-- The actual normalized SU(2) Haar free energy has a nonnegative Gaussian
limit on every compatible constant Cartan background at this calibration.
Volume and depth are fixed during the limit; no finite-beta sign follows. -/
theorem flat_haar_nonnegative_limit {α : ℝ} (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (n j : ℕ) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    ∃c : ℝ,0≤c ∧ Tendsto
      (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[>] 0) (𝓝 c) := by
  exact ⟨_,flat_gaussian_entropy_nonneg hα hsmall n j b hb,
    SU2WilsonAveragedSchur.tendsto_generatedFreeEnergy_schur hα n j b hb⟩

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianOrdering
