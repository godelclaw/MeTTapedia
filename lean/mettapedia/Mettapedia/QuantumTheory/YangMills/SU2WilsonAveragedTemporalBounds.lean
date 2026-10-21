import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal

/-!
# Uniform negative-parameter bounds for the actual temporal matrix

The exact positive residues make a three-point difference nonnegative.
The actual coarse Maxwell envelope bounds the middle physical point by
thirteen times the identity. Consequently the continued bare matrix at
negative parameter minus R is bounded below by minus twenty-six R.

The exact accumulated kernel noise pays this loss. For positive R and
`0 < alpha <= 1/(104*R)`, fixed before volume, cell size and depth, the
complete actual matrix is bounded below by `1/(4*alpha)` at minus R and
is positive definite throughout `[-R,1)`. The actual Wilson noise
coefficients satisfy all coefficient inequalities at every positive depth.

Unit phases with nontrivial coarse components are required. Negative zeros
farther left are retained; no twisted determinant ordering, nonlinear Haar
entropy bound or exchange of volume and temperature limits is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

def bareTemporalContinuation (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (X : ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  bareStieltjesConstant L z+
    ((∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasCenterResidue L z σ)/(1-X)) • spatialRankOne L z+
    ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
      (aliasResidueScale L z σ/(aliasPole L z σ-X)) • aliasResidueMatrix L z σ

lemma bareTemporalContinuation_unit_phase (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    bareTemporalContinuation L z (cycleCos ((z 0)^L))=bareTemporalMatrix L z :=
  (bareTemporalMatrix_stieltjes L z hz hgeneric).symm

lemma bareTemporalContinuation_congr_spatial (L : ℕ) [NeZero L] (z w : Fin 4 → ℂ)
    (h : ∀μ : Fin 3,z μ.succ=w μ.succ) (X : ℂ) :
    bareTemporalContinuation L z X=bareTemporalContinuation L w X := by
  have hg : spatialGradient L z=spatialGradient L w:=by
    funext μ
    simp only [spatialGradient,h]
  simp only [bareTemporalContinuation,bareStieltjesConstant,aliasDiagonalConstant,aliasRankConstant,
    aliasCenterResidue,aliasResidueScale,aliasPole,aliasAmplitude,spatialAliasMass,spatialAliasMassReal,
    spatialAliasWeight,aliasResidueMatrix,spatialRankOne,hg]
  simp_rw [h]

/-- Exact positive three-point difference for the actual continued Maxwell
matrix. The constant matrix cancels and every remaining coefficient has its
proved sign. The estimate is uniform before cell size and spatial phases. -/
theorem bareTemporalContinuation_three_point (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (R : ℝ) (hR : 0≤R) :
    (bareTemporalContinuation L z (-(R:ℂ))+(2*(R:ℂ)) • bareTemporalContinuation L z (1/2)-
      (1+2*(R:ℂ)) • bareTemporalContinuation L z 0).PosSemidef := by
  have he : bareTemporalContinuation L z (-(R:ℂ))+(2*(R:ℂ)) • bareTemporalContinuation L z (1/2)-
      (1+2*(R:ℂ)) • bareTemporalContinuation L z 0=
      ((∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasCenterResidue L z σ)*threePointWeight 1 R) •
        spatialRankOne L z+
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasResidueScale L z σ*threePointWeight (aliasPole L z σ) R) • aliasResidueMatrix L z σ := by
    ext i j
    simp only [bareTemporalContinuation,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.sum_apply,smul_eq_mul,threePointWeight,sub_neg_eq_add,sub_zero,div_eq_mul_inv,
      sum_add_distrib,sum_sub_distrib,mul_add,add_mul,mul_sub,sub_mul,←sum_mul,←mul_sum]
    have hsum (f g h : (Fin 3 → AddChar (ZMod L) ℂ) → ℂ) (c : ℂ) :
        (∑σ,c*f σ*g σ*h σ*2)=c*(∑σ,f σ*g σ*h σ)*2 := by
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro σ _
      ring
    ring_nf
    simp_rw [hsum]
    ring
  rw [he]
  apply Matrix.PosSemidef.add
  · apply (Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).smul
    exact mul_nonneg (sum_nonneg (fun σ _=>(aliasCenterResidue_pos L z hz hgeneric σ).le))
      (threePointWeight_nonneg 1 R le_rfl hR)
  · apply Matrix.posSemidef_sum
    intro σ _
    apply (aliasResidueMatrix_posSemidef L z hz hgeneric σ).smul
    exact mul_nonneg (aliasResidueScale_pos L z hz hgeneric σ).le
      (threePointWeight_nonneg _ R (cyclePole_gt_one L _
        (massRadius_pos _ (spatialAliasMassReal_pos L z hgeneric σ))
        (massRadius_lt_one _ (spatialAliasMassReal_pos L z hgeneric σ))).le hR)

lemma cyclicBarePropagator_nonneg (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (μ : Fin 4) :
    0≤cyclicBarePropagator L z μ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast (NeZero.pos L)
  apply mul_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) 2)
  apply sum_nonneg
  intro ξ _
  exact mul_nonneg (mul_nonneg
    (prod_pos (fun ν _=>cycleAliasWeight_pos L _ (hz _) (hgeneric _) (ξ ν))).le
    (cycleAliasWeight_pos L _ (hz _) (hgeneric _) (ξ μ)).le)
    (inv_nonneg.mpr (sum_nonneg (fun ν _=>(unit_cycleSymbol_pos
      (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])
      (one_sub_mul_char_ne_zero L _ (hgeneric ν) (ξ ν))).le)))

lemma bareTemporalMatrix_posSemidef (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) : (bareTemporalMatrix L z).PosSemidef := by
  apply Matrix.PosSemidef.add
  · exact Matrix.PosSemidef.diagonal (fun μ=>cyclicBarePropagator_nonneg L z hz hgeneric μ.succ)
  · exact (Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).smul
      (div_nonneg (cyclicBarePropagator_nonneg L z hz hgeneric 0)
        (unit_cycleSymbol_pos (by rw [norm_pow,hz,one_pow]) (hgeneric 0)).le)

lemma exists_temporal_phase_replacement (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (x : ℝ) (hx : -1≤x) (hx1 : x<1) :
    ∃w : Fin 4 → ℂ,(∀μ,‖w μ‖=1) ∧ (∀μ,1-(w μ)^L≠0) ∧
      (∀μ : Fin 3,z μ.succ=w μ.succ) ∧ cycleCos ((w 0)^L)=(x:ℂ) := by
  obtain ⟨q,hq,hcos,hgen⟩:=exists_unit_root_cos L x hx hx1
  let w : Fin 4 → ℂ:=Fin.cons q (Fin.tail z)
  have hw : ∀μ,‖w μ‖=1 := by
    intro μ
    refine Fin.cases ?_ (fun ν=>?_) μ
    · exact hq
    · exact hz ν.succ
  have hwgen : ∀μ,1-(w μ)^L≠0 := by
    intro μ
    refine Fin.cases ?_ (fun ν=>?_) μ
    · exact hgen
    · exact hgeneric ν.succ
  exact ⟨w,hw,hwgen,fun _=>rfl,hcos⟩

/-- Positivity on the entire physical interval follows from actual unit
phases and exact alias transport, rather than an assumption on the continuation. -/
theorem bareTemporalContinuation_posSemidef (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (x : ℝ) (hx : -1≤x) (hx1 : x<1) :
    (bareTemporalContinuation L z (x:ℂ)).PosSemidef := by
  obtain ⟨w,hw,hwgen,hsp,hcos⟩:=exists_temporal_phase_replacement L z hz hgeneric x hx hx1
  rw [bareTemporalContinuation_congr_spatial L z w hsp,←hcos,
    bareTemporalContinuation_unit_phase L w hw hwgen]
  exact bareTemporalMatrix_posSemidef L w hw hwgen


lemma spatialRankOne_le_twelve (L : ℕ) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) :
    ((12:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-spatialRankOne L z).PosSemidef := by
  have hdiag (μ : Fin 3) : 0≤(12:ℂ)-3*(star (spatialGradient L z μ)*spatialGradient L z μ) := by
    have hn : ‖spatialGradient L z μ‖≤2 := by
      calc
        _≤‖(z μ.succ)^L‖+‖(1:ℂ)‖:=norm_sub_le _ _
        _=2:=by rw [norm_pow,hz,one_pow,norm_one];norm_num
    have hs : star (spatialGradient L z μ)*spatialGradient L z μ=
        (‖spatialGradient L z μ‖^2:ℝ):=
      (Complex.normSq_eq_conj_mul_self (z:=spatialGradient L z μ)).symm.trans
        (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
    rw [hs]
    have hr : 0≤12-3*‖spatialGradient L z μ‖^2:=by nlinarith [norm_nonneg (spatialGradient L z μ)]
    exact_mod_cast hr
  have he : (12:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-spatialRankOne L z=
      Matrix.diagonal (fun μ=>(12:ℂ)-3*(star (spatialGradient L z μ)*spatialGradient L z μ))+
        weightedMaxwellResidue (fun _ : Fin 3=>(1:ℝ)) (spatialGradient L z) := by
    ext i j
    by_cases hij : i=j <;>
      simp [weightedMaxwellResidue,spatialRankOne,Fin.sum_univ_three,Matrix.add_apply,Matrix.sub_apply,
        Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hij] <;> ring
  rw [he]
  exact (Matrix.PosSemidef.diagonal hdiag).add
    (weightedMaxwellResidue_posSemidef (fun _ : Fin 3=>(1:ℝ)) (by intro μ;norm_num) _)

lemma bareTemporalMatrix_le_thirteen (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hcos : cycleCos ((z 0)^L)=1/2) :
    ((13:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-bareTemporalMatrix L z).PosSemidef := by
  have htime : cycleSymbol ((z 0)^L)=1:=by rw [cycleSymbol_eq_cos,hcos];norm_num
  have hmass : (1:ℂ)≤∑μ : Fin 4,cycleSymbol ((z μ)^L) := by
    rw [Fin.sum_univ_succ,htime]
    exact le_add_of_nonneg_right (sum_nonneg (fun μ _=>
      (unit_cycleSymbol_pos (by rw [norm_pow,hz,one_pow]) (hgeneric μ.succ)).le))
  have hmassR : 1≤phaseMassReal (fun μ=>(z μ)^L) := by
    rw [unit_cycleMass_eq_real _ (fun μ=>by rw [norm_pow,hz,one_pow])] at hmass
    exact_mod_cast hmass
  have hi : (∑μ : Fin 4,cycleSymbol ((z μ)^L))⁻¹≤1 := by
    have h:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hmassR
    rw [unit_cycleMass_eq_real _ (fun μ=>by rw [norm_pow,hz,one_pow])]
    have h' : (phaseMassReal (fun μ=>(z μ)^L))⁻¹≤1:=by simpa only [one_div,inv_one] using h
    exact_mod_cast h'
  have hD (μ : Fin 4) : cyclicBarePropagator L z μ≤1:=
    (cyclicBarePropagator_le_coarse L z hz hgeneric μ).trans hi
  have hdiag (μ : Fin 3) : 0≤(13:ℂ)-cyclicBarePropagator L z μ.succ-12*cyclicBarePropagator L z 0 := by
    have hsum : cyclicBarePropagator L z μ.succ+12*cyclicBarePropagator L z 0≤13 :=
      calc
        _≤1+12*1:=add_le_add (hD μ.succ) (mul_le_mul_of_nonneg_left (hD 0) (by norm_num))
        _=13:=by ring
    simpa only [sub_sub] using sub_nonneg.mpr hsum
  have he : (13:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-bareTemporalMatrix L z=
      Matrix.diagonal (fun μ=>(13:ℂ)-cyclicBarePropagator L z μ.succ-12*cyclicBarePropagator L z 0)+
        cyclicBarePropagator L z 0 • ((12:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-spatialRankOne L z) := by
    ext i j
    by_cases hij : i=j <;>
      simp [bareTemporalMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_apply,
        Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,htime,hij] <;> ring
  rw [he]
  exact (Matrix.PosSemidef.diagonal hdiag).add
    ((spatialRankOne_le_twelve L z hz).smul (cyclicBarePropagator_nonneg L z hz hgeneric 0))

theorem bareTemporalContinuation_half_le (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    ((13:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-bareTemporalContinuation L z (1/2)).PosSemidef := by
  obtain ⟨w,hw,hwgen,hsp,hcos⟩:=exists_temporal_phase_replacement L z hz hgeneric (1/2) (by norm_num) (by norm_num)
  have hcos' : cycleCos ((w 0)^L)=(1/2:ℂ):=by simpa using hcos
  rw [bareTemporalContinuation_congr_spatial L z w hsp,←hcos',
    bareTemporalContinuation_unit_phase L w hw hwgen]
  exact bareTemporalMatrix_le_thirteen L w hw hwgen hcos'

/-- The analytically continued bare matrix can lose at most `26 R` at
negative parameter `-R`, uniformly before cell size, volume and depth. -/
theorem bareTemporalContinuation_negative_lower (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (R : ℝ) (hR : 0≤R) :
    (bareTemporalContinuation L z (-(R:ℂ))+(26*(R:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  have hthree:=bareTemporalContinuation_three_point L z hz hgeneric R hR
  have hhalf:=(bareTemporalContinuation_half_le L z hz hgeneric).smul
    (show (0:ℂ)≤2*(R:ℂ) by exact_mod_cast (show (0:ℝ)≤2*R by positivity))
  have hzero:=(bareTemporalContinuation_posSemidef L z hz hgeneric 0 (by norm_num) (by norm_num)).smul
    (show (0:ℂ)≤1+2*(R:ℂ) by exact_mod_cast (show (0:ℝ)≤1+2*R by positivity))
  have he : bareTemporalContinuation L z (-(R:ℂ))+(26*(R:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ)=
      (bareTemporalContinuation L z (-(R:ℂ))+(2*(R:ℂ)) • bareTemporalContinuation L z (1/2)-
        (1+2*(R:ℂ)) • bareTemporalContinuation L z 0)+
      (2*(R:ℂ)) • ((13:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-bareTemporalContinuation L z (1/2))+
      (1+2*(R:ℂ)) • bareTemporalContinuation L z 0 := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (hthree.add hhalf).add hzero


def temporalNoiseContinuation (L : ℕ) (α A B : ℝ) (z : Fin 4 → ℂ) (X : ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>((A:ℂ)+(B:ℂ)*cycleCos ((z μ.succ)^L))/(α:ℂ))+
    ((((A:ℂ)+(B:ℂ)*X)/(α:ℂ))/(2*(1-X))) • spatialRankOne L z

def temporalContinuation (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (X : ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  bareTemporalContinuation L z X+temporalNoiseContinuation L α A B z X

lemma temporalContinuation_unit_phase (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    temporalContinuation L α A B z (cycleCos ((z 0)^L))=cyclicTemporalMatrix L α A B z := by
  rw [temporalContinuation,bareTemporalContinuation_unit_phase L z hz hgeneric]
  ext i j
  simp only [temporalNoiseContinuation,bareTemporalMatrix,cyclicTemporalMatrix,cyclicPropagator,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,cycleSymbol_eq_cos]
  split_ifs <;> ring

/-- Exact kernel noise pays the possible negative rank-one component with
an explicit spatial bound. Its constants do not depend on cell size or depth. -/
theorem temporalNoiseContinuation_negative_lower (α A B : ℝ) (hα : 0<α)
    (hB : 0≤B) (hAB : 0≤A+B) (R : ℝ) (hR : 0≤R)
    (L : ℕ) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) :
    (temporalNoiseContinuation L α A B z (-(R:ℂ))-
      (((A:ℂ)-7*(B:ℂ))/(α:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  have hαC : (0:ℂ)<α:=Complex.zero_lt_real.mpr hα
  have hBC : (0:ℂ)≤B:=Complex.zero_le_real.mpr hB
  have hABC : (0:ℂ)≤(A:ℂ)+(B:ℂ):=by exact_mod_cast hAB
  have hRP : (0:ℂ)<1+(R:ℂ):=by exact_mod_cast (show (0:ℝ)<1+R by linarith)
  have hdiag (μ : Fin 3) : 0≤(B:ℂ)*(cycleCos ((z μ.succ)^L)+1)/(α:ℂ) := by
    apply div_nonneg (mul_nonneg hBC _) hαC.le
    simpa only [sub_neg_eq_add] using sub_nonneg.mpr
      (unit_cycleCos_ge_neg_one _ (by rw [norm_pow,hz,one_pow]))
  have he : temporalNoiseContinuation L α A B z (-(R:ℂ))-
      (((A:ℂ)-7*(B:ℂ))/(α:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ)=
      Matrix.diagonal (fun μ=>(B:ℂ)*(cycleCos ((z μ.succ)^L)+1)/(α:ℂ))+
      ((B:ℂ)/(2*(α:ℂ))) • ((12:ℂ) • (1:Matrix (Fin 3) (Fin 3) ℂ)-spatialRankOne L z)+
      (((A:ℂ)+(B:ℂ))/(2*(α:ℂ)*(1+(R:ℂ)))) • spatialRankOne L z := by
    ext i j
    by_cases hij : i=j <;>
      simp only [temporalNoiseContinuation,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.diagonal_apply,Matrix.one_apply,smul_eq_mul,sub_neg_eq_add,hij,ite_true,ite_false] <;>
      field_simp [ne_of_gt hαC,ne_of_gt hRP] <;> ring
  rw [he]
  apply Matrix.PosSemidef.add
  · exact (Matrix.PosSemidef.diagonal hdiag).add
      ((spatialRankOne_le_twelve L z hz).smul (div_nonneg hBC (mul_nonneg (by norm_num) hαC.le)))
  · exact (Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).smul
      (div_nonneg hABC (mul_nonneg (mul_nonneg (by norm_num) hαC.le) hRP.le))

lemma temporalNoiseContinuation_half_lower (α A B : ℝ) (hα : 0<α)
    (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B) (R : ℝ) (hR : 0≤R)
    (L : ℕ) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) :
    (temporalNoiseContinuation L α A B z (-(R:ℂ))-
      (1/(2*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  have hrate : 1/2≤A-7*B:=by linarith
  have hcoef : 0≤(A-7*B)/α-1/(2*α) := by
    have h:=div_nonneg (sub_nonneg.mpr hrate) hα.le
    have he : (A-7*B-1/2)/α=(A-7*B)/α-1/(2*α):=by field_simp <;> ring
    rwa [he] at h
  have hcoefC : (0:ℂ)≤((A:ℂ)-7*(B:ℂ))/(α:ℂ)-1/(2*(α:ℂ)):=by
    exact_mod_cast hcoef
  have hnoise:=temporalNoiseContinuation_negative_lower α A B hα hB (by linarith) R hR L z hz
  have he : temporalNoiseContinuation L α A B z (-(R:ℂ))-
      (1/(2*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)=
      (temporalNoiseContinuation L α A B z (-(R:ℂ))-
        (((A:ℂ)-7*(B:ℂ))/(α:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ))+
      ((((A:ℂ)-7*(B:ℂ))/(α:ℂ)-1/(2*(α:ℂ)))) • (1:Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact hnoise.add (Matrix.PosSemidef.one.smul hcoefC)

/-- Negative-parameter coercivity with alpha chosen before volume and depth.
The actual accumulated coefficients meet these hypotheses at every positive depth. -/
theorem temporalContinuation_negative_lower (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hsmall : α≤1/(104*R)) (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (temporalContinuation L α A B z (-(R:ℂ))-
      (1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  have hprod : α*(104*R)≤1:=(le_div_iff₀ (by positivity)).mp hsmall
  have hrate : 26*R≤1/(4*α):=(le_div_iff₀ (by positivity)).mpr (by nlinarith [hprod])
  have hcoef : 0≤1/(2*α)-26*R-1/(4*α) := by
    have he : 1/(2*α)-26*R-1/(4*α)=1/(4*α)-26*R:=by field_simp <;> ring
    rw [he]
    exact sub_nonneg.mpr hrate
  have hcoefC : (0:ℂ)≤1/(2*(α:ℂ))-26*(R:ℂ)-1/(4*(α:ℂ)):=by exact_mod_cast hcoef
  have hbare:=bareTemporalContinuation_negative_lower L z hz hgeneric R hR.le
  have hnoise:=temporalNoiseContinuation_half_lower α A B hα hB hA hAB R hR.le L z hz
  have he : temporalContinuation L α A B z (-(R:ℂ))-
      (1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)=
      (bareTemporalContinuation L z (-(R:ℂ))+(26*(R:ℂ)) • (1:Matrix (Fin 3) (Fin 3) ℂ))+
      (temporalNoiseContinuation L α A B z (-(R:ℂ))-(1/(2*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ))+
      (1/(2*(α:ℂ))-26*(R:ℂ)-1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp only [temporalContinuation,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (hbare.add hnoise).add (Matrix.PosSemidef.one.smul hcoefC)


lemma temporalContinuation_stieltjes (L : ℕ) [NeZero L] (α A B : ℝ) (hα : α≠0)
    (z : Fin 4 → ℂ) (X : ℂ) (hX : 1-X≠0) :
    temporalContinuation L α A B z X=temporalStieltjesConstant L α A B z+
      (temporalCenterResidue L α A B z/(1-X)) • spatialRankOne L z+
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasResidueScale L z σ/(aliasPole L z σ-X)) • aliasResidueMatrix L z σ := by
  rw [temporalContinuation,temporalNoiseContinuation,noise_time_resolvent_split α A B X hα hX]
  ext i j
  simp only [bareTemporalContinuation,temporalStieltjesConstant,temporalCenterResidue,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Positivity of every residue gives monotonicity below the first pole.
This statement concerns the actual continued conditional matrix. -/
theorem temporalContinuation_mono (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (x y : ℝ) (hxy : x≤y) (hy : y<1) :
    (temporalContinuation L α A B z (y:ℂ)-temporalContinuation L α A B z (x:ℂ)).PosSemidef := by
  have hx : x<1:=hxy.trans_lt hy
  have hnx : (1:ℂ)-(x:ℂ)≠0:=by exact_mod_cast (ne_of_gt (sub_pos.mpr hx))
  have hny : (1:ℂ)-(y:ℂ)≠0:=by exact_mod_cast (ne_of_gt (sub_pos.mpr hy))
  rw [temporalContinuation_stieltjes L α A B (ne_of_gt hα) z _ hny,
    temporalContinuation_stieltjes L α A B (ne_of_gt hα) z _ hnx]
  have he :
      (temporalStieltjesConstant L α A B z+
        (temporalCenterResidue L α A B z/(1-(y:ℂ))) • spatialRankOne L z+
        ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
          (aliasResidueScale L z σ/(aliasPole L z σ-(y:ℂ))) • aliasResidueMatrix L z σ)-
      (temporalStieltjesConstant L α A B z+
        (temporalCenterResidue L α A B z/(1-(x:ℂ))) • spatialRankOne L z+
        ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
          (aliasResidueScale L z σ/(aliasPole L z σ-(x:ℂ))) • aliasResidueMatrix L z σ)=
      (temporalCenterResidue L α A B z*((1-(y:ℂ))⁻¹-(1-(x:ℂ))⁻¹)) • spatialRankOne L z+
        ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
          (aliasResidueScale L z σ*((aliasPole L z σ-(y:ℂ))⁻¹-(aliasPole L z σ-(x:ℂ))⁻¹)) •
            aliasResidueMatrix L z σ := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
      div_eq_mul_inv,mul_sub,sub_mul,sum_sub_distrib]
    ring
  rw [he]
  apply Matrix.PosSemidef.add
  · exact (Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).smul
      (mul_nonneg (temporalCenterResidue_pos L α A B hα hAB z hz hgeneric).le
        (sub_nonneg.mpr (resolvent_mono_below_one 1 le_rfl x y hxy hy)))
  · apply Matrix.posSemidef_sum
    intro σ _
    exact (aliasResidueMatrix_posSemidef L z hz hgeneric σ).smul
      (mul_nonneg (aliasResidueScale_pos L z hz hgeneric σ).le (sub_nonneg.mpr
        (resolvent_mono_below_one _ (cyclePole_gt_one L _
          (massRadius_pos _ (spatialAliasMassReal_pos L z hgeneric σ))
          (massRadius_lt_one _ (spatialAliasMassReal_pos L z hgeneric σ))).le x y hxy hy)))

/-- Uniform exclusion of continued conditional zeros in `[-R,1)` at the
explicit small-alpha threshold. Negative zeros farther left are retained. -/
theorem temporalContinuation_posDef_interval (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hsmall : α≤1/(104*R)) (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (x : ℝ) (hx : -R≤x) (hx1 : x<1) :
    (temporalContinuation L α A B z (x:ℂ)).PosDef := by
  have hlower:=temporalContinuation_negative_lower R α hR hα hsmall A B hB hA hAB L z hz hgeneric
  have hmono:=temporalContinuation_mono α A B hα (by linarith) L z hz hgeneric (-R) x hx hx1
  have hsum:=hlower.add hmono
  have hpos := (Matrix.PosDef.one (R:=ℂ) (n:=Fin 3)).smul
    (show (0:ℂ)<1/(4*(α:ℂ)) from div_pos (by norm_num)
      (mul_pos (by norm_num) (Complex.zero_lt_real.mpr hα)))
  have he : temporalContinuation L α A B z (x:ℂ)=
      (1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)+
      ((temporalContinuation L α A B z (-(R:ℂ))-
        (1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ))+
        (temporalContinuation L α A B z (x:ℂ)-temporalContinuation L α A B z (-(R:ℂ)))) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  simpa only [Complex.ofReal_neg] using hpos.add_posSemidef hsum

/-- The exact actual accumulated noise gives the quantitative lower bound
with constants fixed before volume, depth and compatible background phases. -/
theorem actual_temporalContinuation_negative_lower (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hsmall : α≤1/(104*R)) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0) :
    (temporalContinuation (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
      (baseFinePhase n (j+1) ψ u) (-(R:ℂ))-
      (1/(4*(α:ℂ))) • (1:Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  apply temporalContinuation_negative_lower R α hR hα hsmall _ _
    (noiseCoefficients_nonneg (j+1)).2 (noiseA_ge_fourteen_noiseB (j+1))
    (noiseA_sub_noiseB_ge (j+1) (by omega)) _ _ (baseFinePhase_norm n (j+1) ψ u hunit)
  intro μ
  rw [baseFinePhase_power n (j+1) ψ u hu]
  exact hgeneric μ

/-- Actual Wilson noise coefficients satisfy the exclusion hypotheses at
all finite positive depths, with alpha fixed before n, depth and background. -/
theorem actual_temporalContinuation_posDef_interval (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hsmall : α≤1/(104*R)) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0)
    (x : ℝ) (hx : -R≤x) (hx1 : x<1) :
    (temporalContinuation (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
      (baseFinePhase n (j+1) ψ u) (x:ℂ)).PosDef := by
  apply temporalContinuation_posDef_interval R α hR hα hsmall _ _
    (noiseCoefficients_nonneg (j+1)).2 (noiseA_ge_fourteen_noiseB (j+1))
    (noiseA_sub_noiseB_ge (j+1) (by omega)) _ _ (baseFinePhase_norm n (j+1) ψ u hunit)
  · intro μ
    rw [baseFinePhase_power n (j+1) ψ u hu]
    exact hgeneric μ
  · exact hx
  · exact hx1

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal
