import Mettapedia.ProbabilityTheory.GaussianCyclicEven
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianOrdering

/-!
# Gaussian entropy ordering on even Wilson tori

Even temporal extent compares every real root of the actual cleared
Stieltjes determinant separately. Positivity of the continued physical
matrix on `[-1,1)` holds for every positive kernel strength. This removes
the small-alpha restriction from the complete determinant comparison on
even-sided tori, including degenerate phases and harmonic reference modes.

The geometric alias dictionary, coordinate permutation, compatible phase
perturbation and exact normalized Haar limit are the existing ones. The
result fixes alpha before volume, finite depth and compatible constant
Cartan background. The Haar limit still fixes that finite geometry first;
finite-temperature ordering, a uniform nonlinear entropy error and the
nonlinear stability barrier remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Matrix ComplexOrder Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEvenEntropy
open SU2WilsonAveragedTemporal SU2WilsonAveragedTemporalSpectrum
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination
open Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant
open Mettapedia.ProbabilityTheory.GaussianCyclicEven

/-- The actual continued temporal matrix is positive on the physical real
interval for every positive kernel strength. Its noise diagonal supplies
strict positivity; no small-alpha hypothesis is used. -/
lemma temporalContinuation_posDef_physical (α A B : ℝ) (hα : 0<α) (hB : 0≤B) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (x : ℝ) (hx : -1≤x) (hx1 : x<1) :
    (temporalContinuation L α A B z (x:ℂ)).PosDef := by
  have hd : (Matrix.diagonal (fun μ : Fin 3=>((A:ℂ)+(B:ℂ)*cycleCos ((z μ.succ)^L))/(α:ℂ))).PosDef:=by
    apply Matrix.PosDef.diagonal
    intro μ
    have hcos : -1≤((z μ.succ)^L).re:=by
      have h:=Complex.abs_re_le_norm ((z μ.succ)^L)
      rw [norm_pow,hz,one_pow] at h
      exact (abs_le.mp h).1
    rw [unit_cycleCos_eq_re _ (by rw [norm_pow,hz,one_pow]),
      ←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_div]
    apply Complex.zero_lt_real.mpr
    exact div_pos (by nlinarith only [hcos,hB,hAB]) hα
  have hn : 0≤A+B*x:=by nlinarith only [hx,hB,hAB]
  have hc : (0:ℂ)≤(((A:ℂ)+(B:ℂ)*(x:ℂ))/(α:ℂ))/(2*(1-(x:ℂ))):=by
    exact_mod_cast (div_nonneg (div_nonneg hn hα.le) (by linarith only [hx1] : (0:ℝ)≤2*(1-x)))
  have hr:=(Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).smul hc
  have hb:=bareTemporalContinuation_posSemidef L z hz hgeneric x hx hx1
  exact (hd.add_posSemidef hr).posSemidef_add hb

#print axioms temporalContinuation_posDef_physical

/-- Positive continuation excludes the physical interval from the cleared
Hermitian spectrum, including all actual pole multiplicities. -/
lemma regularized_eigenvalue_exclusion_physical (α : ℝ) (hα : 0<α) (A B ε : ℝ)
    (hB : 0≤B) (hAB : 1≤A-B) (hε : 0≤ε) (L : ℕ) [NeZero L]
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hunit : IsUnit (regularizedConstant L α A B ε z).det) (i : PoleIndex L) :
    let hC:=regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric
    let hH:=spectralMatrix_hermitian _ hC (actualRows L α A B z) (actualPoles L z)
    hH.eigenvalues i < -1 ∨ 1≤hH.eigenvalues i := by
  dsimp only
  let hC:=regularizedConstant_hermitian L α A B ε hα (show 0≤A+B by linarith) z hz hgeneric
  let H:=spectralMatrix (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z)
  let hH : H.IsHermitian:=spectralMatrix_hermitian _ hC (actualRows L α A B z) (actualPoles L z)
  change hH.eigenvalues i < -1 ∨ 1≤hH.eigenvalues i
  by_contra hn
  have hx : -1≤hH.eigenvalues i:=le_of_not_gt (fun h=>hn (Or.inl h))
  have hx1 : hH.eigenvalues i<1:=lt_of_not_ge (fun h=>hn (Or.inr h))
  have hT (k : PoleIndex L) : (actualPoles L z k:ℂ)-(hH.eigenvalues i:ℂ)≠0 := by
    exact_mod_cast ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hx1 (actualPoles_ge_one L z hgeneric k)))
  have hM:=temporalContinuation_posDef_physical α A B hα hB hAB L z hz hgeneric _ hx hx1
  have hMe:=hM.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε))
  have hnonzero : (blockMatrix (regularizedConstant L α A B ε z) (actualRows L α A B z)
      (actualPoles L z) (hH.eigenvalues i:ℂ)).det≠0 := by
    rw [blockMatrix_det_resolvent,regularized_resolvent_eq L α A B ε hα (by linarith) z hz hgeneric _
      (by exact_mod_cast ne_of_gt (sub_pos.mpr hx1))]
    · exact mul_ne_zero (prod_ne_zero_iff.mpr (fun k _=>hT k)) (ne_of_gt hMe.det_pos)
    · exact hT
  apply hnonzero
  rw [blockMatrix_det_spectral _ hunit,hermitian_shift_det _ hH]
  have hzprod : (∏k : PoleIndex L,((hH.eigenvalues k:ℂ)-(hH.eigenvalues i:ℂ)))=0:=
    prod_eq_zero (mem_univ i) (sub_self _)
  rw [hzprod,mul_zero]

theorem actual_regularized_cyclic_even_norm_mono (α : ℝ) (hα : 0<α)
    (A B ε : ℝ) (hB : 0≤B) (hAB : 1≤A-B) (hε : 0≤ε)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hunit : IsUnit (regularizedConstant L α A B ε z).det)
    (N : ℕ) [NeZero N] (hN : Even N) (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicBlockProduct N (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z) 1‖≤
      ‖cyclicBlockProduct N (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z) w‖ := by
  apply cyclicBlockProduct_even_norm_mono N hN _ hunit
    (regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric)
    (actualRows L α A B z) (actualPoles L z) ?_ w hw
  intro i
  exact (regularized_eigenvalue_exclusion_physical α hα A B ε hB hAB hε L z hz hgeneric hunit i).imp le_of_lt id

/-- Remove nonsingularity of the constant by positive regularization,
while comparing the full cleared cyclic product at even temporal extent. -/
theorem actual_cyclic_even_norm_mono (α : ℝ) (hα : 0<α) (A B : ℝ) (hB : 0≤B) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (N : ℕ) [NeZero N] (hN : Even N) (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicBlockProduct N (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) 1‖≤
      ‖cyclicBlockProduct N (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) w‖ := by
  let C:=temporalStieltjesConstant L α A B z
  let V:=actualRows L α A B z
  let t:=actualPoles L z
  have hC : C.IsHermitian:=actual_constant_hermitian L α A B hα (by linarith) z hz hgeneric
  have he : ∀ᶠε : ℝ in 𝓝[>] 0,
      ‖cyclicBlockProduct N (C+(ε:ℂ) • 1) V t 1‖≤‖cyclicBlockProduct N (C+(ε:ℂ) • 1) V t w‖ := by
    filter_upwards [eventually_isUnit_positive_regularization C hC,self_mem_nhdsWithin] with ε hunit hε
    exact actual_regularized_cyclic_even_norm_mono α hα A B ε hB hAB hε.le
      L z hz hgeneric hunit N hN w hw
  have hleft:=((continuous_cyclicBlockProduct_regularization N C V t 1).norm.continuousAt
    (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hright:=((continuous_cyclicBlockProduct_regularization N C V t w).norm.continuousAt
    (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h:=le_of_tendsto_of_tendsto hleft hright he
  simpa only [Complex.ofReal_zero,zero_smul,add_zero] using h

open SU2WilsonAveragedGaussianOrdering
lemma cyclicGeometricProduct_even_norm_mono (α : ℝ) (hα : 0<α)
    (A B : ℝ) (hB : 0≤B) (hAB : 1≤A-B) (L : ℕ) [NeZero L]
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0)
    (N : ℕ) [NeZero N] (hN : Even N) (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicGeometricProduct L α A B z N 1‖≤‖cyclicGeometricProduct L α A B z N w‖ := by
  obtain ⟨q,hq,_,hqgen⟩:=exists_unit_root_cos L 0 (by norm_num) (by norm_num)
  let z':=Fin.cons q (Fin.tail z)
  have hz' (μ : Fin 4) : ‖z' μ‖=1:=Fin.cases hq (fun ν=>hz ν.succ) μ
  have hg (μ : Fin 4) : 1-(z' μ)^L≠0:=Fin.cases hqgen (fun ν=>hsp ν) μ
  have h:=actual_cyclic_even_norm_mono α hα A B hB hAB L z' hz' hg N hN w hw
  simp only [z',temporalConstant_cons,actualRows_cons,actualPoles_cons] at h
  rw [cyclicGeometricProduct_eq L α A B hα (by linarith) z hz hsp N 1 (by norm_num),
    cyclicGeometricProduct_eq L α A B hα (by linarith) z hz hsp N w hw,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma cyclicGeometricProduct_even_le (α : ℝ) (hα : 0<α)
    (A B : ℝ) (hB : 0≤B) (hAB : 1≤A-B) (L : ℕ) [NeZero L]
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hsp : ∀μ : Fin 3,1-(z μ.succ)^L≠0)
    (N : ℕ) [NeZero N] (hN : Even N) (w : ℂ) (hw : ‖w‖=1) :
    cyclicGeometricProduct L α A B z N 1≤cyclicGeometricProduct L α A B z N w := by
  have h:=cyclicGeometricProduct_even_norm_mono α hα A B hB hAB L z hz hsp N hN w hw
  have h1:=(cyclicGeometricProduct_pos L α A B hα hB hAB z hz hsp N 1).le
  have hw':=(cyclicGeometricProduct_pos L α A B hα hB hAB z hz hsp N w).le
  apply Complex.le_def.mpr
  constructor
  · simpa only [Complex.re_eq_norm.mpr h1,Complex.re_eq_norm.mpr hw'] using h
  · exact (Complex.le_def.mp h1).2.symm.trans (Complex.le_def.mp hw').2

#print axioms cyclicGeometricProduct_even_le

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedGaussianNoise SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussian SU2WilsonAveragedSchur

theorem canonicalDeterminantProduct_time_le_even (α : ℝ) (hα : 0<α)
    (A B : ℝ) (hB : 0≤B) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] (hN : Even N) (ζ : Fin 4 → ℂ)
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
    exact cyclicGeometricProduct_even_le α hα A B hB hAB L _ (spatialFinePhases_norm L ζ σ)
      (spatialFinePhases_generic L N ζ hz hsp σ) N hN (ζ 0) (hz 0)

theorem canonicalDeterminantProduct_axis_le_even (α : ℝ) (hα : 0<α)
    (A B : ℝ) (hB : 0≤B) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] (hN : Even N) (ζ : Fin 4 → ℂ)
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
      canonicalDeterminantProduct_time_le_even α hα A B hB hAB L N hN _ (fun ν=>hz (π ν)) hg
    _=canonicalDeterminantProduct L α A B N ζ:=canonicalDeterminantProduct_permute L α A B N ζ π

theorem chargedDeterminant_unwind_generic_even {α : ℝ} (hα : 0<α)
    (n j : ℕ) (hN : Even (n+3)) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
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
  exact canonicalDeterminantProduct_axis_le_even α hα _ _ (noiseCoefficients_nonneg (j+1)).2
    (noiseA_sub_noiseB_ge (j+1) (by omega)) _ (n+3) hN
    (fun ν=>(b 0 ν:ℂ)^2) (by intro ν;rw [norm_pow];simp) μ hgeneric


open SU2WilsonAveragedCartanJets

/-- Compatible phase perturbations remove spatial genericity from the
one-axis comparison of the actual charged determinant. -/
theorem chargedDeterminant_unwind_even {α : ℝ} (hα : 0<α)
    (n j : ℕ) (hN : Even (n+3)) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (μ : Fin 4) :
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
    exact chargedDeterminant_unwind_generic_even hα n j hN (perturbFamily b μ ε)
      (perturbFamily_compatible b hb μ ε) μ hε
  have htL:=(hL.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have htR:=(hR.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h:=le_of_tendsto_of_tendsto htL htR he
  simpa only [perturbFamily_zero] using h

/-- On an even-sided torus the full physical reference determinant is
minimal for every positive alpha, every finite depth and every compatible
constant Cartan family. Harmonic reference directions are retained. -/
theorem chargedDeterminant_reference_le_even {α : ℝ} (hα : 0<α)
    (n j : ℕ) (hN : Even (n+3)) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)≤
      SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ)) := by
  let b1:=unwindFamily b 0
  let b2:=unwindFamily b1 1
  let b3:=unwindFamily b2 2
  let b4:=unwindFamily b3 3
  have hb1:=unwindFamily_compatible b hb 0
  have hb2:=unwindFamily_compatible b1 hb1 1
  have hb3:=unwindFamily_compatible b2 hb2 2
  have h1:=chargedDeterminant_unwind_even hα n j hN b hb 0
  have h2:=chargedDeterminant_unwind_even hα n j hN b1 hb1 1
  have h3:=chargedDeterminant_unwind_even hα n j hN b2 hb2 2
  have h4:=chargedDeterminant_unwind_even hα n j hN b3 hb3 3
  have he : b4=fun _ _=>1 := by
    funext k ν
    fin_cases ν <;> simp [b4,b3,b2,b1,unwindFamily]
  have h:=h4.trans (h3.trans (h2.trans h1))
  change SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b4 k ν:ℂ))≤_ at h
  simpa only [he,Circle.coe_one] using h

theorem flat_gaussian_entropy_nonneg_even {α : ℝ} (hα : 0<α)
    (n j : ℕ) (hN : Even (n+3)) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    0≤Real.log (SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k ν=>(b k ν:ℂ))).re-
      Real.log (SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)).re := by
  have h:=(Complex.le_def.mp (chargedDeterminant_reference_le_even hα n j hN b hb)).1
  have hp : 0<(SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)).re := by
    have h:=SU2WilsonAveragedGaussian.gramMatrix_det_re_pos hα n j (fun _ _=>1) (by intros;simp)
    rw [SU2WilsonAveragedSchur.det_gramMatrix hα n j (fun _ _=>1) (by intros;simp)] at h
    exact h
  exact sub_nonneg.mpr (Real.log_le_log hp h)

/-- The actual normalized Haar free energy has a nonnegative Gaussian
limit at each fixed even volume and finite depth. No eventual finite-beta
sign or volume-uniform limit exchange is asserted. -/
theorem flat_haar_nonnegative_limit_even {α : ℝ} (hα : 0<α)
    (n j : ℕ) (hN : Even (n+3)) (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    ∃c : ℝ,0≤c ∧ Tendsto
      (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[>] 0) (𝓝 c) := by
  exact ⟨_,flat_gaussian_entropy_nonneg_even hα n j hN b hb,
    SU2WilsonAveragedSchur.tendsto_generatedFreeEnergy_schur hα n j b hb⟩

#print axioms flat_haar_nonnegative_limit_even

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEvenEntropy
