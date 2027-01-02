/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingLocality
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalJets

/-!
# Regional Haar normalization about the actual generated minimum

The exact generated prior, current normalized averaging kernel and
complete integer-path source remain in the density. All positive
continuous prefixes are allowed. Rooted axial geometry gives the sharp
one-eighth bound for the sum of changes of the actual ordered means.
The generated prior and current kernel have respective log moduli s and
s/4 in the root chord sum. At the literal frozen source rate the full
sourced weight has modulus at most 2s when 4beta <= s.

On a selected root patch S, with an arbitrary exterior and retained field,
compactness constructs the true source-dependent group-cost minima.
Product Haar translation and the one-link thermal bound give

  abs(log Z_t - log Z_0 - (m_0 - m_t))
    <= card(S) * (5/2 + 16*log(2s)),

for s >= 1. Here m_t is minus the logarithm of the maximum density,
relative to the declared product Haar base. It is not identified with an
exponential-chart minimum containing a Jacobian. No regularity premise,
source-set cardinality or actual prefix depth enters the coefficient.
The concrete Wilson consumer uses the original Wilson weight and the
unchanged width 4betaStart at every previous averaging step.

This entropy grows logarithmically with betaStart and counts every
integrated coordinate. For seed patches with card(S) <= 24card(B), the
fixed logarithmic window pays it from an explicitly chosen margin.
Good connector variables keep their separate spatial/reference cost.
This is not the uniform H_cond*card(T) bound. Physical bad barriers above
the actual minima, matching with the completed kinetic reference,
generated structural preservation and connected differentiated activities
remain separate estimates. No signed marginal reserve follows here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedRegional
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedCartanJets
open WilsonCycleSecondResponse WilsonFlatGaussianSources
open WilsonKineticReference WilsonKineticWinding WilsonConditionalWinding
open SU2WilsonAveragedClassical
open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.ProbabilityTheory.LocalConvexity
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q


open WilsonWindingHaarIncrement
open WilsonKineticResponse (sourceRate sourceRate_pos)
open WilsonWindingRegionalPayment WilsonRegionalLocalCost WilsonRegionalBoundaryPayment


private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

open SU2WilsonAveragedKernel

def chordDistance (u v : SU2) : ℝ := ‖quaternion u-quaternion v‖

lemma log_rho_eq (s : ℝ) (q : ℍ) (v : SU2) :
    Real.log (rho s q v)=s*pairing v q-Real.log (Z s q) := by
  rw [rho,Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp]

lemma weight_input_ratio {s : ℝ} (hs : 0≤s) (q r : ℍ) (v : SU2) :
    weight s q v≤Real.exp (s*‖q-r‖)*weight s r v := by
  simp only [weight,ContinuousMap.coe_mk,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb : pairing v q-pairing v r≤‖q-r‖ := by
    rw [pairing,pairing,←inner_sub_right]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_quaternion,one_mul]))
  nlinarith only [mul_le_mul_of_nonneg_left hb hs]

lemma Z_input_ratio {s : ℝ} (hs : 0≤s) (q r : ℍ) :
    Z s q≤Real.exp (s*‖q-r‖)*Z s r := by
  simp only [Z]
  rw [←integral_const_mul]
  exact integral_mono (ci volume (weight s q).continuous)
    (ci volume (continuous_const.mul (weight s r).continuous)) (weight_input_ratio hs q r)

lemma log_Z_input_modulus {s : ℝ} (hs : 0≤s) (q r : ℍ) :
    |Real.log (Z s q)-Real.log (Z s r)|≤s*‖q-r‖ := by
  have hqr:=Real.log_le_log (Z_pos s q) (Z_input_ratio hs q r)
  have hrq:=Real.log_le_log (Z_pos s r) (Z_input_ratio hs r q)
  rw [Real.log_mul (Real.exp_ne_zero _) (Z_pos s r).ne',Real.log_exp] at hqr
  rw [Real.log_mul (Real.exp_ne_zero _) (Z_pos s q).ne',Real.log_exp,norm_sub_rev] at hrq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma log_rho_input_modulus {s : ℝ} (hs : 0≤s) (q r : ℍ) (v : SU2) :
    |Real.log (rho s q v)-Real.log (rho s r v)|≤2*s*‖q-r‖ := by
  rw [log_rho_eq,log_rho_eq]
  have hp : |s*(pairing v q-pairing v r)|≤s*‖q-r‖ := by
    rw [abs_mul,abs_of_nonneg hs,pairing,pairing,←inner_sub_right]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_quaternion,one_mul])) hs
  have hz:=log_Z_input_modulus hs q r
  have he : s*pairing v q-Real.log (Z s q)-(s*pairing v r-Real.log (Z s r))=
      s*(pairing v q-pairing v r)-(Real.log (Z s q)-Real.log (Z s r)) := by ring
  rw [he]
  have ht : |s*(pairing v q-pairing v r)-(Real.log (Z s q)-Real.log (Z s r))|≤
      |s*(pairing v q-pairing v r)|+|Real.log (Z s q)-Real.log (Z s r)| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (s*(pairing v q-pairing v r)) (Real.log (Z s q)-Real.log (Z s r))
  exact ht.trans ((add_le_add hp hz).trans_eq (by ring))

lemma log_rho_output_modulus {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (v w : SU2) :
    |Real.log (rho s q v)-Real.log (rho s q w)|≤s*chordDistance v w := by
  rw [log_rho_eq,log_rho_eq,sub_sub_sub_cancel_right]
  rw [←mul_sub,abs_mul,abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  unfold pairing
  rw [←inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hq)

lemma mul_chordDistance (a b c d : SU2) :
    chordDistance (a*b) (c*d)≤chordDistance a c+chordDistance b d := by
  unfold chordDistance
  simp only [quaternion_mul]
  have he : quaternion a*quaternion b-quaternion c*quaternion d=
      (quaternion a-quaternion c)*quaternion b+quaternion c*(quaternion b-quaternion d) := by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul,norm_quaternion,mul_one,one_mul])

lemma mean_rooted_modulus (n : ℕ) (V : Field n) (u v : RootConfig n) (l : Link 4 n) :
    ‖mean (rootedSection n V u) l-mean (rootedSection n V v) l‖≤
      (1/16:ℝ)*∑ε : MaxwellAveragedBlock.Cell 4,
        (chordDistance (rootedSection n V u (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))
            (rootedSection n V v (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))+
         chordDistance (rootedSection n V u (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))
            (rootedSection n V v (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))) := by
  have hg (w : RootConfig n) : gaugeFix (rootedSection n V w)=rootedSection n V w :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  simp only [mean,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤1/16)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ε _
  rw [path_eq_gaugeFix_pair,path_eq_gaugeFix_pair,hg u,hg v]
  exact mul_chordDistance _ _ _ _

lemma mean_sum_modulus (n : ℕ) (V : Field n) (u v : RootConfig n) :
    (∑l : Link 4 n,‖mean (rootedSection n V u) l-mean (rootedSection n V v) l‖)≤
      (1/8:ℝ)*∑e : Link 4 (doubleIndex n),chordDistance (rootedSection n V u e) (rootedSection n V v e) := by
  apply (sum_le_sum (fun l _=>mean_rooted_modulus n V u v l)).trans_eq
  rw [←mul_sum,sum_cells_pair n (fun e=>chordDistance (rootedSection n V u e) (rootedSection n V v e))]
  ring


lemma chordDistance_mul_right (a b c : SU2) : chordDistance (a*c) (b*c)=chordDistance a b := by
  unfold chordDistance
  rw [quaternion_mul,quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]

lemma rooted_chord_sum (n : ℕ) (V : Field n) (u v : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),chordDistance (rootedSection n V u e) (rootedSection n V v e))=
      ∑i,chordDistance (u i) (v i) := by
  have he (e : Link 4 (doubleIndex n)) :
      chordDistance (rootedSection n V u e) (rootedSection n V v e)=
      SU2WilsonAveragedSmallFieldHessian.rootedAmplitude n (fun i=>chordDistance (u i) (v i)) e := by
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply,chordDistance_mul_right]
    obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [SU2WilsonAveragedHaarFrames.extendNoise_index,
      SU2WilsonAveragedSmallFieldHessian.rootedAmplitude,Equiv.symm_apply_apply]
    all_goals first | rfl | (split_ifs <;> simp [chordDistance]) | simp [chordDistance]
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

private lemma ratio_of_log {a b D : ℝ} (ha : 0<a) (hb : 0<b)
    (h : |Real.log a-Real.log b|≤D) : a≤Real.exp D*b := by
  calc
    _=Real.exp (Real.log a) := (Real.exp_log ha).symm
    _≤Real.exp (D+Real.log b) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h).2])
    _=_ := by rw [Real.exp_add,Real.exp_log hb]

lemma kernel_input_modulus (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n) (u v : RootConfig n) :
    |Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
      Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V v))|≤
      (s/4)*(∑i,chordDistance (u i) (v i)) := by
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]
  rw [Real.log_prod (fun l _=>(rho_pos s _ (V l)).ne'),
    Real.log_prod (fun l _=>(rho_pos s _ (V l)).ne'),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun l _=>log_rho_input_modulus hs _ _ (V l))).trans
  rw [←mul_sum]
  have hh:=mul_le_mul_of_nonneg_left (mean_sum_modulus n V u v) (mul_nonneg (by norm_num : (0:ℝ)≤2) hs)
  rw [rooted_chord_sum] at hh
  exact hh.trans_eq (by ring)

lemma kernel_output_modulus (n : ℕ) {s : ℝ} (hs : 0≤s)
    (U : Field (doubleIndex n)) (V W : Field n) :
    |Real.log (SU2WilsonAveragedBlock.density n s (V,U))-
      Real.log (SU2WilsonAveragedBlock.density n s (W,U))|≤
      s*(∑l,chordDistance (V l) (W l)) := by
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]
  rw [Real.log_prod (fun l _=>(rho_pos s _ (V l)).ne'),
    Real.log_prod (fun l _=>(rho_pos s _ (W l)).ne'),←sum_sub_distrib]
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l _=>
    log_rho_output_modulus hs _ (norm_mean_le U l) (V l) (W l)))).trans_eq (by rw [mul_sum])

lemma coarseDensity_ratio (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex n),ℝ)) (hA : ∀U,0≤A U) (V W : Field n) :
    coarseDensity n s A V≤Real.exp (s*(∑l,chordDistance (V l) (W l)))*coarseDensity n s A W := by
  change (∫U,A U*SU2WilsonAveragedBlock.density n s (V,U))≤
    Real.exp (s*(∑l,chordDistance (V l) (W l)))*(∫U,A U*SU2WilsonAveragedBlock.density n s (W,U))
  rw [←integral_const_mul]
  apply integral_mono (ci volume (by fun_prop)) (ci volume (by fun_prop))
  intro U
  have hh:=ratio_of_log (SU2WilsonAveragedBlock.density_pos n s (V,U))
    (SU2WilsonAveragedBlock.density_pos n s (W,U)) (kernel_output_modulus n hs U V W)
  nlinarith only [mul_le_mul_of_nonneg_left hh (hA U)]

lemma coarseDensity_log_modulus (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex n),ℝ)) (hA : ∀U,0<A U) (V W : Field n) :
    |Real.log (coarseDensity n s A V)-Real.log (coarseDensity n s A W)|≤
      s*(∑l,chordDistance (V l) (W l)) := by
  have hv:=coarseDensity_pos n s A hA V
  have hw:=coarseDensity_pos n s A hA W
  have h1:=Real.log_le_log hv (coarseDensity_ratio n hs A (fun U=>(hA U).le) V W)
  have h2:=Real.log_le_log hw (coarseDensity_ratio n hs A (fun U=>(hA U).le) W V)
  rw [Real.log_mul (Real.exp_ne_zero _) hw.ne',Real.log_exp] at h1
  rw [Real.log_mul (Real.exp_ne_zero _) hv.ne',Real.log_exp] at h2
  have hsym : (∑l,chordDistance (W l) (V l))=∑l,chordDistance (V l) (W l) := by
    apply sum_congr rfl
    intro l _
    exact norm_sub_rev _ _
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- The actual next conditional after an arbitrary positive integration prefix. -/
def currentWeight (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (V : Field n) :
    C(RootConfig n,ℝ) :=
  ⟨fun u=>coarseDensity (doubleIndex n) s A (rootedSection n V u)*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V u),by fun_prop⟩

lemma currentWeight_pos (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (u : RootConfig n) : 0<currentWeight n s A V u :=
  mul_pos (coarseDensity_pos (doubleIndex n) s A hA _) (SU2WilsonAveragedBlock.density_pos n s _)

lemma currentWeight_log_modulus (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (u v : RootConfig n) :
    |Real.log (currentWeight n s A V u)-Real.log (currentWeight n s A V v)|≤
      (5*s/4)*(∑i,chordDistance (u i) (v i)) := by
  have hprior:=coarseDensity_log_modulus (doubleIndex n) hs A hA (rootedSection n V u) (rootedSection n V v)
  rw [rooted_chord_sum] at hprior
  have hkernel:=kernel_input_modulus n hs V u v
  have hpu:=coarseDensity_pos (doubleIndex n) s A hA (rootedSection n V u)
  have hpv:=coarseDensity_pos (doubleIndex n) s A hA (rootedSection n V v)
  simp only [currentWeight,ContinuousMap.coe_mk] at *
  rw [Real.log_mul hpu.ne' (SU2WilsonAveragedBlock.density_pos n s _).ne',
    Real.log_mul hpv.ne' (SU2WilsonAveragedBlock.density_pos n s _).ne']
  have he : Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V u))+
      Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
      (Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V v))+
      Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V v)))=
      (Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V u))-
        Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V v)))+
      (Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
        Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V v))) := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hprior hkernel).trans_eq (by ring))

section Haar
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma integral_root_translate (ξ : ι→SU2) (F : (ι→SU2)→ℝ) :
    (∫u : ι→SU2,F (fun i=>u i*ξ i))=∫u : ι→SU2,F u := by
  let e:=MeasurableEquiv.piCongrRight (fun i=>MeasurableEquiv.mulRight (ξ i))
  have hm : MeasurePreserving e volume volume :=
    measurePreserving_pi (fun _ : ι=>(volume : Measure SU2)) (fun _=>volume)
      (fun i=>measurePreserving_mul_right volume (ξ i))
  exact hm.integral_comp' F

lemma chordDistance_mul_self (u v : SU2) : chordDistance (u*v) v=‖quaternion u-1‖ := by
  have hh:=chordDistance_mul_right u 1 v
  simpa only [one_mul,chordDistance,quaternion_one] using hh

lemma chord_young (c : ℝ) (u : SU2) : c*‖quaternion u-1‖≤1/2+c^2*potential u := by
  have hs:=sq_nonneg (c*‖quaternion u-1‖-1)
  have hq:=norm_quaternion_sub_one_sq u
  nlinarith only [hs,hq]

lemma haar_lower_of_log_modulus (f : C(ι→SU2,ℝ)) (hf : ∀x,0<f x) (c : ℝ)
    (hmod : ∀x y,|Real.log (f x)-Real.log (f y)|≤c*(∑i,chordDistance (x i) (y i)))
    (ξ : ι→SU2) :
    f ξ*Real.exp (-(Fintype.card ι:ℝ)/2)*Thermal.laplace (c^2)^Fintype.card ι≤∫u,f u := by
  have hp (u : ι→SU2) :
      f ξ*Real.exp (-(Fintype.card ι:ℝ)/2)*Real.exp (-c^2*SU2HaarLaplace.coordinatePotential u)≤
      f (fun i=>u i*ξ i) := by
    have hm:=hmod ξ (fun i=>u i*ξ i)
    have hd : (∑i,chordDistance (ξ i) (u i*ξ i))=∑i,‖quaternion (u i)-1‖ := by
      apply sum_congr rfl
      intro i _
      rw [chordDistance,norm_sub_rev]
      exact chordDistance_mul_self (u i) (ξ i)
    rw [hd, mul_sum] at hm
    have hy : (∑i,c*‖quaternion (u i)-1‖)≤
        (Fintype.card ι:ℝ)/2+c^2*SU2HaarLaplace.coordinatePotential u := by
      apply (sum_le_sum (fun i (_ : i∈(univ : Finset ι))=>chord_young c (u i))).trans_eq
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,←mul_sum,SU2HaarLaplace.coordinatePotential]
      ring
    calc
      _=Real.exp (Real.log (f ξ)-(Fintype.card ι:ℝ)/2-c^2*SU2HaarLaplace.coordinatePotential u) := by
        rw [sub_eq_add_neg,sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (hf ξ)]
        ring
      _≤Real.exp (Real.log (f (fun i=>u i*ξ i))) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hm).2,hy])
      _=_ := Real.exp_log (hf _)
  have htrans : Continuous (fun u : ι→SU2 => fun i => u i * ξ i) := by
    exact continuous_pi fun i => (continuous_apply i).mul continuous_const
  have hftrans := f.continuous.comp htrans
  calc
    _=∫u : ι→SU2,f ξ*Real.exp (-(Fintype.card ι:ℝ)/2)*
        Real.exp (-c^2*SU2HaarLaplace.coordinatePotential u) := by
      rw [integral_const_mul,integral_exp_coordinatePotential]
    _≤∫u : ι→SU2,f (fun i=>u i*ξ i) :=
      integral_mono (ci volume (by unfold SU2HaarLaplace.coordinatePotential;fun_prop))
        (ci volume hftrans) hp
    _=_ := integral_root_translate ξ f

lemma haar_log_partition_lower (f : C(ι→SU2,ℝ)) (hf : ∀x,0<f x) {c : ℝ} (hc : 1≤c)
    (hmod : ∀x y,|Real.log (f x)-Real.log (f y)|≤c*(∑i,chordDistance (x i) (y i)))
    (ξ : ι→SU2) :
    Real.log (f ξ)-(Fintype.card ι:ℝ)*(5/2+16*Real.log c)≤Real.log (∫u,f u) := by
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hl:=haar_lower_of_log_modulus f hf c hmod ξ
  have hp : 0<f ξ*Real.exp (-(Fintype.card ι:ℝ)/2)*Thermal.laplace (c^2)^Fintype.card ι :=
    mul_pos (mul_pos (hf ξ) (Real.exp_pos _)) (pow_pos (Thermal.laplace_pos _) _)
  have hlog:=Real.log_le_log hp hl
  rw [Real.log_mul (mul_pos (hf ξ) (Real.exp_pos _)).ne' (pow_pos (Thermal.laplace_pos _) _).ne',
    Real.log_mul (hf ξ).ne' (Real.exp_ne_zero _),Real.log_exp,Real.log_pow] at hlog
  have hk:=kernelCorrection_le_log (show 1≤c^2 by nlinarith only [hc])
  rw [kernelCorrection_eq_neg_log_laplace,Real.log_pow] at hk
  have hh:=mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (Fintype.card ι): (0:ℝ)≤Fintype.card ι)
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hlog,hh]

lemma haar_log_partition_bounds (f : C(ι→SU2,ℝ)) (hf : ∀x,0<f x) {c : ℝ} (hc : 1≤c)
    (hmod : ∀x y,|Real.log (f x)-Real.log (f y)|≤c*(∑i,chordDistance (x i) (y i)))
    (ξ : ι→SU2) (hmax : ∀u,f u≤f ξ) :
    Real.log (f ξ)-(Fintype.card ι:ℝ)*(5/2+16*Real.log c)≤Real.log (∫u,f u) ∧
      Real.log (∫u,f u)≤Real.log (f ξ) := by
  refine ⟨haar_log_partition_lower f hf hc hmod ξ,?_⟩
  have hi:=integral_mono (ci volume f.continuous) (integrable_const (f ξ)) hmax
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hi
  exact Real.log_le_log (WilsonBlockElimination.partition_pos volume f hf) hi


end Haar


lemma selected_chord_sum (n : ℕ) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u v : S→SU2) :
    (∑i,chordDistance (Function.updateFinset ξ S u i) (Function.updateFinset ξ S v i))=
      ∑i : S,chordDistance (u i) (v i) := by
  let f:=fun i=>chordDistance (Function.updateFinset ξ S u i) (Function.updateFinset ξ S v i)
  have ho (i : RootIndex n) (_ : i∈(univ : Finset (RootIndex n))) (hi : i∉S) : f i=0 := by
    simp only [f,Function.updateFinset,dite_eq_right hi,chordDistance,sub_self,norm_zero]
  change (∑i,f i)=_
  rw [←sum_subset (subset_univ S) ho,←sum_coe_sort S f]
  apply sum_congr rfl
  intro i _
  simp only [f,Function.updateFinset,dite_eq_left i.property]

lemma source_chord_modulus (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u v : RootConfig n) :
    sourceRate*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V v)|≤
      ∑i,chordDistance (u i) (v i) := by
  let w : RootConfig n:=fun i=>u i*(v i)⁻¹
  obtain ⟨A,hAz,hπ,he⟩:=exists_root_log n univ w
    (fun i hi=>False.elim (hi (Finset.mem_univ i)))
  have hfield : field n (rootedSection n V v) A=rootedSection n V u := by
    rw [field_eq_rootedSection]
    congr 1
    funext i
    simp only [rotateRoot,he,w,mul_assoc,inv_mul_cancel,mul_one]
  have hnorm (i : RootIndex n) : ‖A i‖≤2*chordDistance (u i) (v i) := by
    have hq:=norm_quaternion_sub_one_sq (expChart (A i))
    have hdist : ‖quaternion (expChart (A i))-1‖=chordDistance (u i) (v i) := by
      have hh:=chordDistance_mul_right (expChart (A i)) 1 (v i)
      simpa only [he,w,mul_assoc,inv_mul_cancel,mul_one,one_mul,chordDistance,quaternion_one] using hh.symm
    rw [hdist] at hq
    have hlow:=SU2HaarLaplace.potential_expChart_lower (hπ i)
    have hh:=mul_le_mul_of_nonneg_left hlow (sq_nonneg Real.pi)
    have heq : Real.pi^2*(2/Real.pi^2*‖A i‖^2)=2*‖A i‖^2 := by field_simp
    rw [heq] at hh
    have hπsq : Real.pi^2≤16 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
    have hψ : 0≤potential (expChart (A i)) := (potential_bounds _).1
    have hd : 0≤chordDistance (u i) (v i) := norm_nonneg _
    nlinarith only [hh,hq,mul_le_mul_of_nonneg_right hπsq hψ,norm_nonneg (A i),hd]
  have hm : mass A≤4*(∑i,‖A i‖) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    nlinarith only [hπ i,Real.pi_le_four,norm_nonneg (A i)]
  have hF:=WilsonConditionalReference.referenceForceBudget_le
  have hB:=WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
  have hinc:=energy_increment n j (rootedSection n V v) (by norm_num : (0:ℝ)≤2)
    (fun p=>WilsonWindingLocality.chordSize_le_two _ p) T A
  rw [hfield] at hinc
  have hsum : (∑i,‖A i‖)≤2*(∑i,chordDistance (u i) (v i)) := by
    simpa only [mul_sum] using sum_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>hnorm i)
  have hsum0 : 0≤∑i,‖A i‖ := sum_nonneg (fun i _=>norm_nonneg _)
  have hd0 : 0≤∑i,chordDistance (u i) (v i) := sum_nonneg (fun i _=>norm_nonneg _)
  have hinc' : |integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V v)|≤
      4*WilsonConditionalReference.referenceHessianBudget*(∑i,‖A i‖) := by
    have hbpos:=WilsonConditionalReference.referenceHessianBudget_pos
    nlinarith only [hinc,mul_le_mul_of_nonneg_left hm hbpos.le,mul_le_mul_of_nonneg_right hF hsum0]
  have hh:=mul_le_mul_of_nonneg_left hinc' sourceRate_pos.le
  have hb:=mul_le_mul_of_nonneg_right hB hsum0
  nlinarith only [hh,hb,hsum,hd0]

/-- The complete source remains in the actual regional density. -/
def sourcedWeight (n j : ℕ) (s β t : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) : C(RootConfig n,ℝ) :=
  ⟨fun u=>Real.exp (t*β*integerEnergy j T (rootedSection n V u))*currentWeight n s A V u,by fun_prop⟩

lemma sourcedWeight_pos (n j : ℕ) (s β t : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (u : RootConfig n) :
    0<sourcedWeight n j s β t A V T u := mul_pos (Real.exp_pos _) (currentWeight_pos n s A hA V u)

lemma sourcedWeight_log_modulus (n j : ℕ) {s β t : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (ht : 0≤t) (htσ : t≤sourceRate) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (u v : RootConfig n) :
    |Real.log (sourcedWeight n j s β t A V T u)-Real.log (sourcedWeight n j s β t A V T v)|≤
      (2*s)*(∑i,chordDistance (u i) (v i)) := by
  have h0s : 0≤s := by linarith
  have hp:=currentWeight_log_modulus n h0s A hA V u v
  have hsrc:=source_chord_modulus n j V T u v
  have htβ : 0≤t*β := mul_nonneg ht hβ
  have hσ : t*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V v)|≤
      ∑i,chordDistance (u i) (v i) :=
    (mul_le_mul_of_nonneg_right htσ (abs_nonneg _)).trans hsrc
  have hsp:=mul_le_mul_of_nonneg_left hσ hβ
  have he : |t*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V v))|≤
      β*(∑i,chordDistance (u i) (v i)) := by
    rw [abs_mul,abs_of_nonneg htβ]
    nlinarith only [hsp]
  simp only [sourcedWeight,ContinuousMap.coe_mk]
  rw [Real.log_mul (Real.exp_ne_zero _) (currentWeight_pos n s A hA V u).ne',
    Real.log_mul (Real.exp_ne_zero _) (currentWeight_pos n s A hA V v).ne',Real.log_exp,Real.log_exp]
  have ha : t*β*integerEnergy j T (rootedSection n V u)+Real.log (currentWeight n s A V u)-
      (t*β*integerEnergy j T (rootedSection n V v)+Real.log (currentWeight n s A V v))=
      t*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V v))+
      (Real.log (currentWeight n s A V u)-Real.log (currentWeight n s A V v)) := by ring
  rw [ha]
  apply ((abs_add_le _ _).trans (add_le_add he hp)).trans
  have hdist : 0≤∑i,chordDistance (u i) (v i) := sum_nonneg (fun i _=>norm_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right hs hdist,mul_nonneg h0s hdist]


def regionalSource (n j : ℕ) (s β t : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>sourcedWeight n j s β t A V T (Function.updateFinset ξ S u),by
    exact (sourcedWeight n j s β t A V T).continuous.comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩

lemma regionalSource_pos (n j : ℕ) (s β t : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    0<regionalSource n j s β t A V T S ξ u := sourcedWeight_pos n j s β t A hA V T _

lemma regionalSource_log_modulus (n j : ℕ) {s β t : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (ht : 0≤t) (htσ : t≤sourceRate) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (u v : S→SU2) :
    |Real.log (regionalSource n j s β t A V T S ξ u)-Real.log (regionalSource n j s β t A V T S ξ v)|≤
      (2*s)*(∑i : S,chordDistance (u i) (v i)) := by
  simpa only [regionalSource,ContinuousMap.coe_mk,selected_chord_sum] using
    sourcedWeight_log_modulus n j hβ hs ht htσ A hA V T
      (Function.updateFinset ξ S u) (Function.updateFinset ξ S v)

lemma regional_minimum_bounds (n j : ℕ) {s β t : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hs1 : 1≤s)
    (ht : 0≤t) (htσ : t≤sourceRate) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (x : S→SU2)
    (hmax : ∀u,regionalSource n j s β t A V T S ξ u≤regionalSource n j s β t A V T S ξ x) :
    Real.log (regionalSource n j s β t A V T S ξ x)-(S.card:ℝ)*(5/2+16*Real.log (2*s))≤
      Real.log (∫u : S→SU2,regionalSource n j s β t A V T S ξ u) ∧
    Real.log (∫u : S→SU2,regionalSource n j s β t A V T S ξ u)≤
      Real.log (regionalSource n j s β t A V T S ξ x) := by
  simpa only [Fintype.card_coe] using haar_log_partition_bounds
    (regionalSource n j s β t A V T S ξ) (regionalSource_pos n j s β t A hA V T S ξ)
    (show 1≤2*s by linarith) (regionalSource_log_modulus n j hβ hs ht htσ A hA V T S ξ) x hmax

/-- Actual full-Haar source entropy retains its exact moving minimum shift. -/
lemma exists_regional_source_entropy (n j : ℕ) {s β t : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hs1 : 1≤s)
    (ht : 0≤t) (htσ : t≤sourceRate) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀U,0<A U) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    ∃x₀ xₜ : S→SU2,
      (∀u,regionalSource n j s β 0 A V T S ξ u≤regionalSource n j s β 0 A V T S ξ x₀) ∧
      (∀u,regionalSource n j s β t A V T S ξ u≤regionalSource n j s β t A V T S ξ xₜ) ∧
      |Real.log (∫u : S→SU2,regionalSource n j s β t A V T S ξ u)-
        Real.log (∫u : S→SU2,regionalSource n j s β 0 A V T S ξ u)-
        (Real.log (regionalSource n j s β t A V T S ξ xₜ)-
          Real.log (regionalSource n j s β 0 A V T S ξ x₀))|≤
        (S.card:ℝ)*(5/2+16*Real.log (2*s)) := by
  obtain ⟨x₀,_,hx₀⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (regionalSource n j s β 0 A V T S ξ).continuous.continuousOn
  obtain ⟨xₜ,_,hxₜ⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (regionalSource n j s β t A V T S ξ).continuous.continuousOn
  have hm₀ : ∀u,regionalSource n j s β 0 A V T S ξ u≤regionalSource n j s β 0 A V T S ξ x₀ :=
    fun u=>hx₀ (Set.mem_univ u)
  have hmₜ : ∀u,regionalSource n j s β t A V T S ξ u≤regionalSource n j s β t A V T S ξ xₜ :=
    fun u=>hxₜ (Set.mem_univ u)
  refine ⟨x₀,xₜ,hm₀,hmₜ,?_⟩
  have hb₀:=regional_minimum_bounds n j hβ hs hs1 (le_refl 0) sourceRate_pos.le A hA V T S ξ x₀ hm₀
  have hbₜ:=regional_minimum_bounds n j hβ hs hs1 ht htσ A hA V T S ξ xₜ hmₜ
  exact abs_le.mpr ⟨by linarith only [hbₜ.1,hb₀.2],by linarith only [hb₀.1,hbₜ.2]⟩

lemma window_entropy_budget_of_margin {β₀ p₀ a : ℝ} (hβ₀ : 1≤β₀)
    (_ha : 0≤a) (hp₀ : 1224≤a*p₀^2)
    (N B : ℕ) (hN : N≤24*B) :
    (N:ℝ)*(5/2+16*Real.log (2*(4*β₀)))≤
      a*(p₀*(1+Real.log β₀)^2)^2*(B:ℝ) := by
  have hx : 0≤Real.log β₀ := Real.log_nonneg hβ₀
  have hβpos : 0<β₀ := lt_of_lt_of_le zero_lt_one hβ₀
  have hl2 : Real.log (2:ℝ)≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl8 : Real.log (8:ℝ)≤3 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hH : 5/2+16*Real.log (2*(4*β₀))≤51*(1+Real.log β₀) := by
    rw [show 2*(4*β₀)=(8:ℝ)*β₀ by ring,Real.log_mul (by norm_num : (8:ℝ)≠0) hβpos.ne']
    linarith
  have hpow : 1+Real.log β₀≤(1+Real.log β₀)^4 := by
    nlinarith only [hx,sq_nonneg (Real.log β₀),mul_nonneg hx (sq_nonneg (Real.log β₀)),sq_nonneg ((Real.log β₀)^2)]
  have hN' : (N:ℝ)≤24*(B:ℝ) := by exact_mod_cast hN
  have h1:=mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N : (0:ℝ)≤N)
  have h2:=mul_le_mul_of_nonneg_right hN' (show 0≤51*(1+Real.log β₀) by positivity)
  have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤1224))
    (Nat.cast_nonneg B : (0:ℝ)≤B)
  have h4:=mul_le_mul_of_nonneg_right hp₀ (show 0≤(1+Real.log β₀)^4*(B:ℝ) by positivity)
  nlinarith only [h1,h2,h3,h4]


lemma window_entropy_budget {β₀ p₀ : ℝ} (hβ₀ : 1≤β₀) (hp₀ : 400≤p₀)
    (N B : ℕ) (hN : N≤24*B) :
    (N:ℝ)*(5/2+16*Real.log (2*(4*β₀)))≤
      (p₀*(1+Real.log β₀)^2)^2*(B:ℝ)/64 := by
  have hh:=window_entropy_budget_of_margin (p₀:=p₀) (a:=1/64) hβ₀ (by norm_num)
    (by nlinarith only [hp₀]) N B hN
  nlinarith only [hh]

/-- The original Wilson family followed by the literal constant-width averaged chain. -/
def wilsonPrefix (n h : ℕ) (β₀ : ℝ) : C(Field (doubleIndex (doubleIndex n)),ℝ) :=
  SU2WilsonAveragedChain.density (doubleIndex (doubleIndex n)) (4*β₀) h
    (WilsonLocalResponse.realDensity
      (SU2BoundaryResponse.model (scaleIndex (doubleIndex (doubleIndex n)) h) univ)
      (SU2BoundaryResponse.model_continuous _ univ) β₀)

lemma wilsonPrefix_pos (n h : ℕ) (β₀ : ℝ) (U : Field (doubleIndex (doubleIndex n))) :
    0<wilsonPrefix n h β₀ U :=
  SU2WilsonAveragedChain.density_pos _ _ h _
    (fun X=>WilsonLocalResponse.realDensity_pos
      (SU2BoundaryResponse.model (scaleIndex (doubleIndex (doubleIndex n)) h) univ)
      (SU2BoundaryResponse.model_continuous _ univ) β₀ X) U

/-- The constants are independent of every actual prefix depth and retained/exterior field. -/
lemma wilson_regional_source_entropy (n h j : ℕ) {β₀ β t : ℝ}
    (hβ₀ : 1≤β₀) (hβ : 0≤β) (hβmax : β≤β₀) (ht : 0≤t) (htσ : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    let f:=fun a : ℝ=>regionalSource n j (4*β₀) β a (wilsonPrefix n h β₀) V T S ξ
    ∃x₀ xₜ : S→SU2,
      (∀u,f 0 u≤f 0 x₀) ∧ (∀u,f t u≤f t xₜ) ∧
      |Real.log (∫u : S→SU2,f t u)-Real.log (∫u : S→SU2,f 0 u)-
        (Real.log (f t xₜ)-Real.log (f 0 x₀))|≤
        (S.card:ℝ)*(5/2+16*Real.log (2*(4*β₀))) := by
  exact exists_regional_source_entropy n j hβ (by linarith) (by linarith)
    ht htσ (wilsonPrefix n h β₀) (wilsonPrefix_pos n h β₀) V T S ξ


end Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
