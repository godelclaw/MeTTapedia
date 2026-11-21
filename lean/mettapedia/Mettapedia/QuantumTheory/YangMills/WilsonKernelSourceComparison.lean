/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure
/-!
# Joint source-core comparison for the actual averaged Wilson chain

The complete positive winding energy has the full-group comparison

  F(rootedSection V u) <= 2 F(rootedSection V w) + 8 H sum_i potential(u_i w_i^-1),

where H is the existing volume- and reference-index-independent second-response
budget. Positivity and the global one-parameter second derivative imply this
bound without regularity of the center. Ordered paths and every winding remain.
The unchanged source rate satisfies sourceRate*H <= 10^(-9). If incoming
means at the varied core roots have norm at least 3/4, every 0<=t<=sourceRate
and 0<=beta<=s/4 leaves s/24 of the conditional kernel mass bound, with the
explicit center price 2t beta F(w). The unsourced center is
chosen before the source index, anchors, strength and physical bad mask.

A separate one-sided Haar comparison allows arbitrary signed marks and vanishing
bad cutoffs. Only the positive unmasked kernel needs a logarithmic modulus.
On a current Haar collar S and inner core D subset S, the entropy is
card(D)*(5/2+16log(2s)), for s>=1, before volume and history depth.
Its mark is the ratio of the core supremum norms of marked and unmarked
ACTUAL adjacent normalized kernels. This ratio is jointly continuous in the
old field and current exterior. The previous density remains in the same joint
integral, as does the declared completed reference partition on both sides.

The actual erased winding source, its exterior-dependent baseline, physical
bad cutoff and every finite Wilson prefix instantiate the comparison.
On annular incoming core means, the mark is bounded pointwise by
exp(sourceRate*beta*(2F(w)-F(erased exterior))). The center is supplied only
pointwise: no measurable selector is integrated, and no maximum is exchanged
with an old-field integral.

The jointly averaged mark, exceptional incoming fields, differentiated C4
normalizers and the full contact-minus-score-variance reserve remain unpaid.
The factor2 in the center price is not a certified recurrence for source rates.
No nonlinear RG gain, depth horizon or physical spatial decay follows here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelSourceComparison
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonKineticWinding WilsonKineticReference WilsonActionTaylor WilsonRegionalMinimum
open WilsonKernelConditionalCoercivity WilsonWindingHaarIncrement WilsonConditionalKinetic
open Mettapedia.ProbabilityTheory.LocalConvexity

lemma energy_at_zero (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiffAt ℝ ∞ (WilsonWindingHaarIncrement.energy n j U T) 0 := by
  have hR : 0<rotationRadius/4 := div_pos rotationRadius_pos (by norm_num)
  have hf : ContDiffOn ℝ ∞ (WilsonWindingHaarIncrement.energy n j U T) (Metric.ball 0 (rotationRadius/4)) :=
    energy_smooth n j U T
  exact (hf 0 (Metric.mem_ball_self hR)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))

def ray (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (t : ℝ) : ℝ :=
  WilsonWindingHaarIncrement.energy n j U T (t • A)

lemma ray_shift (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (s t : ℝ) :
    ray n j U T A (s+t)=ray n j (field n U (t • A)) T A s := by
  simp only [ray,WilsonWindingHaarIncrement.energy,field_smul_add]

lemma ray_smooth (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    ContDiff ℝ 2 (ray n j U T A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hc : ContDiffAt ℝ 2 (fun r : ℝ=>(r-t) • A) t :=
    ((contDiff_id.sub contDiff_const).smul contDiff_const).contDiffAt
  have hf : ContDiffAt ℝ 2 (WilsonWindingHaarIncrement.energy n j (field n U (t • A)) T)
      ((fun r : ℝ=>(r-t) • A) t) := by
    simpa only [sub_self,zero_smul] using (energy_at_zero n j (field n U (t • A)) T).of_le (by simp)
  have he : ray n j U T A=(fun r : ℝ=>WilsonWindingHaarIncrement.energy n j (field n U (t • A)) T ((r-t) • A)) := by
    funext r
    have h := ray_shift n j U T A (r-t) t
    simpa only [sub_add_cancel,ray] using h
  rw [he]
  have hh := hf.comp t hc
  exact hh

lemma ray_response_zero (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (k : ℕ) :
    iteratedDeriv k (ray n j U T A) 0=
      iteratedFDeriv ℝ k (WilsonWindingHaarIncrement.energy n j U T) 0 (fun _ : Fin k=>A) := by
  let L : ℝ→L[ℝ] Tangent n := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  let B : Set (Tangent n) := Metric.ball 0 (rotationRadius/4)
  have hR : 0<rotationRadius/4 := div_pos rotationRadius_pos (by norm_num)
  have hf : ContDiffOn ℝ ∞ (WilsonWindingHaarIncrement.energy n j U T) B := energy_smooth n j U T
  have hB : IsOpen B := Metric.isOpen_ball
  have h0 : L 0∈B := by simpa only [map_zero] using Metric.mem_ball_self hR
  have hF : ContDiffAt ℝ ∞ (WilsonWindingHaarIncrement.energy n j U T) (L 0) := by
    simpa only [map_zero] using energy_at_zero n j U T
  have hc := hF.comp 0 L.contDiff.contDiffAt
  have h := L.iteratedFDerivWithin_comp_right hf hB.uniqueDiffOn
    (hB.preimage L.continuous).uniqueDiffOn h0 (show (k:ℕ∞ω)≤∞ by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hB.preimage L.continuous).uniqueDiffOn
      (hc.of_le (by simp)) h0,
    iteratedFDerivWithin_eq_iteratedFDeriv hB.uniqueDiffOn (hF.of_le (by simp)) h0] at h
  have he := congrArg (fun D=>(D (fun _ : Fin k=>(1:ℝ)))) h
  have hr : ray n j U T A=WilsonWindingHaarIncrement.energy n j U T ∘ L := rfl
  rw [hr,iteratedDeriv_eq_iteratedFDeriv]
  simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    one_smul,ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero] using he

lemma ray_second_bound (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (t : ℝ) :
    |iteratedDeriv 2 (ray n j U T A) t|≤
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  have hs := congrFun (iteratedDeriv_comp_add_const (f:=ray n j U T A) (n:=2) (s:=t)) 0
  have he : (fun s : ℝ=>ray n j U T A (s+t))=ray n j (field n U (t • A)) T A := by
    funext s
    exact ray_shift n j U T A s t
  rw [he,zero_add,ray_response_zero] at hs
  rw [←hs]
  have hv : (fun _ : Fin 2=>A)=![A,A] := by ext i;fin_cases i <;> rfl
  rw [hv]
  exact energy_hessian_bound n j (field n U (t • A)) T A


lemma nonnegative_midpoint_bound {f : ℝ→ℝ} (hf : ContDiff ℝ 2 f)
    (hn : 0≤f (-1)) (K : ℝ) (hsecond : ∀t,iteratedDeriv 2 f t≤K) :
    f 1≤2*f 0+K := by
  let g := fun t : ℝ=>(K/2)*t^2-f t
  have hg : ContDiff ℝ 2 g := (contDiff_const.mul (contDiff_id.pow 2)).sub hf
  have hder : deriv g=fun t : ℝ=>K*t-deriv f t := by
    funext t
    have h := (((hasDerivAt_id t).pow 2).const_mul (K/2)).sub
      ((hf.differentiable (by norm_num) t).hasDerivAt)
    change HasDerivAt g _ t at h
    rw [h.deriv]
    simp only [id_eq]
    ring
  have hconv : ConvexOn ℝ Set.univ g := by
    apply convexOn_univ_of_deriv2_nonneg (hg.differentiable (by norm_num)) hg.differentiable_deriv_two
    intro t
    change 0≤deriv (deriv g) t
    rw [hder]
    have h : HasDerivAt (fun r : ℝ=>K*r-deriv f r) (K-deriv (deriv f) t) t := by
      convert! ((hasDerivAt_id t).const_mul K).sub
        (hf.differentiable_deriv_two t).hasDerivAt using 1
      ring
    rw [h.deriv]
    have ht := hsecond t
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at ht
    linarith only [ht]
  have hm := hconv.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (1:ℝ))
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have hz : (1/2:ℝ)*(-1)+(1/2:ℝ)*1=0 := by ring
  change g ((1/2:ℝ)*(-1)+(1/2:ℝ)*1)≤(1/2:ℝ)*g (-1)+(1/2:ℝ)*g 1 at hm
  rw [hz] at hm
  dsimp only [g] at hm
  norm_num at hm
  linarith only [hm,hn]

lemma energy_nonneg (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) : 0 ≤ integerEnergy j T U := by
  unfold integerEnergy
  apply sum_nonneg
  intro p _
  exact (mul_nonneg wilsonReserve_pos.le (potential_bounds _).1).trans (integerEnergyTerm_lower j U p)

/-- A complete winding source comparison, with no regularity assumption on the center. -/
lemma energy_le_twice (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    integerEnergy j T (field n U A)≤2*integerEnergy j T U+
      WilsonConditionalReference.referenceHessianBudget*mass A := by
  have hn : 0≤ray n j U T A (-1) := energy_nonneg n j _ T
  have h := nonnegative_midpoint_bound (ray_smooth n j U T A) hn
    (WilsonConditionalReference.referenceHessianBudget*mass A)
    (fun t=>(le_abs_self _).trans (ray_second_bound n j U T A t))
  simpa only [ray,WilsonWindingHaarIncrement.energy,one_smul,zero_smul,field_zero] using h


lemma energy_rooted_le_twice (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u w : RootConfig n) :
    integerEnergy j T (rootedSection n V u)≤2*integerEnergy j T (rootedSection n V w)+
      8*WilsonConditionalReference.referenceHessianBudget*(∑i,potential (u i*(w i)⁻¹)) := by
  let v : RootConfig n := fun i=>u i*(w i)⁻¹
  obtain ⟨A,hAz,hπ,he⟩ := exists_root_log n univ v
    (fun i hi=>False.elim (hi (Finset.mem_univ i)))
  have hfield : field n (rootedSection n V w) A=rootedSection n V u := by
    rw [field_eq_rootedSection]
    congr 1
    funext i
    simp only [rotateRoot,he,v,mul_assoc,inv_mul_cancel,mul_one]
  have hnorm (i : RootIndex n) : ‖A i‖≤2*chordDistance (u i) (w i) := by
    have hq := norm_quaternion_sub_one_sq (expChart (A i))
    have hdist : ‖quaternion (expChart (A i))-1‖=chordDistance (u i) (w i) := by
      have hh := chordDistance_mul_right (expChart (A i)) 1 (w i)
      simpa only [he,v,mul_assoc,inv_mul_cancel,mul_one,one_mul,chordDistance,quaternion_one] using hh.symm
    rw [hdist] at hq
    have hlow := SU2HaarLaplace.potential_expChart_lower (hπ i)
    have hh := mul_le_mul_of_nonneg_left hlow (sq_nonneg Real.pi)
    have heq : Real.pi^2*(2/Real.pi^2*‖A i‖^2)=2*‖A i‖^2 := by field_simp
    rw [heq] at hh
    have hπsq : Real.pi^2≤16 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
    have hψ : 0≤potential (expChart (A i)) := (potential_bounds _).1
    have hd : 0≤chordDistance (u i) (w i) := norm_nonneg _
    nlinarith only [hh,hq,mul_le_mul_of_nonneg_right hπsq hψ,norm_nonneg (A i),hd]
  have hm : mass A≤8*(∑i,potential (u i*(w i)⁻¹)) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hd : chordDistance (u i) (w i)^2=2*potential (u i*(w i)⁻¹) := by
      dsimp only [chordDistance]
      rw [←norm_relative_chord]
      exact norm_quaternion_sub_one_sq _
    nlinarith only [hnorm i,hd,norm_nonneg (A i),norm_nonneg (quaternion (u i)-quaternion (w i))]
  have h := energy_le_twice n j (rootedSection n V w) T A
  rw [hfield] at h
  have hh := mul_le_mul_of_nonneg_left hm WilsonConditionalReference.referenceHessianBudget_pos.le
  nlinarith only [h,hh]

lemma frozen_tilt_mass_debit {s β t : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (_ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate) :
    8*t*β*WilsonConditionalReference.referenceHessianBudget≤s/24 := by
  have h := (mul_le_mul_of_nonneg_right htmax
    WilsonConditionalReference.referenceHessianBudget_pos.le).trans
    WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
  have hb := mul_le_mul_of_nonneg_right h hβ
  nlinarith only [hb,hβ,hs]

/-- The center is chosen before all source parameters and complete winding rows. -/
theorem exists_twoKernel_source_growth {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (hX : ∀i∈D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉D,w i=ξ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β t : ℝ),
      0≤β→4*β≤s→0≤t→t≤WilsonKineticResponse.sourceRate→
      ∀u : RootConfig n,(∀i∉D,u i=ξ i)→
        Real.log (twoKernel n s X V u)+t*β*integerEnergy j T (rootedSection n V u)≤
        Real.log (twoKernel n s X V w)+2*t*β*integerEnergy j T (rootedSection n V w)-
          (s/24)*(∑i∈D,potential (u i*(w i)⁻¹)) := by
  obtain ⟨w,hw,hgrow⟩ := exists_twoKernel_fiber_growth hs n X V D ξ hX
  refine ⟨w,hw,fun j T β t hβ hsβ ht htmax u hu=>?_⟩
  have h := hgrow u hu
  have he := energy_rooted_le_twice n j V T u w
  have hm : (∑i,potential (u i*(w i)⁻¹))=∑i∈D,potential (u i*(w i)⁻¹) := by
    symm
    apply sum_subset (subset_univ D)
    intro i _ hi
    rw [hu i hi,hw i hi,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one]
  rw [hm] at he
  have hE := mul_le_mul_of_nonneg_left he (mul_nonneg ht hβ)
  have hd := mul_le_mul_of_nonneg_right (frozen_tilt_mass_debit hβ hsβ ht htmax)
    (sum_nonneg (fun i _=>(potential_bounds _).1) : (0:ℝ)≤∑i∈D,potential (u i*(w i)⁻¹))
  nlinarith only [h,hE,hd]


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonRegionalMinimum WilsonBlockElimination WilsonKernelConditionalCoercivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def update (n : ℕ) (D : Finset ι) :
    C(((Field (doubleIndex (doubleIndex n))×(ι→SU2))×(D→SU2)),
      Field (doubleIndex (doubleIndex n))×(ι→SU2)) :=
  ⟨fun p=>(p.1.1,Function.updateFinset p.1.2 D p.2),by
    apply Continuous.prodMk (continuous_fst.comp continuous_fst)
    apply continuous_pi
    intro i
    by_cases hi : i∈D
    · simpa only [Function.updateFinset,dite_eq_left hi,Function.comp_def] using
        (continuous_apply (⟨i,hi⟩ : D)).comp continuous_snd
    · simpa only [Function.updateFinset,dite_eq_right hi,Function.comp_def] using
        (continuous_apply i).comp (continuous_snd.comp continuous_fst)⟩

def coreFiber (n : ℕ) (D : Finset ι)
    (F : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) :
    C(Field (doubleIndex (doubleIndex n))×(ι→SU2),C(D→SU2,ℝ)) :=
  (F.comp (update n D)).curry

def corePeak (n : ℕ) (D : Finset ι)
    (F : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) :
    C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ) :=
  ⟨fun p=>‖coreFiber n D F p‖,continuous_norm.comp (coreFiber n D F).continuous⟩

omit [Fintype ι] in
lemma corePeak_pos (n : ℕ) (D : Finset ι)
    (F : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ))
    (hF : ∀p,0<F p) (X : Field (doubleIndex (doubleIndex n))) (ξ : ι→SU2) :
    0<corePeak n D F (X,ξ) :=
  WilsonSourceCoreEntropy.peak_pos D (F.curry X) (fun u=>hF (X,u)) ξ

def coreRatio (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p) :
    C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ) :=
  ⟨fun p=>corePeak n D G p/corePeak n D F p,
    (corePeak n D G).continuous.div (corePeak n D F).continuous
      (fun p=>(corePeak_pos n D F hF p.1 p.2).ne')⟩

omit [Fintype ι] in
lemma coreRatio_nonneg (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    (X : Field (doubleIndex (doubleIndex n))) (ξ : ι→SU2) :
    0≤coreRatio n D F G hF (X,ξ) := by
  change 0≤‖coreFiber n D G (X,ξ)‖/corePeak n D F (X,ξ)
  exact div_nonneg (norm_nonneg _) (corePeak_pos n D F hF X ξ).le

lemma coreRatio_local (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    (X : Field (doubleIndex (doubleIndex n))) :
    WilsonLocalResponse.DependsOn Dᶜ (fun ξ=>coreRatio n D F G hF (X,ξ)) := by
  intro ξ ζ hξ
  exact congrArg₂ (·/·) (WilsonSourceCoreEntropy.peak_local D (G.curry X) ξ ζ hξ)
    (WilsonSourceCoreEntropy.peak_local D (F.curry X) ξ ζ hξ)

lemma conditional_core_upper (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    {c : ℝ} (hc : 1≤c)
    (hmod : ∀X u v,|Real.log (F (X,u))-Real.log (F (X,v))|≤c*(∑i,chordDistance (u i) (v i)))
    (X : Field (doubleIndex (doubleIndex n))) (ξ : ι→SU2) :
    (∫u : D→SU2,|coreFiber n D G (X,ξ) u|)≤
      Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (∫u : D→SU2,coreFiber n D F (X,ξ) u)*coreRatio n D F G hF (X,ξ) := by
  obtain ⟨w,hw,hp⟩ := WilsonSourceCoreEntropy.exists_peak D (F.curry X) (fun u=>hF (X,u)) ξ
  have hm (u v : D→SU2) :
      |Real.log (coreFiber n D F (X,ξ) u)-Real.log (coreFiber n D F (X,ξ) v)|≤
        c*(∑i,chordDistance (u i) (v i)) := by
    have h := hmod X (Function.updateFinset ξ D u) (Function.updateFinset ξ D v)
    have hs : (∑i,chordDistance (Function.updateFinset ξ D u i) (Function.updateFinset ξ D v i))=
        ∑i : D,chordDistance (u i) (v i) := by
      let f:=fun i=>chordDistance (Function.updateFinset ξ D u i) (Function.updateFinset ξ D v i)
      have ho (i : ι) (_ : i∈(univ : Finset ι)) (hi : i∉D) : f i=0 := by
        simp only [f,Function.updateFinset,dite_eq_right hi,chordDistance,sub_self,norm_zero]
      change (∑i,f i)=_
      rw [←sum_subset (subset_univ D) ho,←sum_coe_sort D f]
      apply sum_congr rfl
      intro i _
      simp only [f,Function.updateFinset,dite_eq_left i.property]
    simpa only [coreFiber,update,ContinuousMap.curry_apply,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,hs] using h
  have hf : ∀u,0<coreFiber n D F (X,ξ) u := fun u=>hF _
  have hb := (haar_log_partition_bounds (coreFiber n D F (X,ξ)) hf hc hm w hw).1
  have hv : coreFiber n D F (X,ξ) w=corePeak n D F (X,ξ) := hp.symm
  rw [hv,Fintype.card_coe] at hb
  have hFi := partition_pos volume (coreFiber n D F (X,ξ)) hf
  have hh := Real.exp_le_exp.mpr hb
  rw [Real.exp_sub,Real.exp_log (corePeak_pos n D F hF X ξ),Real.exp_log hFi] at hh
  have hbase : corePeak n D F (X,ξ)≤
      Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*(∫u : D→SU2,coreFiber n D F (X,ξ) u) := by
    exact (div_le_iff₀ (Real.exp_pos _)).mp hh |>.trans_eq (mul_comm _ _)
  have hG : (∫u : D→SU2,|coreFiber n D G (X,ξ) u|)≤corePeak n D G (X,ξ) := by
    have hi := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (coreFiber n D G (X,ξ)).continuous.abs)
      (integrable_const (corePeak n D G (X,ξ)))
      (fun u=>by
        have h := ContinuousMap.norm_coe_le_norm (coreFiber n D G (X,ξ)) u
        rw [Real.norm_eq_abs] at h
        convert! h using 1)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hi
  have hr := mul_le_mul_of_nonneg_right hbase (coreRatio_nonneg n D F G hF X ξ)
  have he : corePeak n D F (X,ξ)*coreRatio n D F G hF (X,ξ)=corePeak n D G (X,ξ) := by
    exact mul_div_cancel₀ _ (corePeak_pos n D F hF X ξ).ne'
  rw [he] at hr
  exact hG.trans hr


lemma fixed_old_field_upper (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    {c : ℝ} (hc : 1≤c)
    (hmod : ∀X u v,|Real.log (F (X,u))-Real.log (F (X,v))|≤c*(∑i,chordDistance (u i) (v i)))
    (X : Field (doubleIndex (doubleIndex n))) :
    (∫u : ι→SU2,|G (X,u)|)≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
      (∫u : ι→SU2,F (X,u)*coreRatio n D F G hF (X,u)) := by
  let R : C(ι→SU2,ℝ) := (coreRatio n D F G hF).curry X
  let g : C(ι→SU2,ℝ) := ⟨fun u=>|G (X,u)|,(G.curry X).continuous.abs⟩
  let f := F.curry X
  have hlocal := WilsonPinnedIntegral.average_mul_of_local (volume : Measure SU2) Dᶜ f R
    (coreRatio_local n D F G hF X)
  have hfr := WilsonPinnedIntegral.integral_average (volume : Measure SU2) Dᶜ (f*R)
  rw [hlocal] at hfr
  have hg := WilsonPinnedIntegral.integral_average (volume : Measure SU2) Dᶜ g
  have hfiberF (ξ : ι→SU2) : WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ f ξ=
      ∫u : D→SU2,coreFiber n D F (X,ξ) u :=
    WilsonPinnedIntegral.integral_pin_compl _ D ξ f
  have hfiberG (ξ : ι→SU2) : WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ g ξ=
      ∫u : D→SU2,|coreFiber n D G (X,ξ) u| :=
    WilsonPinnedIntegral.integral_pin_compl _ D ξ g
  have hpoint (ξ : ι→SU2) : WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ g ξ≤
      Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ f ξ*R ξ) := by
    rw [hfiberF,hfiberG]
    exact (conditional_core_upper n D F G hF hc hmod X ξ).trans_eq (by dsimp only [R,ContinuousMap.curry_apply];ring)
  have hi := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ g).continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (by change Continuous (fun ξ=>Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ f ξ*R ξ));fun_prop)) hpoint
  have hfr' : (∫ξ : ι→SU2,WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ f ξ*R ξ)=
      ∫ξ : ι→SU2,f ξ*R ξ := by
    rw [volume_pi]
    simpa only [ContinuousMap.mul_apply] using hfr
  have hg' : (∫ξ : ι→SU2,WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ g ξ)=
      ∫ξ : ι→SU2,|G (X,ξ)| := hg
  rw [integral_const_mul,hfr',hg'] at hi
  exact hi


/-- The older density and the current exterior marginal remain in one joint integral. -/
theorem joint_core_upper (n : ℕ) (D : Finset ι)
    (F G : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ)) (hF : ∀p,0<F p)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0≤A X)
    {c : ℝ} (hc : 1≤c)
    (hmod : ∀X u v,|Real.log (F (X,u))-Real.log (F (X,v))|≤c*(∑i,chordDistance (u i) (v i))) :
    (∫X : Field (doubleIndex (doubleIndex n)),A X*(∫u : ι→SU2,|G (X,u)|))≤
      Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (∫X : Field (doubleIndex (doubleIndex n)),A X*
          (∫u : ι→SU2,F (X,u)*coreRatio n D F G hF (X,u))) := by
  let g : C(Field (doubleIndex (doubleIndex n))×(ι→SU2),ℝ) :=
    ⟨fun p=>|G p|,G.continuous.abs⟩
  let f : C(Field (doubleIndex (doubleIndex n)),ℝ) := A*marginal (volume : Measure (ι→SU2))
    (F*coreRatio n D F G hF)
  let q : C(Field (doubleIndex (doubleIndex n)),ℝ) := A*marginal (volume : Measure (ι→SU2)) g
  have hp (X : Field (doubleIndex (doubleIndex n))) :
      q X≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*f X := by
    have h := mul_le_mul_of_nonneg_left (fixed_old_field_upper n D F G hF hc hmod X) (hA X)
    change A X*(∫u : ι→SU2,|G (X,u)|)≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
      (A X*(∫u : ι→SU2,F (X,u)*coreRatio n D F G hF (X,u)))
    nlinarith only [h]
  have hi := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume q.continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (continuous_const.mul f.continuous)) hp
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  exact hi


/-- The literal pair of normalized kernels on an arbitrary current Haar collar. -/
def regionalKernel (n : ℕ) (s : ℝ) (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    C(Field (doubleIndex (doubleIndex n))×(S→SU2),ℝ) :=
  ⟨fun p=>twoKernel n s p.1 V (Function.updateFinset ξ S p.2),by
    have hu : Continuous (fun p : Field (doubleIndex (doubleIndex n))×(S→SU2)=>
        Function.updateFinset ξ S p.2) :=
      (WilsonPinnedIntegral.continuous_updateFinset ξ S).comp continuous_snd
    change Continuous (fun p : Field (doubleIndex (doubleIndex n))×(S→SU2)=>
      SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V (Function.updateFinset ξ S p.2),p.1)*
        SU2WilsonAveragedBlock.density n s (V,rootedSection n V (Function.updateFinset ξ S p.2)))
    fun_prop⟩

lemma regionalKernel_pos (n : ℕ) (s : ℝ) (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n)
    (p : Field (doubleIndex (doubleIndex n))×(S→SU2)) : 0<regionalKernel n s V S ξ p :=
  twoKernel_pos n s p.1 V _

def markedKernel (n : ℕ) (s : ℝ) (V : Field n) (S : Finset (RootIndex n))
    (ξ : RootConfig n) (H : C(S→SU2,ℝ)) :
    C(Field (doubleIndex (doubleIndex n))×(S→SU2),ℝ) :=
  ⟨fun p=>H p.2*regionalKernel n s V S ξ p,by fun_prop⟩

lemma twoKernel_modulus (n : ℕ) {s : ℝ} (hs : 0≤s)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (u v : RootConfig n) :
    |Real.log (twoKernel n s X V u)-Real.log (twoKernel n s X V v)|≤
      (2*s)*(∑i,chordDistance (u i) (v i)) := by
  have h0 := kernel_output_modulus (doubleIndex n) hs X (rootedSection n V u) (rootedSection n V v)
  rw [rooted_chord_sum] at h0
  have h1 := kernel_input_modulus n hs V u v
  have he : Real.log (twoKernel n s X V u)-Real.log (twoKernel n s X V v)=
      (Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X))-
        Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V v,X)))+
      (Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
        Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V v))) := by
    change Real.log (_*_)-Real.log (_*_)=_
    rw [Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne',
      Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne']
    ring
  rw [he]
  have ha := abs_add_le
    (Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X))-
      Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V v,X)))
    (Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
      Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V v)))
  have hm : 0≤∑i,chordDistance (u i) (v i) := sum_nonneg (fun _ _=>norm_nonneg _)
  nlinarith only [ha,h0,h1,hs,hm]

lemma regionalKernel_modulus (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n)
    (X : Field (doubleIndex (doubleIndex n))) (u v : S→SU2) :
    |Real.log (regionalKernel n s V S ξ (X,u))-Real.log (regionalKernel n s V S ξ (X,v))|≤
      (2*s)*(∑i,chordDistance (u i) (v i)) := by
  have h := twoKernel_modulus n hs X V (Function.updateFinset ξ S u) (Function.updateFinset ξ S v)
  rw [selected_chord_sum] at h
  exact h

lemma generated_mark_integral (n : ℕ) (s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0<A X)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (H : C(S→SU2,ℝ)) :
    (∫X : Field (doubleIndex (doubleIndex n)),A X*(∫u : S→SU2,|markedKernel n s V S ξ H (X,u)|))=
      ∫u : S→SU2,|H u*currentWeight n s A V (Function.updateFinset ξ S u)| := by
  have hi : Integrable (fun p : Field (doubleIndex (doubleIndex n))×(S→SU2)=>
      A p.1*|markedKernel n s V S ξ H p|) (volume.prod volume) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  calc
    _=∫X : Field (doubleIndex (doubleIndex n)),∫u : S→SU2,A X*|markedKernel n s V S ξ H (X,u)| := by
      apply integral_congr_ae
      exact ae_of_all _ (fun X=>(integral_const_mul _ _).symm)
    _=∫u : S→SU2,∫X : Field (doubleIndex (doubleIndex n)),A X*|markedKernel n s V S ξ H (X,u)| :=
      integral_integral_swap hi
    _=∫u : S→SU2,|H u| *currentWeight n s A V (Function.updateFinset ξ S u) := by
      apply integral_congr_ae
      refine ae_of_all _ (fun u=>?_)
      change (∫X : Field (doubleIndex (doubleIndex n)),A X*|markedKernel n s V S ξ H (X,u)|)=
        |H u| *currentWeight n s A V (Function.updateFinset ξ S u)
      rw [currentWeight_eq_twoKernel_integral,←integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ (fun X=>?_)
      change A X*|H u*twoKernel n s X V (Function.updateFinset ξ S u)|=
        |H u| *(A X*twoKernel n s X V (Function.updateFinset ξ S u))
      rw [abs_mul,abs_of_pos (twoKernel_pos n s X V _)]
      ring
    _=_ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun u=>by
        change |H u| *currentWeight n s A V (Function.updateFinset ξ S u)=
          |H u*currentWeight n s A V (Function.updateFinset ξ S u)|
        rw [abs_mul,abs_of_pos (currentWeight_pos n s A hA V _)])

/-- A literal reference partition remains on both sides of the current activity bound. -/
theorem generated_activity_upper {s : ℝ} (hs : 1≤s) (n : ℕ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0<A X)
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S)
    (H : C(S→SU2,ℝ)) (Zref : ℝ) (hZref : 0<Zref) :
    (∫u : S→SU2,|H u*currentWeight n s A V (Function.updateFinset ξ S u)|)/Zref≤
      Real.exp ((D.card:ℝ)*(5/2+16*Real.log (2*s)))*
        ((∫X : Field (doubleIndex (doubleIndex n)),A X*
          (∫u : S→SU2,regionalKernel n s V S ξ (X,u)*
            coreRatio n D (regionalKernel n s V S ξ) (markedKernel n s V S ξ H)
              (regionalKernel_pos n s V S ξ) (X,u)))/Zref) := by
  have h := joint_core_upper n D (regionalKernel n s V S ξ) (markedKernel n s V S ξ H)
    (regionalKernel_pos n s V S ξ) A (fun X=>(hA X).le)
    (show 1≤2*s by linarith only [hs]) (regionalKernel_modulus n (by linarith only [hs]) V S ξ)
  rw [generated_mark_integral n s A hA V S ξ H] at h
  exact (div_le_div_of_nonneg_right h hZref.le).trans_eq (by ring)


/-- The complete erasure-centered source and physical bad cutoff, including their baseline. -/
def erasedBadInsertion (n j : ℕ) (β θ : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>Real.exp (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)*
    WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u,by fun_prop⟩

/-- Actual arbitrary-prefix activity, with the SAME declared completed reference partition. -/
theorem wilson_bad_source_upper {βStart : ℝ} (hβStart : 1≤βStart)
    (n j h : ℕ) (β θ : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B : Finset (Site 4 (doubleIndex n))) (V : Field n)
    (E : C(Field (doubleIndex n),ℝ)) (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) :
    (∫u : S→SU2,Real.exp (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)*
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
      currentWeight n (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u))/
        WilsonRegionalBoundaryPayment.boundaryPartition β (4*βStart) E V S ξ≤
    Real.exp ((D.card:ℝ)*(5/2+16*Real.log (8*βStart)))*
      ((∫X : Field (doubleIndex (doubleIndex n)),wilsonPrefix n h βStart X*
        (∫u : S→SU2,regionalKernel n (4*βStart) V S ξ (X,u)*
          coreRatio n D (regionalKernel n (4*βStart) V S ξ)
            (markedKernel n (4*βStart) V S ξ (erasedBadInsertion n j β θ T B V S ξ))
            (regionalKernel_pos n (4*βStart) V S ξ) (X,u)))/
        WilsonRegionalBoundaryPayment.boundaryPartition β (4*βStart) E V S ξ) := by
  have hA := wilsonPrefix_pos n h βStart
  have hr := generated_activity_upper (show 1≤4*βStart by linarith only [hβStart]) n
    (wilsonPrefix n h βStart) hA V S ξ D (erasedBadInsertion n j β θ T B V S ξ)
    (WilsonRegionalBoundaryPayment.boundaryPartition β (4*βStart) E V S ξ)
    (WilsonRegionalBoundaryPayment.boundaryPartition_pos β (4*βStart) E V S ξ)
  have he : (∫u : S→SU2,|erasedBadInsertion n j β θ T B V S ξ u*
      currentWeight n (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u)|)=
    ∫u : S→SU2,Real.exp (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)*
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
      currentWeight n (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u) := by
    apply integral_congr_ae
    refine ae_of_all _ (fun u=>?_)
    have hb : 0≤WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u :=
      (WilsonRegionalBoundaryPayment.badMask_bounds θ B _).1
    have hw := (currentWeight_pos n (4*βStart) (wilsonPrefix n h βStart) hA V (Function.updateFinset ξ S u)).le
    change |(Real.exp (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)*
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u)*
      currentWeight n (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u)|=_
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hb) hw)]
  rw [he] at hr
  have hc : 2*(4*βStart)=8*βStart := by ring
  simpa only [hc] using hr


/-- Physical current roots varied by a subtype-indexed collar core. -/
def physicalCore {n : ℕ} {S : Finset (RootIndex n)} (D : Finset S) : Finset (RootIndex n) :=
  D.image Subtype.val

lemma physicalCore_sub {n : ℕ} {S : Finset (RootIndex n)} (D : Finset S) : physicalCore D⊆S := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.property

lemma mem_physicalCore {n : ℕ} {S : Finset (RootIndex n)} (D : Finset S) (i : S) :
    i.val∈physicalCore D↔i∈D := by
  constructor
  · intro hi
    obtain ⟨k,hk,he⟩ := mem_image.mp hi
    have hki : k=i := Subtype.ext he
    simpa only [hki] using hk
  · intro hi
    exact mem_image.mpr ⟨i,hi,rfl⟩

lemma nested_update_agree {n : ℕ} (S : Finset (RootIndex n)) (D : Finset S)
    (ξ : RootConfig n) (ζ : S→SU2) (z : D→SU2) (i : RootIndex n) (hi : i∉physicalCore D) :
    Function.updateFinset ξ S (Function.updateFinset ζ D z) i=Function.updateFinset ξ S ζ i := by
  by_cases hiS : i∈S
  · have hiD : (⟨i,hiS⟩ : S)∉D := by simpa only [←mem_physicalCore] using hi
    simp only [Function.updateFinset,dite_eq_left hiS,dite_eq_right hiD]
  · simp only [Function.updateFinset,dite_eq_right hiS]

/-- No chosen center is integrated: the jointly continuous peak ratio remains the actual mark. -/
theorem exists_coreRatio_source_bound {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) (ζ : S→SU2)
    (hX : ∀i∈physicalCore D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉physicalCore D,w i=Function.updateFinset ξ S ζ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β b : ℝ) (H : C(S→SU2,ℝ)),
      0≤β→4*β≤s→
      (∀u : S→SU2,|H u|≤Real.exp (WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-b)))→
      coreRatio n D (regionalKernel n s V S ξ) (markedKernel n s V S ξ H)
        (regionalKernel_pos n s V S ξ) (X,ζ)≤
      Real.exp (WilsonKineticResponse.sourceRate*β*(2*integerEnergy j T (rootedSection n V w)-b)) := by
  obtain ⟨w,hw,hgrow⟩ := exists_twoKernel_source_growth hs n X V (physicalCore D)
    (Function.updateFinset ξ S ζ) hX
  refine ⟨w,hw,fun j T β b H hβ hsβ hH=>?_⟩
  let ws : S→SU2 := fun i=>w i
  have hws (i : S) (hi : i∉D) : ws i=ζ i := by
    have hp : i.val∉physicalCore D := by simpa only [mem_physicalCore] using hi
    rw [show ws i=w i from rfl,hw i hp]
    simp only [Function.updateFinset,dite_eq_left i.property]
  have hfull : Function.updateFinset ξ S ws=w := by
    funext i
    by_cases hi : i∈S
    · simp only [Function.updateFinset,dite_eq_left hi,ws]
    · have hp : i∉physicalCore D := fun h=>(hi ((physicalCore_sub D) h)).elim
      rw [hw i hp]
      simp only [Function.updateFinset,dite_eq_right hi]
  let z0 : D→SU2 := fun i=>ws i
  have hz0 : Function.updateFinset ζ D z0=ws := by
    funext i
    by_cases hi : i∈D
    · simp only [Function.updateFinset,dite_eq_left hi,z0]
    · simp only [Function.updateFinset,dite_eq_right hi,hws i hi]
  let M := Real.exp (WilsonKineticResponse.sourceRate*β*(2*integerEnergy j T (rootedSection n V w)-b))
  have hM : 0<M := Real.exp_pos _
  have hvalue : coreFiber n D (regionalKernel n s V S ξ) (X,ζ) z0=twoKernel n s X V w := by
    change twoKernel n s X V (Function.updateFinset ξ S (Function.updateFinset ζ D z0))=_
    rw [hz0,hfull]
  have hbase : twoKernel n s X V w≤corePeak n D (regionalKernel n s V S ξ) (X,ζ) := by
    have h := ContinuousMap.norm_coe_le_norm (coreFiber n D (regionalKernel n s V S ξ) (X,ζ)) z0
    rw [hvalue,Real.norm_eq_abs,abs_of_pos (twoKernel_pos n s X V w)] at h
    exact h
  have hpeak : corePeak n D (markedKernel n s V S ξ H) (X,ζ)≤M*twoKernel n s X V w := by
    change ‖coreFiber n D (markedKernel n s V S ξ H) (X,ζ)‖≤_
    apply (ContinuousMap.norm_le _ (mul_pos hM (twoKernel_pos n s X V w)).le).mpr
    intro z
    let u := Function.updateFinset ζ D z
    let v := Function.updateFinset ξ S u
    have hv : ∀i∉physicalCore D,v i=Function.updateFinset ξ S ζ i :=
      nested_update_agree S D ξ ζ z
    have hc := hgrow j T β WilsonKineticResponse.sourceRate hβ hsβ
      WilsonKineticResponse.sourceRate_pos.le le_rfl v hv
    have hm : 0≤(s/24)*(∑i∈physicalCore D,potential (v i*(w i)⁻¹)) :=
      mul_nonneg (by positivity) (sum_nonneg (fun _ _=>(potential_bounds _).1))
    have hl : Real.log (twoKernel n s X V v)+WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V v)-b)≤
      Real.log (twoKernel n s X V w)+WilsonKineticResponse.sourceRate*β*
        (2*integerEnergy j T (rootedSection n V w)-b) := by nlinarith only [hc,hm]
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_add,Real.exp_add,Real.exp_log (twoKernel_pos n s X V v),
      Real.exp_log (twoKernel_pos n s X V w)] at he
    have hh := mul_le_mul_of_nonneg_right (hH u) (twoKernel_pos n s X V v).le
    change ‖H u*twoKernel n s X V v‖≤M*twoKernel n s X V w
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (twoKernel_pos n s X V v)]
    dsimp only [M]
    nlinarith only [hh,he]
  change corePeak n D (markedKernel n s V S ξ H) (X,ζ)/corePeak n D (regionalKernel n s V S ξ) (X,ζ)≤M
  apply (div_le_iff₀ (corePeak_pos n D (regionalKernel n s V S ξ)
    (regionalKernel_pos n s V S ξ) X ζ)).mpr
  exact hpeak.trans (mul_le_mul_of_nonneg_left hbase hM.le)


lemma physicalCore_card {n : ℕ} {S : Finset (RootIndex n)} (D : Finset S) :
    (physicalCore D).card=D.card := card_image_of_injective _ Subtype.val_injective

lemma erasedBadInsertion_source_upper (n j : ℕ) (β θ : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    |erasedBadInsertion n j β θ T B V S ξ u|≤
      Real.exp (WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V (WilsonRegionalSourceErasure.erase S ξ)))) := by
  have hb : 0≤WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u ∧
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u≤1 :=
    WilsonRegionalBoundaryPayment.badMask_bounds θ B (rootedSection n V (Function.updateFinset ξ S u))
  change |Real.exp (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)*
    WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u|≤_
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg hb.1]
  have h := mul_le_mul_of_nonneg_left hb.2
    (Real.exp_pos (WilsonRegionalSourceErasure.sourceExponent β j T V S ξ u)).le
  simp only [mul_one] at h
  convert! h using 1

/-- The actual erased source, actual physical mask and frozen width discharge the mark premise. -/
theorem wilson_bad_coreRatio_bound {βStart : ℝ} (hβStart : 0<βStart) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset S) (ζ : S→SU2)
    (hX : ∀i∈physicalCore D,(3/4:ℝ)≤‖SU2WilsonAveragedPaths.mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉physicalCore D,w i=Function.updateFinset ξ S ζ i) ∧
      ∀(j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (β θ : ℝ)
        (B : Finset (Site 4 (doubleIndex n))),0≤β→β≤βStart→
      coreRatio n D (regionalKernel n (4*βStart) V S ξ)
        (markedKernel n (4*βStart) V S ξ (erasedBadInsertion n j β θ T B V S ξ))
        (regionalKernel_pos n (4*βStart) V S ξ) (X,ζ)≤
      Real.exp (WilsonKineticResponse.sourceRate*β*
        (2*integerEnergy j T (rootedSection n V w)-
          integerEnergy j T (rootedSection n V (WilsonRegionalSourceErasure.erase S ξ)))) := by
  obtain ⟨w,hw,hR⟩ := exists_coreRatio_source_bound (show 0<4*βStart by positivity) n X V S ξ D ζ hX
  refine ⟨w,hw,fun j T β θ B hβ hβmax=>?_⟩
  exact hR j T β (integerEnergy j T (rootedSection n V (WilsonRegionalSourceErasure.erase S ξ)))
    (erasedBadInsertion n j β θ T B V S ξ) hβ
    (by linarith only [hβmax]) (erasedBadInsertion_source_upper n j β θ T B V S ξ)

end Mettapedia.QuantumTheory.YangMills.WilsonKernelSourceComparison
