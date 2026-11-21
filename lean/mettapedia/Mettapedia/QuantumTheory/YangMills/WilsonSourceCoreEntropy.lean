/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum

/-!
# Source-core entropy under the actual generated law

Integrate a declared core first, while retaining all other current variables in
their actual unsourced marginal. The rough Haar entropy then counts the core,
rather than a larger collar. The exact ratio of the two core peak densities
remains inside the exterior expectation. Its logarithm is the source-induced
group-cost minimum shift on that fiber. No chart minimum, Gaussian law or
separately bounded generated correction is substituted for it.

The exterior minimum-shift expectation remains an analytic obligation. This
comparison alone does not pay a fluctuating collar, control differentiated
bad interfaces, prove a signed marginal reserve or establish an RG step.
The peak ratio is continuous; no differentiability or uniqueness of its
maximizers is asserted. Taking an empty core moves the entire source moment
into that exterior mark. In particular, the result does not identify the
support of a winding source with a bounded number of roots per plaquette.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonSourceCoreEntropy
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonRegionalMinimum
open WilsonBlockElimination

variable {ι : Type*} [DecidableEq ι]

private def update (D : Finset ι) : C((ι→SU2)×(D→SU2),ι→SU2) :=
  ⟨fun p=>Function.updateFinset p.1 D p.2,by
    apply continuous_pi
    intro i
    by_cases hi : i∈D
    · simpa only [Function.updateFinset,dite_eq_left hi,Function.comp_def] using
        (continuous_apply (⟨i,hi⟩ : D)).comp continuous_snd
    · simpa only [Function.updateFinset,dite_eq_right hi,Function.comp_def] using
        (continuous_apply i).comp continuous_fst⟩

/-- The actual core density, with its exterior left explicit. -/
def fiber (D : Finset ι) (F : C(ι→SU2,ℝ)) : C(ι→SU2,C(D→SU2,ℝ)) :=
  (F.comp (update D)).curry

@[simp] lemma fiber_apply (D : Finset ι) (F : C(ι→SU2,ℝ))
    (ξ : ι→SU2) (u : D→SU2) :
    fiber D F ξ u=F (Function.updateFinset ξ D u) := rfl

/-- The maximum positive core density, expressed without a choice of maximizer. -/
def peak (D : Finset ι) (F : C(ι→SU2,ℝ)) : C(ι→SU2,ℝ) :=
  ⟨fun ξ=>‖fiber D F ξ‖,continuous_norm.comp (fiber D F).continuous⟩

lemma exists_peak (D : Finset ι) (F : C(ι→SU2,ℝ)) (hF : ∀u,0<F u)
    (ξ : ι→SU2) :
    ∃w : D→SU2,(∀u,fiber D F ξ u≤fiber D F ξ w) ∧
      peak D F ξ=fiber D F ξ w := by
  obtain ⟨w,_,hw⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (fiber D F ξ).continuous.continuousOn
  have hm : ∀u,fiber D F ξ u≤fiber D F ξ w:=fun u=>hw (Set.mem_univ u)
  refine ⟨w,hm,?_⟩
  change ‖fiber D F ξ‖=fiber D F ξ w
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (hF _).le).mpr (fun u=>by
      rw [Real.norm_eq_abs,abs_of_pos (show 0<fiber D F ξ u from hF _)]
      exact hm u)
  · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (fiber D F ξ) w)

lemma peak_pos (D : Finset ι) (F : C(ι→SU2,ℝ)) (hF : ∀u,0<F u)
    (ξ : ι→SU2) : 0<peak D F ξ := by
  obtain ⟨w,_,hw⟩:=exists_peak D F hF ξ
  rw [hw]
  exact hF _

variable [Fintype ι]

lemma peak_local (D : Finset ι) (F : C(ι→SU2,ℝ)) :
    WilsonLocalResponse.DependsOn Dᶜ (peak D F) := by
  intro ξ ξ' hξ
  change ‖fiber D F ξ‖=‖fiber D F ξ'‖
  congr 1
  ext u
  simp only [fiber_apply]
  congr 1
  funext i
  by_cases hi : i∈D
  · simp [Function.updateFinset,hi]
  · simpa only [Function.updateFinset,dite_eq_right hi] using hξ i (by simp [hi])

/-- The exponential of the exact core minimum shift, kept as an exterior mark. -/
def peakRatio (D : Finset ι) (F G : C(ι→SU2,ℝ)) (hF : ∀u,0<F u) :
    C(ι→SU2,ℝ) :=
  ⟨fun ξ=>peak D G ξ/peak D F ξ,
    (peak D G).continuous.div (peak D F).continuous (fun ξ=>(peak_pos D F hF ξ).ne')⟩

omit [Fintype ι] in
@[simp] lemma peakRatio_apply (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (ξ : ι→SU2) :
    peakRatio D F G hF ξ=peak D G ξ/peak D F ξ := rfl

omit [Fintype ι] in
lemma peakRatio_pos (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) (ξ : ι→SU2) :
    0<peakRatio D F G hF ξ := div_pos (peak_pos D G hG ξ) (peak_pos D F hF ξ)

lemma peakRatio_local (D : Finset ι) (F G : C(ι→SU2,ℝ)) (hF : ∀u,0<F u) :
    WilsonLocalResponse.DependsOn Dᶜ (peakRatio D F G hF) := by
  intro ξ ξ' hξ
  exact congrArg₂ (·/·) (peak_local D G ξ ξ' hξ) (peak_local D F ξ ξ' hξ)

private def coreIntegral (D : Finset ι) (F : C(ι→SU2,ℝ)) : C(ι→SU2,ℝ) :=
  WilsonPinnedIntegral.average (volume : Measure SU2) Dᶜ F

private lemma coreIntegral_eq (D : Finset ι) (F : C(ι→SU2,ℝ)) (ξ : ι→SU2) :
    coreIntegral D F ξ=∫u : D→SU2,fiber D F ξ u :=
  WilsonPinnedIntegral.integral_pin_compl _ D ξ F

private lemma coreIntegral_pos (D : Finset ι) (F : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (ξ : ι→SU2) : 0<coreIntegral D F ξ :=
  WilsonPinnedIntegral.average_pos _ Dᶜ F hF ξ

private lemma core_integral_bounds (D : Finset ι) (F : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) {c : ℝ} (hc : 1≤c)
    (hmod : ∀ξ u v,|Real.log (fiber D F ξ u)-Real.log (fiber D F ξ v)|≤
      c*(∑i,chordDistance (u i) (v i))) (ξ : ι→SU2) :
    peak D F ξ*Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))≤coreIntegral D F ξ ∧
      coreIntegral D F ξ≤peak D F ξ := by
  obtain ⟨w,hw,hpeak⟩:=exists_peak D F hF ξ
  have hb:=haar_log_partition_bounds (fiber D F ξ) (fun u=>hF _) hc (hmod ξ) w hw
  have hp:=coreIntegral_pos D F hF ξ
  rw [←coreIntegral_eq,←hpeak] at hb
  constructor
  · have he:=Real.exp_le_exp.mpr hb.1
    simpa only [Real.exp_sub,Real.exp_log (peak_pos D F hF ξ),Real.exp_log hp,
      Real.exp_neg,Fintype.card_coe,div_eq_mul_inv,neg_mul] using he
  · have he:=Real.exp_le_exp.mpr hb.2
    simpa only [Real.exp_log hp,Real.exp_log (peak_pos D F hF ξ)] using he

private lemma fiber_modulus (D : Finset ι) (F : C(ι→SU2,ℝ)) (c : ℝ)
    (hmod : ∀u v,|Real.log (F u)-Real.log (F v)|≤c*(∑i,chordDistance (u i) (v i)))
    (ξ : ι→SU2) (u v : D→SU2) :
    |Real.log (fiber D F ξ u)-Real.log (fiber D F ξ v)|≤
      c*(∑i,chordDistance (u i) (v i)) := by
  have h:=hmod (Function.updateFinset ξ D u) (Function.updateFinset ξ D v)
  have he : (∑i,chordDistance (Function.updateFinset ξ D u i)
      (Function.updateFinset ξ D v i))=∑i : D,chordDistance (u i) (v i) := by
    let f:=fun i=>chordDistance (Function.updateFinset ξ D u i) (Function.updateFinset ξ D v i)
    have ho (i : ι) (_ : i∈(univ : Finset ι)) (hi : i∉D) : f i=0 := by
      simp [f,Function.updateFinset,hi,chordDistance]
    change (∑i,f i)=_
    rw [←sum_subset (subset_univ D) ho,←sum_coe_sort D f]
    apply sum_congr rfl
    intro i _
    simp [f,Function.updateFinset,i.property]
  simpa only [fiber_apply,he] using h

private lemma core_comparison (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) {c : ℝ} (hc : 1≤c)
    (hmodF : ∀u v,|Real.log (F u)-Real.log (F v)|≤c*(∑i,chordDistance (u i) (v i)))
    (hmodG : ∀u v,|Real.log (G u)-Real.log (G v)|≤c*(∑i,chordDistance (u i) (v i)))
    (ξ : ι→SU2) :
    Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
        (coreIntegral D F ξ*peakRatio D F G hF ξ)≤coreIntegral D G ξ ∧
      coreIntegral D G ξ≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (coreIntegral D F ξ*peakRatio D F G hF ξ) := by
  have hf:=core_integral_bounds D F hF hc (fiber_modulus D F c hmodF) ξ
  have hg:=core_integral_bounds D G hG hc (fiber_modulus D G c hmodG) ξ
  have hr:=peakRatio_pos D F G hF hG ξ
  have he : peak D F ξ*peakRatio D F G hF ξ=peak D G ξ := by
    change peak D F ξ*(peak D G ξ/peak D F ξ)=_
    exact mul_div_cancel₀ _ (peak_pos D F hF ξ).ne'
  constructor
  · calc
      _≤Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
          (peak D F ξ*peakRatio D F G hF ξ):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf.2 hr.le) (Real.exp_pos _).le
      _=peak D G ξ*Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c)):=by rw [he];ring
      _≤_:=hg.1
  · have hh:=mul_le_mul_of_nonneg_right hf.1 hr.le
    have hx : peak D G ξ*Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))≤
        coreIntegral D F ξ*peakRatio D F G hF ξ := by
      calc
        _=(peak D F ξ*peakRatio D F G hF ξ)*
            Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c)):=by rw [he]
        _=(peak D F ξ*Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c)))*
            peakRatio D F G hF ξ:=by ring
        _≤_:=hh
    have hz:=mul_le_mul_of_nonneg_left hx
      (Real.exp_pos ((D.card:ℝ)*(5/2+16*Real.log c))).le
    have ht : Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))=1 := by
      rw [←Real.exp_add];simp
    have hu : peak D G ξ≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (coreIntegral D F ξ*peakRatio D F G hF ξ) := by
      calc
        _=(Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
            Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c)))*peak D G ξ:=by rw [ht,one_mul]
        _=Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
            (peak D G ξ*Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))):=by ring
        _≤_:=hz
    exact hg.2.trans hu

/-- A common exterior mark is retained through both core integrals. The
mark may vanish; positivity is required only for the actual densities. -/
theorem marked_integral_comparison (D : Finset ι) (F G H : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) {c : ℝ} (hc : 1≤c)
    (hmodF : ∀u v,|Real.log (F u)-Real.log (F v)|≤c*(∑i,chordDistance (u i) (v i)))
    (hmodG : ∀u v,|Real.log (G u)-Real.log (G v)|≤c*(∑i,chordDistance (u i) (v i)))
    (hH : ∀u,0≤H u) (hlocalH : WilsonLocalResponse.DependsOn Dᶜ H) :
    Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
        (∫ξ,F ξ*(H ξ*peakRatio D F G hF ξ))≤∫u,G u*H u ∧
      (∫u,G u*H u)≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (∫ξ,F ξ*(H ξ*peakRatio D F G hF ξ)) := by
  have hlocalR : WilsonLocalResponse.DependsOn Dᶜ (H*peakRatio D F G hF) := by
    intro u v huv
    exact congrArg₂ (·*·) (hlocalH u v huv) (peakRatio_local D F G hF u v huv)
  have hlocal:=WilsonPinnedIntegral.average_mul_of_local (volume : Measure SU2) Dᶜ
    F (H*peakRatio D F G hF) hlocalR
  have hi:=WilsonPinnedIntegral.integral_average (volume : Measure SU2) Dᶜ (F*(H*peakRatio D F G hF))
  rw [hlocal] at hi
  have ht : (∫ξ,coreIntegral D F ξ*(H ξ*peakRatio D F G hF ξ))=
      ∫ξ,F ξ*(H ξ*peakRatio D F G hF ξ) := hi
  have hg:=WilsonPinnedIntegral.integral_average (volume : Measure SU2) Dᶜ (G*H)
  rw [WilsonPinnedIntegral.average_mul_of_local _ _ G H hlocalH] at hg
  have hGint : (∫ξ,coreIntegral D G ξ*H ξ)=∫ξ,G ξ*H ξ:=hg
  have ci {f : (ι→SU2)→ℝ} (hf : Continuous f) : Integrable f volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hf
  constructor
  · have h:=integral_mono (ci (by fun_prop)) (ci (by fun_prop))
      (fun ξ=>show Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
        (coreIntegral D F ξ*(H ξ*peakRatio D F G hF ξ))≤coreIntegral D G ξ*H ξ from by
          calc
            _=(Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
                (coreIntegral D F ξ*peakRatio D F G hF ξ))*H ξ:=by ring
            _≤_:=mul_le_mul_of_nonneg_right
              (core_comparison D F G hF hG hc hmodF hmodG ξ).1 (hH ξ))
    simpa only [integral_const_mul,ht,hGint] using h
  · have h:=integral_mono (ci (by fun_prop)) (ci (by fun_prop))
      (fun ξ=>show coreIntegral D G ξ*H ξ≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (coreIntegral D F ξ*(H ξ*peakRatio D F G hF ξ)) from by
          calc
            _≤(Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
                (coreIntegral D F ξ*peakRatio D F G hF ξ))*H ξ:=
              mul_le_mul_of_nonneg_right (core_comparison D F G hF hG hc hmodF hmodG ξ).2 (hH ξ)
            _=_:=by ring)
    simpa only [integral_const_mul,ht,hGint] using h

/-- The whole integral is compared using only core-sized entropy. Every
exterior coordinate retains its actual unsourced density. -/
theorem integral_comparison (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) {c : ℝ} (hc : 1≤c)
    (hmodF : ∀u v,|Real.log (F u)-Real.log (F v)|≤c*(∑i,chordDistance (u i) (v i)))
    (hmodG : ∀u v,|Real.log (G u)-Real.log (G v)|≤c*(∑i,chordDistance (u i) (v i))) :
    Real.exp (-(D.card:ℝ)*(5/2+16*Real.log c))*
        (∫ξ,F ξ*peakRatio D F G hF ξ)≤∫u,G u ∧
      (∫u,G u)≤Real.exp ((D.card:ℝ)*(5/2+16*Real.log c))*
        (∫ξ,F ξ*peakRatio D F G hF ξ) := by
  simpa only [ContinuousMap.one_apply,one_mul,mul_one] using
    marked_integral_comparison D F G 1 hF hG hc hmodF hmodG
      (fun _=>zero_le_one) (by intro u v huv;rfl)

/-- Both exact core minima remain in the averaged peak ratio. Its expectation
is not replaced by a constant or by the shift of a different regional minimum. -/
theorem log_partition_comparison (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) {c : ℝ} (hc : 1≤c)
    (hmodF : ∀u v,|Real.log (F u)-Real.log (F v)|≤c*(∑i,chordDistance (u i) (v i)))
    (hmodG : ∀u v,|Real.log (G u)-Real.log (G v)|≤c*(∑i,chordDistance (u i) (v i))) :
    |Real.log (∫u,G u)-Real.log (∫u,F u)-
      Real.log (expectation volume F (peakRatio D F G hF))|≤
      (D.card:ℝ)*(5/2+16*Real.log c) := by
  have h:=integral_comparison D F G hF hG hc hmodF hmodG
  have hFI : 0<∫ξ,F ξ*peakRatio D F G hF ξ :=
    partition_pos volume (F*peakRatio D F G hF) (fun ξ=>mul_pos (hF ξ) (peakRatio_pos D F G hF hG ξ))
  have hFp:=partition_pos volume F hF
  have hGp:=partition_pos volume G hG
  have hl:=Real.log_le_log (mul_pos (Real.exp_pos _) hFI) h.1
  have hu:=Real.log_le_log hGp h.2
  rw [Real.log_mul (Real.exp_ne_zero _) hFI.ne',Real.log_exp] at hl hu
  unfold expectation
  rw [Real.log_div hFI.ne' hFp.ne']
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]

omit [Fintype ι] in
/-- The exterior mark is exactly the exponential of the difference between
the unsourced and sourced core group-cost minima. -/
lemma log_peakRatio (D : Finset ι) (F G : C(ι→SU2,ℝ))
    (hF : ∀u,0<F u) (hG : ∀u,0<G u) (ξ : ι→SU2) :
    Real.log (peakRatio D F G hF ξ)=Real.log (peak D G ξ)-Real.log (peak D F ξ) :=
  Real.log_div (peak_pos D G hG ξ).ne' (peak_pos D F hF ξ).ne'

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open WilsonKineticResponse (sourceRate sourceRate_pos)

/-- Actual generated prior and exact next kernel, with arbitrary retained
field and fixed exterior. Entropy counts the inner core, not the collar. -/
theorem regional_source_core_entropy (n j : ℕ) {s β t : ℝ}
    (hβ : 0≤β) (hs : 4*β≤s) (hs1 : 1≤s) (ht : 0≤t) (htσ : t≤sourceRate)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (L : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset L) :
    let F:=regionalSource n j s β 0 A V T L ξ
    let G:=regionalSource n j s β t A V T L ξ
    let hF:=regionalSource_pos n j s β 0 A hA V T L ξ
    |Real.log (∫u : L→SU2,G u)-Real.log (∫u : L→SU2,F u)-
      Real.log (expectation volume F (peakRatio D F G hF))|≤
      (D.card:ℝ)*(5/2+16*Real.log (2*s)) := by
  exact log_partition_comparison D _ _
    (regionalSource_pos n j s β 0 A hA V T L ξ)
    (regionalSource_pos n j s β t A hA V T L ξ)
    (by linarith only [hs1])
    (regionalSource_log_modulus n j hβ hs (le_refl 0) sourceRate_pos.le A hA V T L ξ)
    (regionalSource_log_modulus n j hβ hs ht htσ A hA V T L ξ)

/-- All actual Wilson prefix depths use the frozen width. No nonlinear
history depth occurs in the entropy coefficient. -/
theorem wilson_regional_source_core_entropy (n h j : ℕ) {βStart β t : ℝ}
    (hstart : 1≤βStart) (hβ : 0≤β) (hwindow : β≤βStart)
    (ht : 0≤t) (htσ : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (L : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset L) :
    let A:=wilsonPrefix n h βStart
    let F:=regionalSource n j (4*βStart) β 0 A V T L ξ
    let G:=regionalSource n j (4*βStart) β t A V T L ξ
    let hF:=regionalSource_pos n j (4*βStart) β 0 A (wilsonPrefix_pos n h βStart) V T L ξ
    |Real.log (∫u : L→SU2,G u)-Real.log (∫u : L→SU2,F u)-
      Real.log (expectation volume F (peakRatio D F G hF))|≤
      (D.card:ℝ)*(5/2+16*Real.log (8*βStart)) := by
  simpa only [show 2*(4*βStart)=8*βStart by ring] using
    regional_source_core_entropy n j (s:=4*βStart) (β:=β) (t:=t) hβ (by linarith only [hwindow])
      (by linarith only [hstart]) ht htσ (wilsonPrefix n h βStart)
      (wilsonPrefix_pos n h βStart) V T L ξ D

/-- Only the core entropy is charged to the chosen thermal margin. The
averaged minimum shift is retained and is not paid by this inequality. -/
theorem wilson_source_core_entropy_with_margin {a p₀ βStart β t : ℝ}
    (ha : 0≤a) (hp₀ : 1224≤a*p₀^2) (hstart : 1≤βStart)
    (hβ : 0≤β) (hwindow : β≤βStart) (ht : 0≤t) (htσ : t≤sourceRate)
    (n h j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (L : Finset (RootIndex n)) (ξ : RootConfig n) (D : Finset L)
    (k : ℕ) (hcore : D.card≤24*k) :
    let A:=wilsonPrefix n h βStart
    let F:=regionalSource n j (4*βStart) β 0 A V T L ξ
    let G:=regionalSource n j (4*βStart) β t A V T L ξ
    let hF:=regionalSource_pos n j (4*βStart) β 0 A (wilsonPrefix_pos n h βStart) V T L ξ
    |Real.log (∫u : L→SU2,G u)-Real.log (∫u : L→SU2,F u)-
      Real.log (expectation volume F (peakRatio D F G hF))|≤
      a*(p₀*(1+Real.log βStart)^2)^2*(k:ℝ) := by
  apply (wilson_regional_source_core_entropy n h j hstart hβ hwindow ht htσ V T L ξ D).trans
  simpa only [show 2*(4*βStart)=8*βStart by ring] using
    window_entropy_budget_of_margin hstart ha hp₀ D.card k hcore

end Mettapedia.QuantumTheory.YangMills.WilsonSourceCoreEntropy
