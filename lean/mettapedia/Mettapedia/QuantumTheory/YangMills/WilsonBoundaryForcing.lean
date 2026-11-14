/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
import Mettapedia.QuantumTheory.YangMills.WilsonStarBoundary

/-!
# Boundary-forced defects under actual generated Wilson conditionals

On the literal four-dimensional torus of side six, one direction-one
link varies. For each 0 < theta <= 1, two group elements q,r are
chosen before all couplings and integration prefixes and give a
theta-regular exterior. The two opposite physical plaquettes force their
combined bad cutoff to be at least 1/20 for EVERY integrated link.

This deterministic lower bound survives every positive conditional
weight. The concrete consumer retains the original Wilson density,
every constant-width averaged integration, the next complete kernel
and the entire integer-path source. Its true group-cost minimum is
also bad. Thus a positive physical bad barrier above the actual
conditional minimum cannot hold uniformly on this boundary class.

If the same insertion divided by a positive reference partition is
at most exp(-P), necessarily

  P - log 20 <= log Z_ref - log Z_actual.

The boundary/reference partition price is indispensable. The frozen
completed-reference activity convention retains it; this calibration
does not refute that convention, a connected regional expansion,
the signed-reserve target or Yang--Mills. It rules out replacing that
price by rarity under the normalized conditional itself. Quiet boundary
plaquettes here have chord <= theta; no theta/2 boundary bound is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonBoundaryForcing
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel WilsonStarBoundary

abbrev FineSite := Site 4 3
abbrev FineLink := Link 4 3

def profile (q r : SU2) (x : ZMod 6) : SU2 :=
  if x.val=1 then q else if x.val=5 then r else 1

def background (q r : SU2) : FineLink→SU2 :=
  fun l=>if l.2=1 then profile q r (l.1 0) else 1

def target : FineLink := (0,1)
def field (q r v : SU2) : FineLink→SU2 := Function.update (background q r) target v

def plusPlaquette : Plaquette 4 3 := (0,⟨(0,1),by decide⟩)
def minusPlaquette : Plaquette 4 3 := (-step 0,⟨(0,1),by decide⟩)

def plaquetteChord (U : FineLink→SU2) (p : Plaquette 4 3) : ℝ :=
  ‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖

lemma profile_step_bound {θ : ℝ} (q r : SU2)
    (hq : ‖quaternion q-1‖≤θ) (hr : ‖quaternion r-1‖≤θ) (hθ : 0≤θ) (x : ZMod 6) :
    ‖quaternion (profile q r (x+1))-quaternion (profile q r x)‖≤θ := by
  fin_cases x
  · change ‖quaternion q-quaternion (1:SU2)‖≤θ
    simpa only [quaternion_one] using hq
  · change ‖quaternion (1:SU2)-quaternion q‖≤θ
    simpa only [quaternion_one,norm_sub_rev] using hq
  · change ‖quaternion (1:SU2)-quaternion (1:SU2)‖≤θ
    simpa only [sub_self,norm_zero] using hθ
  · change ‖quaternion (1:SU2)-quaternion (1:SU2)‖≤θ
    simpa only [sub_self,norm_zero] using hθ
  · change ‖quaternion r-quaternion (1:SU2)‖≤θ
    simpa only [quaternion_one] using hr
  · change ‖quaternion (1:SU2)-quaternion r‖≤θ
    simpa only [quaternion_one,norm_sub_rev] using hr

lemma background_regular {θ : ℝ} (q r : SU2)
    (hq : ‖quaternion q-1‖≤θ) (hr : ‖quaternion r-1‖≤θ) (hθ : 0≤θ)
    (p : Plaquette 4 3) : plaquetteChord (background q r) p≤θ := by
  rcases p with ⟨x,⟨⟨μ,ν⟩,hμν⟩⟩
  fin_cases μ <;> fin_cases ν <;> norm_num at hμν
  all_goals simp only [plaquetteChord,holonomy,linkAt,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,background]
  all_goals simp [step]; try exact hθ
  rw [←quaternion_inv,←quaternion_mul,←WilsonStarBoundary.chord_eq]
  exact profile_step_bound q r hq hr hθ (x 0)

lemma field_eq_background (q r v : SU2) (p : Plaquette 4 3) (hp : target∉support p) (i : Fin 4) :
    field q r v (linkAt p i)=background q r (linkAt p i) := by
  unfold field
  apply Function.update_of_ne
  intro he
  apply hp
  exact mem_image.mpr ⟨i,mem_univ i,he⟩

lemma exterior_regular {θ : ℝ} (q r : SU2)
    (hq : ‖quaternion q-1‖≤θ) (hr : ‖quaternion r-1‖≤θ) (hθ : 0≤θ)
    (v : SU2) (p : Plaquette 4 3) (hp : target∉support p) :
    plaquetteChord (field q r v) p≤θ := by
  have he : (fun i=>field q r v (linkAt p i))=(fun i=>background q r (linkAt p i)) :=
    funext (field_eq_background q r v p hp)
  unfold plaquetteChord
  rw [he]
  exact background_regular q r hq hr hθ p

private lemma step_ne_zero : (step (0:Fin 4) : FineSite)≠0 := by
  intro h
  have hh:=congrFun h 0
  simp only [step,Pi.zero_apply] at hh
  exact (by decide : (1:ZMod 6)≠0) hh

lemma plus_holonomy (q r v : SU2) :
    holonomy (fun i=>field q r v (linkAt plusPlaquette i))=q*v⁻¹ := by
  norm_num [holonomy,linkAt,plusPlaquette,field,background,profile,ZMod.val,Fin.val_neg,target,step,Function.update,step_ne_zero,neg_ne_zero.mpr step_ne_zero,
    show (-1:ZMod 6).val=5 by decide]
  try rfl

lemma minus_holonomy (q r v : SU2) :
    holonomy (fun i=>field q r v (linkAt minusPlaquette i))=v*r⁻¹ := by
  norm_num [holonomy,linkAt,minusPlaquette,field,background,profile,ZMod.val,Fin.val_neg,target,step,Function.update,step_ne_zero,neg_ne_zero.mpr step_ne_zero,
    show (-1:ZMod 6).val=5 by decide]
  try rfl

lemma plus_chord (q r v : SU2) :
    plaquetteChord (field q r v) plusPlaquette=‖quaternion q-quaternion v‖ := by
  rw [plaquetteChord,plus_holonomy,←WilsonStarBoundary.chord_eq]

lemma minus_chord (q r v : SU2) :
    plaquetteChord (field q r v) minusPlaquette=‖quaternion r-quaternion v‖ := by
  rw [plaquetteChord,minus_holonomy,←WilsonStarBoundary.chord_eq,norm_sub_rev]

def physicalBad (θ : ℝ) (q r v : SU2) : ℝ :=
  1-(1-badChord θ (plaquetteChord (field q r v) plusPlaquette))*
    (1-badChord θ (plaquetteChord (field q r v) minusPlaquette))

lemma physicalBad_eq (θ : ℝ) (q r v : SU2) : physicalBad θ q r v=badPair θ q r v := by
  rw [physicalBad,plus_chord,minus_chord]
  rfl

lemma physicalBad_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (v : SU2) :
    (1/20:ℝ)≤physicalBad θ q r v := by
  rw [physicalBad_eq]
  exact badPair_lower hθ q r hqr v

@[fun_prop] lemma continuous_field (q r : SU2) : Continuous (field q r) := by
  unfold field
  fun_prop

@[fun_prop] lemma continuous_physicalBad (θ : ℝ) (q r : SU2) : Continuous (physicalBad θ q r) := by
  have he : physicalBad θ q r=badPair θ q r := funext (physicalBad_eq θ q r)
  rw [he]
  exact continuous_badPair θ q r

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

lemma bad_integral_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0≤f v) :
    (1/20:ℝ)*(∫v : SU2,f v)≤∫v : SU2,physicalBad θ q r v*f v := by
  rw [←integral_const_mul]
  exact integral_mono (ci volume (by fun_prop)) (ci volume (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (physicalBad_lower hθ q r hqr v) (hf v))

lemma conditional_bad_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0<f v) :
    (1/20:ℝ)≤(∫v : SU2,physicalBad θ q r v*f v)/(∫v : SU2,f v) := by
  apply (le_div_iff₀ (WilsonBlockElimination.partition_pos volume f hf)).mpr
  exact bad_integral_lower hθ q r hqr f (fun v=>(hf v).le)

lemma exists_bad_minimum {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0<f v) :
    ∃v : SU2,(∀w,-Real.log (f v)≤-Real.log (f w)) ∧ (1/20:ℝ)≤physicalBad θ q r v := by
  obtain ⟨v,_,hv⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  refine ⟨v,fun w=>?_,physicalBad_lower hθ q r hqr v⟩
  exact neg_le_neg (Real.log_le_log (hf w) (hv (Set.mem_univ w)))

lemma no_bad_barrier {θ δ : ℝ} (hθ : 0<θ) (hδ : 0<δ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (_hf : ∀v,0<f v) :
    ¬∃m : ℝ,(∃x,f x=Real.exp (-m)) ∧
      (∀v,m≤-Real.log (f v)) ∧
      (∀v,0<physicalBad θ q r v→m+δ≤-Real.log (f v)) := by
  rintro ⟨m,⟨x,hx⟩,hm,hgap⟩
  have hxlog : -Real.log (f x)=m := by rw [hx,Real.log_exp];ring
  have hb:=hgap x (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/20) (physicalBad_lower hθ q r hqr x))
  linarith

lemma reference_ratio_necessary {θ P Zref : ℝ} (hθ : 0<θ) (hZref : 0<Zref) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0<f v)
    (hpaid : (∫v : SU2,physicalBad θ q r v*f v)/Zref≤Real.exp (-P)) :
    (∫v : SU2,f v)/Zref≤20*Real.exp (-P) := by
  have hl:=bad_integral_lower hθ q r hqr f (fun v=>(hf v).le)
  have hp:=(div_le_iff₀ hZref).mp hpaid
  apply (div_le_iff₀ hZref).mpr
  nlinarith only [hl,hp]

lemma log_reference_ratio_necessary {θ P Zref : ℝ} (hθ : 0<θ) (hZref : 0<Zref) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0<f v)
    (hpaid : (∫v : SU2,physicalBad θ q r v*f v)/Zref≤Real.exp (-P)) :
    P-Real.log 20≤Real.log Zref-Real.log (∫v : SU2,f v) := by
  have hz:=WilsonBlockElimination.partition_pos volume f hf
  have hh:=(div_le_iff₀ hZref).mp (reference_ratio_necessary hθ hZref q r hqr f hf hpaid)
  have hl:=Real.log_le_log hz hh
  rw [Real.log_mul (mul_pos (by norm_num : (0:ℝ)<20) (Real.exp_pos _)).ne' hZref.ne',
    Real.log_mul (by norm_num : (20:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hl
  linarith

lemma no_conditional_price {θ P : ℝ} (hθ : 0<θ) (hP : Real.log 20<P) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (f : C(SU2,ℝ)) (hf : ∀v,0<f v) :
    ¬(∫v : SU2,physicalBad θ q r v*f v)/(∫v : SU2,f v)≤Real.exp (-P) := by
  intro hpaid
  have h:=log_reference_ratio_necessary hθ (WilsonBlockElimination.partition_pos volume f hf)
    q r hqr f hf hpaid
  rw [sub_self] at h
  linarith

/-- Exact one-link conditional of the current generated law, with the complete source. -/
def generatedSlice (j : ℕ) (s β t : ℝ) (A : C(SU2WilsonAveragedBlock.Field 9,ℝ))
    (V : SU2WilsonAveragedBlock.Field 0) (T : Finset (Plaquette 4 3)) (q r : SU2) : C(SU2,ℝ) :=
  ⟨fun v=>Real.exp (t*β*WilsonKineticWinding.integerEnergy j T (field q r v))*
    coarseDensity 3 s A (field q r v)*density 0 s (V,field q r v),by fun_prop⟩

lemma generatedSlice_pos (j : ℕ) (s β t : ℝ) (A : C(SU2WilsonAveragedBlock.Field 9,ℝ))
    (hA : ∀U,0<A U) (V : SU2WilsonAveragedBlock.Field 0) (T : Finset (Plaquette 4 3))
    (q r v : SU2) : 0<generatedSlice j s β t A V T q r v :=
  mul_pos (mul_pos (Real.exp_pos _) (coarseDensity_pos 3 s A hA _)) (density_pos 0 s _)

lemma generated_conditional_bad_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖)
    (j : ℕ) (s β t : ℝ) (A : C(SU2WilsonAveragedBlock.Field 9,ℝ)) (hA : ∀U,0<A U)
    (V : SU2WilsonAveragedBlock.Field 0) (T : Finset (Plaquette 4 3)) :
    (1/20:ℝ)≤(∫v : SU2,physicalBad θ q r v*generatedSlice j s β t A V T q r v)/
      (∫v : SU2,generatedSlice j s β t A V T q r v) :=
  conditional_bad_lower hθ q r hqr _ (generatedSlice_pos j s β t A hA V T q r)

lemma generated_reference_price_necessary {θ P Zref : ℝ} (hθ : 0<θ) (hZref : 0<Zref)
    (q r : SU2) (hqr : 4*θ/3≤‖quaternion q-quaternion r‖)
    (j : ℕ) (s β t : ℝ) (A : C(SU2WilsonAveragedBlock.Field 9,ℝ)) (hA : ∀U,0<A U)
    (V : SU2WilsonAveragedBlock.Field 0) (T : Finset (Plaquette 4 3))
    (hpaid : (∫v : SU2,physicalBad θ q r v*generatedSlice j s β t A V T q r v)/Zref≤Real.exp (-P)) :
    P-Real.log 20≤Real.log Zref-Real.log (∫v : SU2,generatedSlice j s β t A V T q r v) :=
  log_reference_ratio_necessary hθ hZref q r hqr _ (generatedSlice_pos j s β t A hA V T q r) hpaid

/-- The regular exterior is selected before every Wilson prefix and source parameter. -/
theorem exists_actual_generated_forcing {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃q r : SU2,
      (∀v p,target∉support p→plaquetteChord (field q r v) p≤θ) ∧
      ∀(h j : ℕ) (β₀ β t : ℝ) (V : SU2WilsonAveragedBlock.Field 0) (T : Finset (Plaquette 4 3)),
        let f:=generatedSlice j (4*β₀) β t (WilsonRegionalMinimum.wilsonPrefix 0 h β₀) V T q r
        (1/20:ℝ)≤(∫v : SU2,physicalBad θ q r v*f v)/(∫v : SU2,f v) ∧
        ∃v : SU2,(∀w,-Real.log (f v)≤-Real.log (f w)) ∧ (1/20:ℝ)≤physicalBad θ q r v := by
  obtain ⟨q,r,hq,hr,hqr⟩:=exists_regular_forcing_pair hθ hθ1
  refine ⟨q,r,fun v p hp=>exterior_regular q r hq hr hθ.le v p hp,?_⟩
  intro h j β₀ β t V T
  exact ⟨generated_conditional_bad_lower hθ q r hqr j (4*β₀) β t _
    (WilsonRegionalMinimum.wilsonPrefix_pos 0 h β₀) V T,
    exists_bad_minimum hθ q r hqr _ (generatedSlice_pos j (4*β₀) β t _
      (WilsonRegionalMinimum.wilsonPrefix_pos 0 h β₀) V T q r)⟩

end Mettapedia.QuantumTheory.YangMills.WilsonBoundaryForcing
