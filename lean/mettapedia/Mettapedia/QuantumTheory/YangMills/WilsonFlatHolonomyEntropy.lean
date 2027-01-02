/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2FlatGauge
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalBoundaryPayment
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaExterior

/-!
# Flat seams and the Wilson entry normalization

Two Cartan seams combine by an exact periodic gauge transformation.
In fixed-reference Haar coordinates, each one-step cost factor depends
on retained links within distance two of its anchor. The same
coordinates retain the full law when the cost is differentiated.
The reference ratio at a common trial isolates the generated free
energy, and regional Haar oscillation bounds transfer any such trial
excess to the actual unsourced bad integral.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatHolonomyEntropy

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedSeams
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedCartanJets (cartanHom)
open SU2WilsonCoordinates (quaternion quaternion_one)
open SU2WilsonAveragedPaths (mean path)
open SU2WilsonAveragedClassical (path_eq_gaugeFix_pair)
open SU2WilsonAveragedHaarFrames (rootedSection_eq_extendNoise)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedCost)
open SU2WilsonAveragedRegional
  (FactorIndex KernelIndex meanEdges factorValue kernelFactor fixedCost_eq_sum_factorValue)
open WilsonCurrentSourceGeometry (factorAnchor)
open SU2WilsonAveragedResolvent (projectLink cell_project_dist cell_next_project_dist)
open SU2WilsonAveragedLaplace (relativeDensity generatedFreeEnergy)
open SU2FlatGauge (relativeDensity_gauge)
open WilsonBlockGauge (referenceLift)

private lemma gaugeAct_mul_commGroup {d n : ℕ} {E : Type*} [CommGroup E]
    (g h : Site d n → E) (U W : Link d n → E) :
    gaugeAct (g*h) (U*W)=gaugeAct g U * gaugeAct h W := by
  funext e
  simp only [gaugeAct,Pi.mul_apply,mul_inv_rev]
  ac_rfl

/-- The two seams may be anywhere on the torus. Their combined bulk
normalizer is the actual constant-Cartan one with the product roots. -/
theorem gauge_two_seams (n : ℕ) (u v : Fin 4 → Circle) (a b : Site 4 n) :
    gaugeAct (seamAtFrame n u a * seamAtFrame n v b)
      (seamAtField n u a * seamAtField n v b)=constantField n (u*v) := by
  let g (x : Site 4 n) := (phase u (x-a))⁻¹
  let h (x : Site 4 n) := (phase v (x-b))⁻¹
  let U (e : Link 4 n) := seam u (e.1-a,e.2)
  let W (e : Link 4 n) := seam v (e.1-b,e.2)
  have he : gaugeAct (g*h) (U*W)=(fun e : Link 4 n => (u*v) e.2) := by
    rw [gaugeAct_mul_commGroup]
    exact congrArg₂ (· * ·) (gauge_seamAt u a) (gauge_seamAt v b)
  have hh := congrArg (fun X : Link 4 n → Circle => fun e => cartanHom (X e)) he
  rw [←gauge_map] at hh
  change gaugeAct (fun x => seamAtFrame n u a x * seamAtFrame n v b x)
    (fun e => seamAtField n u a e * seamAtField n v b e)=
    fun e => cartanHom ((u*v) e.2)
  simpa only [g,h,U,W,Pi.mul_apply,map_mul,seamAtFrame,seamAtField,constantField] using hh

theorem relativeDensity_two_seams (n j : ℕ) (β α : ℝ) (u v : Fin 4 → Circle) (a b : Site 4 n) :
    relativeDensity n j β α (seamAtField n u a * seamAtField n v b)=
      relativeDensity n j β α (constantField n (u*v)) := by
  rw [←gauge_two_seams n u v a b,relativeDensity_gauge]

theorem two_seams_flat (n : ℕ) (u v : Fin 4 → Circle) (a b : Site 4 n) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (seamAtField n u a * seamAtField n v b)=0 := by
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_gauge n
    (seamAtFrame n u a * seamAtFrame n v b),gauge_two_seams]
  exact constantField_flat n (u*v)

private lemma rootedSection_retained_eq (n : ℕ) (V W : Field n) (u : RootConfig n)
    (e : Link 4 (doubleIndex n)) (he : V (halfLink e)=W (halfLink e)) :
    rootedSection n V u e=rootedSection n W u e := by
  simp only [rootedSection_eq_extendNoise,Pi.mul_apply,referenceLift]
  split_ifs
  · exact congrArg (_ * ·) he
  · rfl

private lemma halfLink_meanEdges_dist (n : ℕ) (l : Link 4 n) (e : Link 4 (doubleIndex n))
    (he : e∈meanEdges n l) : dist (halfLink e) l≤2 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  rcases mem_insert.mp hi with he|he
  · rw [he]
    exact (cell_project_dist n 0 l i).trans (by norm_num)
  · rw [mem_singleton.mp he]
    exact cell_next_project_dist n 0 l i

/-- Retained-field locality of the literal Wilson and normalized-kernel
factors in the first integration. The root coordinates stay fixed. -/
theorem entry_factor_retained_local (n : ℕ) (β α : ℝ) (V W : Field n)
    (f : FactorIndex n 0) (u : NoiseConfig n 0)
    (hV : ∀ l, dist l (factorAnchor n 0 f)≤2 → V l=W l) :
    factorValue n 0 β α V f u=factorValue n 0 β α W f u := by
  cases f with
  | inl p =>
    have he (i : Fin 4) : rootedSection n V u (linkAt p i)=rootedSection n W u (linkAt p i) := by
      apply rootedSection_retained_eq
      apply hV
      change dist (halfLink (linkAt p i)) (halfLink (p.1,(0:Fin 4)))≤2
      exact ((dist_halfLink_le _ _).trans (WilsonKineticLocality.support_distance_le_one p _
        (mem_image.mpr ⟨i,mem_univ _,rfl⟩))).trans (by norm_num)
    change β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (rootedSection n V u)=
      β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (rootedSection n W u)
    simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,he]
  | inr l =>
    have hl : V l=W l := hV l (by change dist l l≤2; simp)
    have he (e : Link 4 (doubleIndex n)) (he : e∈meanEdges n l) :
        rootedSection n V u e=rootedSection n W u e :=
      rootedSection_retained_eq n V W u e (hV (halfLink e) (halfLink_meanEdges_dist n l e he))
    have hg (X : Field n) : WilsonBlockGauge.gaugeFix (rootedSection n X u)=rootedSection n X u :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
    have hm : mean (rootedSection n V u) l=mean (rootedSection n W u) l := by
      unfold mean
      apply congrArg (fun q : ℍ => (1/16:ℝ) • q)
      apply sum_congr rfl
      intro i _
      apply congrArg quaternion
      rw [path_eq_gaugeFix_pair,path_eq_gaugeFix_pair,hg,hg]
      exact congrArg₂ (· * ·)
        (he _ (mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩))
        (he _ (mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩))
    simp only [factorValue,kernelFactor,hm,hl]

/-- The exact one-step action has zero mixed contact across two
retained-field changes at distance greater than four. In particular,
this applies before differentiating the full normalized Haar integral. -/
theorem entry_fixedCost_mixed_eq_zero (n : ℕ) (β α : ℝ)
    (S T : Finset (Link 4 n)) (hsep : ∀ l∈S,∀ k∈T,4<dist l k)
    (V W V' W' : Field n) (u : NoiseConfig n 0)
    (hVW : ∀ l∉S,V l=W l) (hV'W' : ∀ l∉S,V' l=W' l)
    (hVV' : ∀ l∉T,V l=V' l) (hWW' : ∀ l∉T,W l=W' l) :
    (fixedCost n 0 β α V u-fixedCost n 0 β α W u)-
      (fixedCost n 0 β α V' u-fixedCost n 0 β α W' u)=0 := by
  simp only [fixedCost_eq_sum_factorValue,←sum_sub_distrib]
  apply sum_eq_zero
  intro f _
  by_cases hs : ∃ l∈S,dist l (factorAnchor n 0 f)≤2
  · obtain ⟨l,hl,hd⟩ := hs
    have hout (k : Link 4 n) (hk : dist k (factorAnchor n 0 f)≤2) : k∉T := by
      intro ht
      have h := dist_triangle l (factorAnchor n 0 f) k
      rw [dist_comm (factorAnchor n 0 f) k] at h
      exact (hsep l hl k ht).not_ge (h.trans (by linarith only [hd,hk]))
    rw [entry_factor_retained_local n β α V V' f u (fun k hk => hVV' k (hout k hk)),
      entry_factor_retained_local n β α W W' f u (fun k hk => hWW' k (hout k hk)),
      sub_self]
  · have hout (l : Link 4 n) (hl : dist l (factorAnchor n 0 f)≤2) : l∉S :=
      fun h => hs ⟨l,h,hl⟩
    rw [entry_factor_retained_local n β α V W f u (fun l hl => hVW l (hout l hl)),
      entry_factor_retained_local n β α V' W' f u (fun l hl => hV'W' l (hout l hl))]
    simp

section Baseline

open SU2WilsonAveragedKernel (rho rho_pos)
open SU2WilsonAveragedLaplace (relativeDensity_pos linkCount)
open WilsonRegionalMinimum (currentWeight wilsonPrefix)
open WilsonRegionalBoundaryPayment (boundaryWeight boundaryWeight_eq_kernel)
open WilsonRegionalNormalization (completedReference)
open WilsonKineticWinding (integerEnergy integerEnergy_nonneg integerEnergy_mono)

/-- At a common Haar-fiber trial the outgoing kernel cancels exactly.
This isolates the first generated free energy against the declared
uncut reference, with its actual source value and vacuum. -/
theorem entry_reference_trial_ratio (n j k : ℕ) (β β' t : ℝ) (V : Field n)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (ξ : RootConfig n) (u : D → SU2) :
    let s := 4*β
    let x := Function.updateFinset ξ D u
    let U := rootedSection n V x
    let A := wilsonPrefix n 0 β
    let v := coarseDensity (doubleIndex n) s A 1 * (∏ _ : Link 4 n, rho s 1 1)
    (currentWeight n s A V x * Real.exp (t*β'*integerEnergy j T U)) /
      (v*boundaryWeight β' s (completedReference k) V D ξ u) =
      Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U+
        β'*completedReference k U+t*β'*integerEnergy j T U) := by
  intro s x U A v
  let K := density n s (V,U)
  let p := ∏ _ : Link 4 n, rho s 1 1
  let Q := coarseDensity (doubleIndex n) s A
  let E := β'*completedReference k U
  let q := t*β'*integerEnergy j T U
  have hp : 0<p := prod_pos (fun _ _ => rho_pos _ _ _)
  have hK : 0<K := SU2WilsonAveragedBlock.density_pos _ _ _
  have hQ : 0<Q 1 := coarseDensity_pos _ _ _ (WilsonRegionalMinimum.wilsonPrefix_pos _ _ _) _
  have hw : boundaryWeight β' s (completedReference k) V D ξ u=Real.exp (-E)*K/p := by
    rw [boundaryWeight_eq_kernel]
    change Real.exp (-β'*completedReference k U)*K/p=_
    rw [neg_mul]
  rw [hw]
  change (Q U*K)*Real.exp q/(Q 1*p*(Real.exp (-E)*K/p))=
    Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U+E+q)
  rw [Real.exp_add,Real.exp_add,generatedFreeEnergy,neg_neg,
    Real.exp_log (div_pos (relativeDensity_pos _ _ _ _ _) (relativeDensity_pos _ _ _ _ _))]
  let w := (rho s 1 1)^linkCount (doubleIndex n) 0
  have hw0 : 0<w := pow_pos (rho_pos _ _ _) _
  change _=(Q U/w)/(Q 1/w)*Real.exp E*Real.exp q
  rw [div_div_div_cancel_right₀ hw0.ne',Real.exp_neg]
  field_simp [hp.ne',hK.ne',hQ.ne',Real.exp_ne_zero]

/-- Flat physical trials have only the exact generated holonomy factor
in the comparison. This includes the aligned trial at flat retention. -/
theorem entry_flat_reference_trial_ratio (n j k : ℕ) (β β' t : ℝ) (V : Field n)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (ξ : RootConfig n) (u : D → SU2)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
      (rootedSection n V (Function.updateFinset ξ D u))=0) :
    let s := 4*β
    let x := Function.updateFinset ξ D u
    let U := rootedSection n V x
    let A := wilsonPrefix n 0 β
    let v := coarseDensity (doubleIndex n) s A 1 * (∏ _ : Link 4 n, rho s 1 1)
    (currentWeight n s A V x * Real.exp (t*β'*integerEnergy j T U)) /
      (v*boundaryWeight β' s (completedReference k) V D ξ u) =
      Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U) := by
  intro s x U A v
  have hE (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) : integerEnergy j T U=0 := by
    have h := (integerEnergy_mono j (subset_univ T) U).trans
      (WilsonRegionalNormalization.completedReference_bounds j U).2
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0 at hU
    rw [hU,mul_zero] at h
    exact le_antisymm h (integerEnergy_nonneg j T U)
  have h := entry_reference_trial_ratio n j k β β' t V D T ξ u
  change (currentWeight n s A V x * Real.exp (t*β'*integerEnergy j T U)) /
      (v*boundaryWeight β' s (completedReference k) V D ξ u) =
      Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U+
        β'*integerEnergy k univ U+t*β'*integerEnergy j T U) at h
  simpa only [hE,mul_zero,add_zero] using h

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonRegionalBoundaryPayment (boundaryBadMask boundaryPartition boundaryPartition_pos
  badMask_bounds)
open WilsonRegionalMinimum (chordDistance currentWeight_log_modulus currentWeight_pos
  kernel_input_modulus selected_chord_sum source_chord_modulus wilsonPrefix_pos)
open WilsonKineticResponse (sourceRate sourceRate_pos)
open SU2WilsonCoordinates (norm_quaternion)

set_option maxHeartbeats 4000000 in
attribute [local irreducible] WilsonKineticResponse.sourceRate in
/-- The unsourced regional bad integral retains a same-trial excess.
The current and reference log oscillations charge only the varied roots,
and the integral of the actual bad mask is against their product Haar law. -/
theorem entry_bad_ratio_ge_of_trial (n k : ℕ) {β β' : ℝ} (hβ : 0≤β) (hβ' : 0≤β')
    (θ : ℝ) (B : Finset (Site 4 (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (u : D → SU2) :
    let s := 4*β
    let x (w : D → SU2) := Function.updateFinset ξ D w
    let U := rootedSection n V (x u)
    let A := wilsonPrefix n 0 β
    let v := coarseDensity (doubleIndex n) s A 1 * (∏ _ : Link 4 n, rho s 1 1)
    let M := boundaryBadMask θ B V D ξ
    Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U+β'*completedReference k U-
      (3*s+2*β'/sourceRate)*D.card)*(∫w,M w) ≤
      (∫w,M w*currentWeight n s A V (x w))/(v*boundaryPartition β' s (completedReference k) V D ξ) := by
  intro s x U A v M
  let E : C(Field (doubleIndex n),ℝ) := completedReference k
  let p := ∏ _ : Link 4 n, rho s (1:ℍ) 1
  let L := 5*s/2*D.card
  let C := (s/2+2*β'/sourceRate)*D.card
  let W : C(D → SU2,ℝ) := ⟨fun w=>currentWeight n s A V (x w),
    (currentWeight n s A V).continuous.comp (WilsonPinnedIntegral.continuous_updateFinset ξ D)⟩
  let R := boundaryWeight β' s E V D ξ
  let K (w : D → SU2) := density n s (V,rootedSection n V (x w))
  have hs : 0≤s := mul_nonneg (by norm_num) hβ
  have hA := wilsonPrefix_pos n 0 β
  have hp : 0<p := prod_pos (fun _ _=>rho_pos _ _ _)
  have hv : 0<v := mul_pos (coarseDensity_pos _ _ _ hA _) hp
  have hW (w : D → SU2) : 0<W w := currentWeight_pos n s A hA V (x w)
  have hK (w : D → SU2) : 0<K w := SU2WilsonAveragedBlock.density_pos _ _ _
  have hM (w : D → SU2) : 0≤M w := (badMask_bounds θ B (rootedSection n V (x w))).1
  have hZ : 0<∫ w,R w := boundaryPartition_pos β' s E V D ξ
  have hR (w : D → SU2) : R w=Real.exp (-β'*E (rootedSection n V (x w)))*K w/p := by
    rw [show R w=boundaryWeight β' s E V D ξ w from rfl,boundaryWeight_eq_kernel]
    rfl
  have hRpos (w : D → SU2) : 0<R w := by
    rw [hR]
    exact div_pos (mul_pos (Real.exp_pos _) (hK w)) hp
  have hRlog (w : D → SU2) : Real.log (R w)=
      -β'*E (rootedSection n V (x w))+Real.log (K w)-Real.log p := by
    rw [hR,Real.log_div (mul_pos (Real.exp_pos _) (hK w)).ne' hp.ne',
      Real.log_mul (Real.exp_ne_zero _) (hK w).ne',Real.log_exp]
  have hd (w : D → SU2) : (∑i,chordDistance (x w i) (x u i))≤2*(D.card:ℝ) := by
    dsimp only [x]
    rw [selected_chord_sum]
    calc
      _ ≤ ∑ _ : D,(2:ℝ) := sum_le_sum (fun i _=>by
        simpa only [chordDistance,norm_quaternion,one_add_one_eq_two] using
          norm_sub_le (quaternion (w i)) (quaternion (u i)))
      _ = _ := by simp [mul_comm]
  have hWlo (w : D → SU2) : Real.exp (-L)*W u≤W w := by
    have hdw := (currentWeight_log_modulus n hs A hA V (x w) (x u)).trans
      (mul_le_mul_of_nonneg_left (hd w) (by positivity : 0≤5*s/4))
    change |Real.log (W w)-Real.log (W u)|≤5*s/4*(2*(D.card:ℝ)) at hdw
    rw [←Real.exp_log (hW u),←Real.exp_log (hW w),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [L]; linarith only [(abs_le.mp hdw).1])
  have hRhi (w : D → SU2) : R w≤Real.exp C*R u := by
    have hdk := (kernel_input_modulus n hs V (x w) (x u)).trans
      (mul_le_mul_of_nonneg_left (hd w) (by positivity : 0≤s/4))
    change |Real.log (K w)-Real.log (K u)|≤s/4*(2*(D.card:ℝ)) at hdk
    have hde := (source_chord_modulus n k V univ (x w) (x u)).trans (hd w)
    change sourceRate*|E (rootedSection n V (x w))-E U|≤2*(D.card:ℝ) at hde
    have hE : E U-E (rootedSection n V (x w))≤2*(D.card:ℝ)/sourceRate := by
      apply (le_div_iff₀ sourceRate_pos).mpr
      calc
        _ = sourceRate*(-(E (rootedSection n V (x w))-E U)) := by ring
        _ ≤ sourceRate*|E (rootedSection n V (x w))-E U| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) sourceRate_pos.le
        _ ≤ _ := hde
    have hb := mul_le_mul_of_nonneg_left hE hβ'
    rw [←Real.exp_log (hRpos w),←Real.exp_log (hRpos u),←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hRlog,hRlog]
    change _≤C+(-β'*E U+Real.log (K u)-Real.log p)
    have hC : β'*(2*(D.card:ℝ)/sourceRate)+s/4*(2*(D.card:ℝ))=C := by
      dsimp only [C]
      ring
    rw [←hC]
    nlinarith only [(abs_le.mp hdk).2,hb]
  have hN : Real.exp (-L)*W u*(∫w,M w)≤∫w,M w*W w := by
    rw [←integral_const_mul]
    apply integral_mono (integrable_continuous_fun _ (M.continuous.const_mul _))
      (integrable_continuous_fun _ (M.continuous.mul W.continuous))
    intro w
    change Real.exp (-L)*W u*M w≤M w*W w
    rw [mul_comm (M w)]
    exact mul_le_mul_of_nonneg_right (hWlo w) (hM w)
  have hD : (∫w,R w)≤Real.exp C*R u := by
    have hb := integral_mono (μ:=(volume : Measure (D → SU2)))
      (integrable_continuous_fun _ R.continuous)
      (integrable_const (Real.exp C*R u)) hRhi
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hb
  have htrial : W u/(v*R u)=Real.exp (-generatedFreeEnergy (doubleIndex n) 0 β 4 U+β'*E U) := by
    dsimp only [W,v,R,U,E,A,x,s,ContinuousMap.coe_mk]
    simpa only [zero_mul,mul_zero,Real.exp_zero,mul_one,add_zero] using
      entry_reference_trial_ratio n 0 k β β' 0 V D ∅ ξ u
  have hconst : (3*s+2*β'/sourceRate)*(D.card:ℝ)=L+C := by dsimp only [L,C]; ring
  have hN0 : 0≤Real.exp (-L)*W u*(∫w,M w) := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW u).le) (integral_nonneg hM)
  change _≤(∫w,M w*W w)/(v*(∫w,R w))
  calc
    _ = (Real.exp (-L)*W u*(∫w,M w))/(v*(Real.exp C*R u)) := by
      rw [hconst,sub_add_eq_sub_sub,Real.exp_sub,Real.exp_sub,←htrial,Real.exp_neg]
      field_simp [hv.ne',(hRpos u).ne',Real.exp_ne_zero]
    _ ≤ (Real.exp (-L)*W u*(∫w,M w))/(v*(∫w,R w)) :=
      div_le_div_of_nonneg_left hN0 (mul_pos hv hZ) (mul_le_mul_of_nonneg_left hD hv.le)
    _ ≤ _ := div_le_div_of_nonneg_right hN (mul_pos hv hZ).le

end Baseline

section TrialShift

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw expectation)
open SU2WilsonAveragedFiniteEnergy (fixedLaw)
open SU2WilsonAveragedLaplace (relativeDensity_pos)
open SU2WilsonAveragedFixedRoot (fixedWeight relativeDensity_eq_fixedIntegral)
open WilsonRegionalMinimum (integral_root_translate)

private lemma logPartitionShift {ι : Type*} [Fintype ι]
    (f g : C(ι → SU2,ℝ)) (ξ : ι → SU2) :
    let C : C(ι → SU2,ℝ) := ⟨fun u=>Real.exp (-g u),g.continuous.neg.rexp⟩
    (-Real.log ((∫u,Real.exp (-f u))/(∫u,C u)))≤
      ∫u,(f (u*ξ)-g u) ∂(normalizedLaw volume C) := by
  intro C
  let μ := normalizedLaw volume C
  have hξ : Continuous (fun u : ι → SU2 => u*ξ) := continuous_id.mul_const ξ
  have hsub := g.continuous.sub (f.continuous.comp hξ)
  let G : C(ι → SU2,ℝ) := ⟨fun u=>g u-f (u*ξ),hsub⟩
  let F : C(ι → SU2,ℝ) := ⟨fun u=>Real.exp (G u),G.continuous.rexp⟩
  have hC (u : ι → SU2) : 0<C u := Real.exp_pos _
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume C hC
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _=>Set.mem_univ _))
    (integrable_continuous_fun μ G.continuous) (integrable_continuous_fun μ F.continuous)
  change Real.exp (∫u,G u ∂μ)≤∫u,F u ∂μ at hJ
  have hN : (∫u,C u*F u)=(∫u,Real.exp (-f u)) := by
    calc
      _ = ∫u : ι → SU2,Real.exp (-f (fun i=>u i*ξ i)) := by
        apply integral_congr_ae
        filter_upwards [] with u
        change Real.exp (-g u)*Real.exp (g u-f (u*ξ))=Real.exp (-f (u*ξ))
        rw [←Real.exp_add]
        refine congrArg Real.exp ?_
        ring
      _ = _ := integral_root_translate (ι:=ι) ξ (fun u=>Real.exp (-f u))
  have hratio : (∫u,F u ∂μ)=(∫u,Real.exp (-f u))/(∫u,C u) := by
    dsimp only [μ]
    rw [integral_normalizedLaw volume C hC F]
    unfold expectation
    change (∫u,C u*F u)/(∫u,C u)=_
    rw [hN]
  have hlog := Real.log_le_log (Real.exp_pos _) (hJ.trans_eq hratio)
  rw [Real.log_exp] at hlog
  have he (u : ι → SU2) : f (u*ξ)-g u = -G u := by
    change _=-(g u-f (u*ξ))
    ring
  simp_rw [he,integral_neg]
  exact neg_le_neg hlog

/-- A trial translation of every free root preserves its Haar measure.
Jensen compares the generated free energies using the actual posterior at
the initial field, with the translated cost of the entire next field. -/
theorem generatedFreeEnergy_sub_le_shiftedMean (n j : ℕ) (β α : ℝ) (V W : Field n)
    (ξ : NoiseConfig n j) :
    generatedFreeEnergy n j β α V-generatedFreeEnergy n j β α W ≤
      ∫u, (fixedCost n j β α V (u*ξ)-fixedCost n j β α W u) ∂fixedLaw n j β α W := by
  have h := logPartitionShift (ι:=NoiseIndex n j) (fixedCost n j β α V) (fixedCost n j β α W) ξ
  change -Real.log ((∫u,fixedWeight n j β α V u)/(∫u,fixedWeight n j β α W u))≤
    ∫u,(fixedCost n j β α V (u*ξ)-fixedCost n j β α W u) ∂fixedLaw n j β α W at h
  rw [←relativeDensity_eq_fixedIntegral n j β α V,←relativeDensity_eq_fixedIntegral n j β α W,
    Real.log_div (relativeDensity_pos n j β α V).ne' (relativeDensity_pos n j β α W).ne'] at h
  unfold generatedFreeEnergy
  rw [Real.log_div (relativeDensity_pos n j β α V).ne'
    (relativeDensity_pos n j β α 1).ne',Real.log_div (relativeDensity_pos n j β α W).ne'
    (relativeDensity_pos n j β α 1).ne']
  convert h using 1
  ring

end TrialShift

section AngularKernel

open SU2WilsonAveragedKernel (Z)
open SU2WilsonAveragedClassical (relativeKernelCost Z_eq_radial)
open SU2WilsonAveragedHessian (radialZ radialMean hasDerivAt_log_radialZ radialMean_le_one)
open WilsonKernelGlobalJets (relativeKernelCost_fderiv relativeKernelCost_first_bound)

private lemma logZ_derivative_along (s : ℝ) {q : ℍ} (hq : q≠0) (d : ℍ) :
    fderiv ℝ (fun m : ℍ => Real.log (Z s m)) q d =
      (s*radialMean s ‖q‖)*‖q‖⁻¹*⟪q,d⟫_ℝ := by
  have hq0 := norm_ne_zero_iff.mpr hq
  have hnorm := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt (pow_ne_zero 2 hq0)
  have he : (fun m : ℍ => Real.sqrt (‖m‖^2))=(fun m => ‖m‖) :=
    funext (fun m => Real.sqrt_sq (norm_nonneg m))
  have hL : (1/(2*Real.sqrt (‖q‖^2)):ℝ) • (2 • innerSL ℝ q)=‖q‖⁻¹ • innerSL ℝ q := by
    rw [Real.sqrt_sq (norm_nonneg _),two_smul,smul_add,←add_smul]
    congr 1
    field_simp
    norm_num
  rw [he,hL] at hnorm
  have h := (hasDerivAt_log_radialZ s ‖q‖).comp_hasFDerivAt q hnorm
  have hf : ((fun r => Real.log (radialZ s r)) ∘ (fun m : ℍ => ‖m‖))=
      (fun m => Real.log (Z s m)) :=
    funext (fun m => congrArg Real.log (Z_eq_radial s m).symm)
  rw [←hf,h.fderiv,smul_smul]
  rfl

/-- The score of the exact normalized kernel near an aligned mean is
quadratic in the angular displacement budget. The bound also covers
zero and small mean radii, using the global score bound on that part. -/
theorem normalized_kernel_angular_score_le {s R C : ℝ} (hs : 0≤s) (hR : 0≤R)
    (hC : 0≤C) (q d : ℍ) (hq : ‖q-1‖≤R) (hd : ‖d‖≤C*R)
    (hRe : |⟪(1:ℍ),d⟫_ℝ|≤C*R^2) :
    |fderiv ℝ (fun m : ℍ => relativeKernelCost s m 1) q d|≤5*s*C*R^2 := by
  by_cases hn : (1/2:ℝ)≤‖q‖
  · have hqpos : 0<‖q‖ := (by norm_num : (0:ℝ)<1/2).trans_le hn
    have hi : ‖q‖⁻¹≤2 := by
      rw [inv_le_comm₀ hqpos (by norm_num)]
      simpa only [one_div] using hn
    have hrad : 0≤radialMean s ‖q‖ :=
      SU2WilsonAveragedThermalResponse.radialMean_nonneg hs (norm_nonneg _)
    have hμ : s*radialMean s ‖q‖≤s := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (radialMean_le_one s ‖q‖) hs
    have hinner : |⟪q,d⟫_ℝ|≤2*C*R^2 := by
      have h := abs_real_inner_le_norm (q-1) d
      have h' := mul_le_mul hq hd (norm_nonneg d) hR
      calc
        _ = |⟪q-1,d⟫_ℝ+⟪(1:ℍ),d⟫_ℝ| := by rw [←inner_add_left,sub_add_cancel]
        _ ≤ _ := by nlinarith only [abs_add_le ⟪q-1,d⟫_ℝ ⟪(1:ℍ),d⟫_ℝ,h,h',hRe]
    rw [relativeKernelCost_fderiv,add_apply,smul_apply,
      smul_eq_mul,quaternion_one,innerSL_apply_apply,
      logZ_derivative_along s (norm_ne_zero_iff.mp hqpos.ne') d]
    have hnon : 0≤s*radialMean s ‖q‖*‖q‖⁻¹ :=
      mul_nonneg (mul_nonneg hs hrad) (inv_nonneg.mpr hqpos.le)
    apply (abs_add_le _ _).trans
    rw [abs_mul (-s),abs_neg,abs_of_nonneg hs,abs_mul _ ⟪q,d⟫_ℝ,abs_of_nonneg hnon]
    have hbound : s*radialMean s ‖q‖*‖q‖⁻¹≤s*2 := by
      exact (mul_le_mul hμ hi (inv_pos.mpr hqpos).le hs).trans_eq (by ring)
    have hlast := mul_le_mul hbound hinner (abs_nonneg _) (by positivity : 0≤s*2)
    nlinarith only [mul_le_mul_of_nonneg_left hRe hs,hlast]
  · have hr : (1/2:ℝ)≤R := by
      have h := norm_add_le (1-q) q
      rw [sub_add_cancel,norm_one,norm_sub_rev] at h
      linarith only [h,hq,lt_of_not_ge hn]
    have h := (fderiv ℝ (fun m : ℍ => relativeKernelCost s m 1) q).le_opNorm d
    rw [Real.norm_eq_abs] at h
    have hb := relativeKernelCost_first_bound s q 1
    rw [abs_of_nonneg hs] at hb
    apply h.trans
    have h' := mul_le_mul hb hd (norm_nonneg d) (by positivity : 0≤2*s)
    have hh := mul_le_mul_of_nonneg_left hr (show 0≤4*s*C*R by positivity)
    nlinarith only [h',hh,mul_nonneg (mul_nonneg hs hC) (sq_nonneg R)]

end AngularKernel

section Moments

open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedRegional (factorSupport card_factorSupport_le)
open WilsonCurrentSourceGeometry (factorSupport_anchor_distance)
open WilsonHistoryCollarConcentration (pinnedLaw curvedNoiseSourceRate curvedNoiseSourceRate_pos
  selectedPotential continuous_selectedPotential curvedShellBudget pinned_curved_local_exponential_moment)
open WilsonHistoryLocalConfinement (curvedRegularRadius curvedHessianRate)
open WilsonReplicaExterior (curvedChartRate thermalCovarianceAmplitude
  abs_covariance_curved_pinnedLaw_of_fourthMoment)
open WilsonReplicaChart (pathFlagBudget)
open WilsonReplicaPaths (connectionThreshold)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAssembly.Periodic (potential_one)

/-- A fourth-moment budget for cost marks whose full-group value is
bounded by inverse temperature times the local root potential. -/
def entryFourthMoment (C : ℝ) : ℝ :=
  24*(C/curvedNoiseSourceRate 4 0)^4*
    Real.exp ((2*|curvedShellBudget 4 0 0 0|+1)*33)

theorem entry_flat_factor_fourthMoment (n : ℕ) {β C : ℝ} (hβ : 0<β)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (f : FactorIndex n 0) (F : C(NoiseConfig n 0,ℝ))
    (hF : ∀ u, |F u|≤C*β*selectedPotential (factorSupport n 0 f) u) :
    (∫u,(F u)^4 ∂pinnedLaw n 0 β 4 V ∅ 1)≤entryFourthMoment C := by
  let μ := pinnedLaw n 0 β 4 V ∅ 1
  let S := factorSupport n 0 f
  let σ := curvedNoiseSourceRate 4 0
  let H := 2*|curvedShellBudget 4 0 0 0|+1
  let G (u : NoiseConfig n 0) := Real.exp ((β*σ)*selectedPotential S u)
  have hσ : 0<σ := curvedNoiseSourceRate_pos (by norm_num : (0:ℝ)<4) 0
  have hu (u : NoiseConfig n 0) : 0≤selectedPotential S u :=
    sum_nonneg (fun i _ => (potential_bounds (u i)).1)
  have hF4 (u : NoiseConfig n 0) : (F u)^4≤(24*(C/σ)^4)*G u := by
    have hbase := Real.pow_div_factorial_le_exp (β*σ*selectedPotential S u)
      (mul_nonneg (mul_nonneg hβ.le hσ.le) (hu u)) 4
    have hpow := (div_le_iff₀ (by norm_num : 0<(24:ℝ))).mp (by
      simpa only [show Nat.factorial 4=24 by decide,Nat.cast_ofNat] using hbase)
    calc
      _ = |F u|^4 := ((by decide : Even (4:ℕ)).pow_abs _).symm
      _ ≤ (C*β*selectedPotential S u)^4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hF u) 4
      _ = (C/σ)^4*(β*σ*selectedPotential S u)^4 := by
        rw [←mul_pow]; congr 1; field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by
        dsimp only [G]
        ring)
  have hG : (∫u,G u ∂μ)≤Real.exp (H*33) := by
    have hv (p : Plaquette 4 n) : β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V≤0 := by
      have he := WilsonFlatKineticComparison.flat_holonomy V hV p
      rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,he,potential_one,mul_zero]
    have hm := pinned_curved_local_exponential_moment (by norm_num : (0:ℝ)<4) 0 hβ
      (le_refl (0:ℝ)) (le_refl (0:ℝ)) n V hv ∅ 1
      (fun i hi => False.elim (notMem_empty i hi)) S
    apply hm.trans
    apply Real.exp_le_exp.mpr
    have hS : (S.card:ℝ)≤33 := by exact_mod_cast card_factorSupport_le n 0 f
    calc
      _ ≤ H*S.card := mul_le_mul_of_nonneg_right
        (by dsimp only [H]; linarith only [le_abs_self (curvedShellBudget 4 0 0 0)])
        (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by dsimp only [H]; positivity)
  have hc : Continuous G := ((continuous_selectedPotential S).const_mul _).rexp
  have h := integral_mono (μ:=μ)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (F.continuous.pow 4))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hc.const_mul _)) hF4
  change (∫u,(F u)^4 ∂μ)≤_
  apply h.trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hG (by positivity)

/-- Spatial covariance of local cost marks in the actual first
normalized full-Haar law, with a prefactor independent of inverse
temperature. The retained field can have any flat holonomy. -/
theorem entry_flat_factor_covariance (n : ℕ) {β r C : ℝ}
    (hβ : 0<β) (hr : 0<r) (hR : 3*r≤curvedRegularRadius 4 0)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate 4 0≤β)
    (hthreshold : let rate := curvedChartRate 4 0
      connectionThreshold 4 (rate/32) (pathFlagBudget 4 0 rate (r^2/2) 0) 0 0 r 0≤β)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (f g : FactorIndex n 0) (F G : C(NoiseConfig n 0,ℝ))
    (hF : ∀ x y, (∀i∈factorSupport n 0 f,x i=y i) → F x=F y)
    (hG : ∀ x y, (∀i∈factorSupport n 0 g,x i=y i) → G x=G y)
    (hA : ∀ u, |F u|≤C*β*selectedPotential (factorSupport n 0 f) u)
    (hB : ∀ u, |G u|≤C*β*selectedPotential (factorSupport n 0 g) u) :
    |_root_.ProbabilityTheory.covariance F G (pinnedLaw n 0 β 4 V ∅ 1)|≤
      (thermalCovarianceAmplitude 4 0 r 0+2*(1+entryFourthMoment C))*
        Real.exp (-(curvedChartRate 4 0/384)*dist (factorAnchor n 0 f) (factorAnchor n 0 g)) := by
  have hf (f : FactorIndex n 0) (i : NoiseIndex n 0) (hi : i∈factorSupport n 0 f) :
      dist (factorAnchor n 0 f) (origin n 0 i)≤4 := by
    rw [dist_comm]
    exact (factorSupport_anchor_distance n 0 f i hi).trans (by norm_num)
  have hflat (p : Plaquette 4 n) :
      ‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤(0:ℝ) := by
    rw [WilsonFlatKineticComparison.flat_holonomy V hV p]
    simp
  exact abs_covariance_curved_pinnedLaw_of_fourthMoment 0 (by norm_num : (0:ℝ)<4)
    (by norm_num) hr hR le_rfl le_rfl hthermal hthreshold V (θ:=0) le_rfl
    (div_nonneg (WilsonHistoryLocalConfinement.curvedHessianRate_pos
      (by norm_num : (0:ℝ)<4) 0).le (by norm_num)) hflat (by simp)
    ∅ 1 (by simp) (by simp) (factorAnchor n 0 f) (factorAnchor n 0 g) F G
    (fun x y h => hF x y (fun i hi => h i (hf f i hi)))
    (fun x y h => hG x y (fun i hi => h i (hf g i hi)))
    (by unfold entryFourthMoment; positivity)
    (entry_flat_factor_fourthMoment n hβ V hV f F hA)
    (entry_flat_factor_fourthMoment n hβ V hV g G hB)

end Moments

end Mettapedia.QuantumTheory.YangMills.WilsonFlatHolonomyEntropy
