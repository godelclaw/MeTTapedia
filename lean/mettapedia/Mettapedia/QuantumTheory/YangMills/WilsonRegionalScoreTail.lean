/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.DensityTranslationTail
import Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore

/-!
# Regional score tails for the actual averaged Wilson measure

A fixed translation of the free Haar links preserves the full regional
integral. The existing midpoint bound controls its cost at fields in the
annulus for the rows that read the free links. A symmetric log-density
increment thus has a tail under the actual sourced regional law. The older
field, field-dependent kernel normalizers, fixed pins and complete selected
source remain in this law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalScoreTail

open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (mean)
open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open WilsonDyadicGeometry (doubleIndex blockField halfLink)
open StrongCouplingCrossing (Link Plaquette holonomy linkAt)
open SU2WilsonAveragedRegional (touching)
open WilsonGeneratedPeak (current_reflection_annular distanceCost distanceCost_update jointPeakScale reflect reflect_update)
open WilsonKernelSourcedCore (abs_source_reflection sourceValue)
open WilsonRegionalMinimum (currentWeight regionalSource wilsonPrefix wilsonPrefix_pos)
open WilsonConditionalReference (referenceHessianBudget referenceHessianBudget_pos)
open WilsonKineticResponse (sourceRate)
open WilsonWindingRegionalPayment (frozen_rate_hessian_nanobudget)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonCoordinates (quaternion norm_quaternion norm_quaternion_sub_one_sq)
open WilsonActionTaylor (norm_relative_chord)
open WilsonBlockGauge (gaugeFix referenceLift)
open SU2WilsonAveragedClassical (relativeLink meanDefect)
open SU2WilsonAveragedCurvature (relativeLink_le meanDefect_le)
open SU2WilsonAveragedKernel (pairing)

/-- A physical plaquette cap and the outgoing discrepancy at this link's
cell give a pointwise chord bound in the coordinate-tree gauge. -/
theorem rooted_link_chord_le_of_curvature (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (U : Field (doubleIndex n)) (V : Field n)
    (hcurv : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U (linkAt p i)))-1‖ ≤ r)
    (l : Link 4 (doubleIndex n)) :
    ‖quaternion (gaugeFix U l)-quaternion (referenceLift V l)‖ ≤
      69*r+‖mean U (halfLink l)-quaternion (V (halfLink l))‖ := by
  have hc (p : Plaquette 4 (doubleIndex n)) :
      potential (holonomy (fun i => U (linkAt p i))) ≤ r^2/2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hr).mpr (hcurv p)
    rw [norm_quaternion_sub_one_sq] at h
    linarith
  let B := blockField U
  have hl : ‖quaternion (gaugeFix U l)-quaternion (referenceLift B l)‖ ≤ 23*r := by
    have h := relativeLink_le U (by positivity : 0 ≤ r^2/2) hc l
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 23*r)).mp
    rw [← norm_relative_chord, norm_quaternion_sub_one_sq]
    unfold relativeLink at h
    nlinarith only [h, sq_nonneg r]
  have hB (k : Link 4 n) : ‖quaternion (B k)-quaternion (V k)‖ ≤
      46*r+‖mean U k-quaternion (V k)‖ := by
    have hlen : ‖quaternion (B k)-mean U k‖ ≤ 46*r := by
      have h := meanDefect_le U (by positivity : 0 ≤ r^2/2) hc k
      have hm := SU2WilsonAveragedPaths.norm_mean_le U k
      have hm2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr hm
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 46*r)).mp
      rw [norm_sub_sq_real, norm_quaternion]
      change 1^2-2*pairing (B k) (mean U k)+‖mean U k‖^2 ≤ (46*r)^2
      unfold meanDefect at h
      nlinarith only [h, hm2, sq_nonneg r]
    calc
      _ ≤ ‖quaternion (B k)-mean U k‖+‖mean U k-quaternion (V k)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (quaternion (B k)) (mean U k) (quaternion (V k))
      _ ≤ _ := add_le_add hlen le_rfl
  have hL : ‖quaternion (referenceLift B l)-quaternion (referenceLift V l)‖ ≤
      46*r+‖mean U (halfLink l)-quaternion (V (halfLink l))‖ := by
    unfold referenceLift
    split_ifs
    · apply hB
    · simp only [sub_self, norm_zero]
      positivity
  calc
    _ ≤ ‖quaternion (gaugeFix U l)-quaternion (referenceLift B l)‖+
        ‖quaternion (referenceLift B l)-quaternion (referenceLift V l)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (quaternion (gaugeFix U l)) (quaternion (referenceLift B l)) (quaternion (referenceLift V l))
    _ ≤ _ := by linarith only [add_le_add hl hL]

/-- Uniform mean caps specialize the pointwise comparison. -/
theorem rooted_link_chord_le_of_curvature_mean (n : ℕ) {r s : ℝ} (hr : 0 ≤ r)
    (U : Field (doubleIndex n)) (V : Field n)
    (hcurv : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U (linkAt p i)))-1‖ ≤ r)
    (hmean : ∀ k : Link 4 n, ‖mean U k-quaternion (V k)‖ ≤ s)
    (l : Link 4 (doubleIndex n)) :
    ‖quaternion (gaugeFix U l)-quaternion (referenceLift V l)‖ ≤ 69*r+s :=
  (rooted_link_chord_le_of_curvature n hr U V hcurv l).trans (add_le_add le_rfl (hmean _))

private lemma regionalSource_midpoint (n j : ℕ) {s β t : ℝ} (hs : 0 ≤ s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀ U, 0 < A U)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (u w : S → SU2)
    (hann : ∀ l, Sum.inr l ∈ touching n 0 S →
      (3/4:ℝ) ≤ ‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    let F := regionalSource n j s β t A V T S ξ
    (F w)^2 ≤ Real.exp ((jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost u w)*
      F u*F (fun i => reflect (w i) (u i)) := by
  let U := Function.updateFinset ξ S u
  let W := Function.updateFinset ξ S w
  let v : S → SU2 := fun i => reflect (w i) (u i)
  let R := Function.updateFinset ξ S v
  let E := sourceValue n j V T
  let G := currentWeight n s A V
  have hr : (fun i => reflect (W i) (U i)) = R := reflect_update S ξ u w
  have hc := abs_source_reflection n j V T U W
  rw [hr, WilsonGeneratedPeak.distanceCost_update] at hc
  have he : 2*(t*β*E W) ≤ t*β*E U+t*β*E R+
      (40 * |t*β| * referenceHessianBudget)*distanceCost u w := by
    have h := mul_le_mul_of_nonneg_left hc (abs_nonneg (t*β))
    rw [← abs_mul] at h
    have hl := (neg_le_abs ((t*β)*(E U+E R-2*E W))).trans h
    nlinarith only [hl]
  have hd := current_reflection_annular n hs A hA V S ξ u w hann
  change (G W)^2 ≤ Real.exp (jointPeakScale s*distanceCost u w)*G U*G R at hd
  change (Real.exp (t*β*E W)*G W)^2 ≤
    Real.exp ((jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost u w)*
      (Real.exp (t*β*E U)*G U)*(Real.exp (t*β*E R)*G R)
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  apply (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)).trans
  have hG (x : RootConfig n) : 0 < G x :=
    WilsonRegionalMinimum.currentWeight_pos n s A hA V x
  have hC : Real.exp (2*(t*β*E W))*Real.exp (jointPeakScale s*distanceCost u w) ≤
      Real.exp (t*β*E U+t*β*E R+(40 * |t*β| * referenceHessianBudget)*distanceCost u w+
        jointPeakScale s*distanceCost u w) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [he]
  calc
    _ = (Real.exp (2*(t*β*E W))*Real.exp (jointPeakScale s*distanceCost u w))*
        (G U*G R) := by ring
    _ ≤ Real.exp (t*β*E U+t*β*E R+(40 * |t*β| * referenceHessianBudget)*distanceCost u w+
          jointPeakScale s*distanceCost u w)*(G U*G R) :=
      mul_le_mul_of_nonneg_right hC (mul_nonneg (hG _).le (hG _).le)
    _ = _ := by
      rw [show t*β*E U+t*β*E R+(40 * |t*β| * referenceHessianBudget)*distanceCost u w+
          jointPeakScale s*distanceCost u w =
          ((jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost u w)+
            ((t*β*E U)+(t*β*E R)) by ring, Real.exp_add, Real.exp_add]
      ring

/-- Regional tail for a fixed pair of inverse translations, using the
actual full-Haar denominator and an arbitrary measurable event on which
the affected outgoing means are annular. -/
theorem annular_shift_ratio_tail (n j : ℕ) {s β t : ℝ} (hs : 0 ≤ s)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀ U, 0 < A U)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S D : Finset (RootIndex n)) (hD : D ⊆ S) (ξ : RootConfig n) (g : S → SU2)
    (hg : ∀ i : S, (i : RootIndex n) ∉ D → g i = 1)
    {B : Set (S → SU2)} (hB : MeasurableSet B) (gain : ℝ)
    (hann : ∀ w ∈ B, ∀ l, Sum.inr l ∈ touching n 0 D →
      (3/4:ℝ) ≤ ‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    let F := regionalSource n j s β t A V T S ξ
    (∀ w ∈ B, Real.exp (2*gain)*F (fun i => (g i)⁻¹*w i) ≤ F (fun i => g i*w i)) →
    (∫ w in B, F w)/(∫ w, F w) ≤
      Real.exp ((jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost g 1/2-gain) := by
  dsimp only
  let F := regionalSource n j s β t A V T S ξ
  intro hgain
  let φ : (S → SU2) ≃ᵐ (S → SU2) := MeasurableEquiv.piCongrRight
    (fun i => MeasurableEquiv.mulLeft (g i))
  let ψ : (S → SU2) → (S → SU2) := fun w i => (g i)⁻¹*w i
  have hp (w : S → SU2) : 0 < F w := WilsonRegionalMinimum.regionalSource_pos n j s β t A hA V T S ξ w
  have hφ : MeasurePreserving φ volume volume :=
    measurePreserving_pi (fun _ : S => (volume : Measure SU2)) (fun _ => volume)
      (fun i => measurePreserving_mul_left volume (g i))
  refine Mettapedia.ProbabilityTheory.DensityTranslationTail.setIntegral_div_le F
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous)
    hp hφ ψ hB ?_ hgain
  intro w hw
  have hd : distanceCost (φ w) w = distanceCost g 1 := by
    unfold distanceCost
    apply sum_congr rfl
    intro i _
    change potential ((g i*w i)*(w i)⁻¹) = potential (g i*(1:SU2)⁻¹)
    rw [mul_inv_cancel_right, inv_one, mul_one]
  have hr : (fun i => reflect (w i) (φ w i)) = ψ w := by
    funext i
    change w i*(g i*w i)⁻¹*w i = (g i)⁻¹*w i
    simp [mul_inv_rev, ← mul_assoc]
  let W := Function.updateFinset ξ S w
  let z : D → SU2 := fun i => w ⟨i, hD i.property⟩
  let u : D → SU2 := fun i => φ w ⟨i, hD i.property⟩
  have hW : Function.updateFinset W D z = W := by
    funext k
    by_cases hk : k ∈ D
    · simp [W, z, Function.updateFinset, hk, hD hk]
    · simp [Function.updateFinset, hk]
  have hupdate (f : S → SU2) (hf : ∀ i : S, (i : RootIndex n) ∉ D → f i = w i) :
      Function.updateFinset W D (fun i : D => f ⟨i, hD i.property⟩) =
        Function.updateFinset ξ S f := by
    funext k
    by_cases hk : k ∈ D
    · simp [Function.updateFinset, hk, hD hk]
    · by_cases hkS : k ∈ S
      · simp [W, Function.updateFinset, hk, hkS, hf ⟨k, hkS⟩ hk]
      · simp [W, Function.updateFinset, hk, hkS]
  have hU : Function.updateFinset W D u = Function.updateFinset ξ S (φ w) :=
    hupdate (φ w) (fun i hi => by change g i*w i = w i; rw [hg i hi, one_mul])
  have hR : Function.updateFinset W D (fun i => reflect (z i) (u i)) =
      Function.updateFinset ξ S (ψ w) := by
    have h := hupdate (ψ w) (fun i hi => by dsimp [ψ]; rw [hg i hi, inv_one, one_mul])
    simpa only [← hr, z, u] using h
  have hdis : distanceCost u z = distanceCost g 1 := by
    rw [← distanceCost_update D W u z, hU, hW]
    exact (distanceCost_update S ξ (φ w) w).trans hd
  have hAnn : ∀ l, Sum.inr l ∈ touching n 0 D →
      (3/4:ℝ) ≤ ‖mean (rootedSection n V (Function.updateFinset W D z)) l‖ := by
    rw [hW]
    exact hann w hw
  have hm := regionalSource_midpoint n j (β:=β) (t:=t) hs A hA V T D W u z hAnn
  simp only [regionalSource, ContinuousMap.coe_mk, hW, hU, hR, hdis] at hm
  have hcost : 2*((jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost g 1/2) =
      (jointPeakScale s+40 * |t*β| * referenceHessianBudget)*distanceCost g 1 := by ring
  rw [hcost]
  exact hm

/-- The width (4\beta_0) and a complete selected source in its frozen
range give one constant before all volumes, depths and retained data. -/
theorem wilson_annular_shift_ratio_tail (n h j : ℕ) {β₀ β t : ℝ}
    (hβ₀ : 1 ≤ β₀) (hβ : 0 ≤ β) (hβ' : β ≤ β₀)
    (ht : 0 ≤ t) (ht' : t ≤ sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S D : Finset (RootIndex n)) (hD : D ⊆ S) (ξ : RootConfig n) (g : S → SU2)
    (hg : ∀ i : S, (i : RootIndex n) ∉ D → g i = 1)
    {B : Set (S → SU2)} (hB : MeasurableSet B) (gain : ℝ)
    (hann : ∀ w ∈ B, ∀ l, Sum.inr l ∈ touching n 0 D →
      (3/4:ℝ) ≤ ‖mean (rootedSection n V (Function.updateFinset ξ S w)) l‖) :
    let F := regionalSource n j (4*β₀) β t (wilsonPrefix n h β₀) V T S ξ
    (∀ w ∈ B, Real.exp (2*gain)*F (fun i => (g i)⁻¹*w i) ≤ F (fun i => g i*w i)) →
    (∫ w in B, F w)/(∫ w, F w) ≤ Real.exp ((2:ℝ)^97*β₀*distanceCost g 1-gain) := by
  dsimp only
  intro hgain
  have hs : 0 ≤ 4*β₀ := by linarith
  have ha := annular_shift_ratio_tail n j hs _ (wilsonPrefix_pos n h β₀)
    V T S D hD ξ g hg hB gain hann hgain
  apply ha.trans
  apply Real.exp_le_exp.mpr
  have htB := (mul_le_mul_of_nonneg_right ht' referenceHessianBudget_pos.le).trans
    frozen_rate_hessian_nanobudget
  rw [abs_of_nonneg (mul_nonneg ht hβ)]
  have hsrc : 40*(t*β)*referenceHessianBudget ≤ β₀/25000000 := by
    have h := mul_le_mul_of_nonneg_right htB hβ
    nlinarith only [h, hβ']
  have hcoef : (jointPeakScale (4*β₀)+40*(t*β)*referenceHessianBudget)/2 ≤ (2:ℝ)^97*β₀ := by
    unfold jointPeakScale
    norm_num
    linarith only [hβ₀, hsrc]
  have hg := mul_le_mul_of_nonneg_right hcoef (WilsonGeneratedPeak.distanceCost_nonneg g 1)
  linarith only [hg]

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalScoreTail
