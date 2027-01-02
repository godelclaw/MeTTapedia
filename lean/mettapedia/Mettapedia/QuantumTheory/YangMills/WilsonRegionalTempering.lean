/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
import Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement

/-!
# Regional tempering of the actual first Wilson step

The selected cost contains bare Wilson plaquettes and complete peak-relative
kernel rows, including their radial normalizers. A small positive source for
this cost is paid by the union of its fine curvature witnesses and the
selected output mismatch rows. The comparison uses the full joint law.

Integrating at any set of held output links gives a literal tempered
partition ratio. The marked sector is small against the tempered divisor,
and the ratio has a bounded second moment under the original separator law,
also with a complete selected integer-path source on the first marginal.

In the fixed-root history the same selected costs are the actual primitive
factors. Fractional tempering retains their finite collars and a fixed
fraction of the aligned confinement, with the inherited plaquettes carried
separately. The older Haar integration can be rooted after inserting the
temper, with an arbitrary rooting reference.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalTempering

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedFiniteEnergy
open SU2WilsonAveragedNormalizer (norm_defect_le_meanDefect)
open SU2WilsonBlockPilot SU2WilsonBlockIntegration WilsonBlockElimination
open WilsonAveragedSmallLarge WilsonKernelGlobalBudget
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open SU2WilsonAssembly.ScaleTwo.TreeGauge (jointSourceScale jointSourceScale_pos)
open SU2WilsonAssembly.Periodic (partitionCost partitionCost_pos)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

abbrev Joint (n : ℕ) := Field n × Field (doubleIndex n)

private lemma continuous_relativeCost {X : Type*} [TopologicalSpace X] (s : ℝ)
    {q : X → ℍ} {v : X → SU2} (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun x => relativeKernelCost s (q x) (v x)) := by
  have hp : Continuous (fun x => ((s,q x),v x)) := (continuous_const.prodMk hq).prodMk hv
  have h := continuous_rho.comp hp
  have hr : Continuous (fun x => rho s (q x) (v x)) := h
  exact (hr.log (fun _ => (rho_pos _ _ _).ne')).neg.add continuous_const

/-- The marked old plaquettes and selected actual output kernel costs.
The peak is the common aligned value and the field-dependent normalizer
remains in each selected term. -/
def selectedCost {n : ℕ} (β : ℝ) (P : Finset (Plaquette 4 (doubleIndex n)))
    (L : Finset (Link 4 n)) : C(Joint n, ℝ) :=
  ⟨fun x => β*(∑q ∈ P, plaquetteAction q x.2) +
      ∑l ∈ L, relativeKernelCost (4*β) (mean x.2 l) (x.1 l), by
    apply Continuous.add
    · have hp : Continuous (fun x : Joint n => ∑q ∈ P, plaquetteAction q x.2) :=
        continuous_finsetSum _ (fun q _ => (plaquetteAction q).continuous.comp continuous_snd)
      exact hp.const_mul β
    · exact continuous_finsetSum _ (fun l _ => continuous_relativeCost _
        ((continuous_mean l).comp continuous_snd) ((continuous_apply l).comp continuous_fst))⟩

lemma selectedCost_nonneg {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n)) (x : Joint n) :
    0 ≤ selectedCost β P L x := by
  apply add_nonneg
  · exact mul_nonneg hβ (sum_nonneg (fun _ _ => by
      rw [plaquetteAction_apply]
      exact (potential_bounds _).1))
  · exact sum_nonneg (fun l _ => (mul_nonneg (by positivity) (softGap_nonneg x.1 x.2 l)).trans
      (relativeKernelCost_local (by positivity : 0 ≤ 4*β) x.1 x.2 l).1)

def temperingRate : ℝ := min (1/4) (jointSourceScale/(1+1048576))

lemma temperingRate_pos : 0 < temperingRate := by
  unfold temperingRate
  exact lt_min (by norm_num) (div_pos jointSourceScale_pos (by norm_num))

/-- The whole selected cost, including the radial normalizer, is paid
by a single union of fine witnesses. No disjointness of rows, plaquettes,
or coarse seed regions is assumed. -/
theorem selectedCost_source_le (n : ℕ) {β t : ℝ} (hβ : 0 < β)
    (ht : 0 ≤ t) (htmax : t ≤ temperingRate)
    (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n)) :
    (∫x, Real.exp (t*selectedCost β P L x) ∂jointLaw n (4*β) (wilsonDensity n β)) ≤
      Real.exp (16*t*L.card + partitionCost*(P ∪ L.biUnion meanCurvatureNeighborhood).card) := by
  let T := P ∪ L.biUnion meanCurvatureNeighborhood
  have ht1 : t ≤ 1/2 := (htmax.trans (min_le_left _ _)).trans (by norm_num)
  have hrate : t*(1+1048576) ≤ jointSourceScale :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 1+1048576)).mp (htmax.trans (min_le_right _ _))
  let G : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => Real.exp (jointSourceScale*β*∑q ∈ T, plaquetteAction q U), by fun_prop⟩
  let μ := jointLaw n (4*β) (wilsonDensity n β)
  let _ : IsProbabilityMeasure μ := jointLaw_probability n _ _ (wilsonDensity_pos n β)
  have ha (x : Joint n) : selectedCost β P L x ≤
      β*(1+1048576)*(∑q ∈ T, plaquetteAction q x.2) + (4*β)*(∑l ∈ L, softGap x.1 x.2 l) := by
    have hpos (q : Plaquette 4 (doubleIndex n)) : 0 ≤ plaquetteAction q x.2 := by
      rw [plaquetteAction_apply]
      exact (potential_bounds _).1
    have hp := sum_le_sum_of_subset_of_nonneg (s := P) (t := T) subset_union_left
      (fun q _ _ => hpos q)
    have hb := sum_le_sum_of_subset_of_nonneg (s := L.biUnion meanCurvatureNeighborhood)
      (t := T) subset_union_right (fun q _ _ => hpos q)
    have hd := meanDefect_set_curvature_le x.2 L
    simp only [← plaquetteAction_apply] at hd
    have hk' (l : Link 4 n) : relativeKernelCost (4*β) (mean x.2 l) (x.1 l) ≤
        (4*β)*softGap x.1 x.2 l + (4*β)*meanDefect x.2 l := by
      have hu := WilsonRegionalNormalization.relativeCost_upper_linear (by positivity : 0 ≤ 4*β)
        (norm_mean_le x.2 l) (x.1 l)
      have h := mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect x.2 l)
        (show 0 ≤ 4*β by positivity)
      unfold softGap
      linarith only [h, hu]
    have hk := sum_le_sum (s := L) (fun l _ => hk' l)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hk
    change β*(∑q ∈ P, plaquetteAction q x.2) + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hp hβ.le, hk,
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (show 0 ≤ 4*β by positivity)]
  let w : Link 4 n → ℝ := fun l => if l ∈ L then t else 0
  have hsum (x : Joint n) : ∑l, w l * softGap x.1 x.2 l = t*(∑l ∈ L, softGap x.1 x.2 l) := by
    simp only [w, ite_mul, zero_mul, sum_ite_mem_eq, mul_sum]
  have hvalue (x : Joint n) : Real.exp (t*selectedCost β P L x) ≤
      Real.exp ((4*β)*(∑l, w l * softGap x.1 x.2 l))*G x.2 := by
    change _ ≤ _ * Real.exp _
    rw [← Real.exp_add, hsum]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ β*(∑q ∈ T, plaquetteAction q x.2) from mul_nonneg hβ.le
        (sum_nonneg (fun _ _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1)))
    linarith only [mul_le_mul_of_nonneg_left (ha x) ht, h]
  have hi := integral_mono (μ := μ)
    (integrable_continuous_fun _ (Real.continuous_exp.comp
      (continuous_const.mul (selectedCost β P L).continuous)))
    (integrable_continuous_fun _ (by unfold softGap; fun_prop)) hvalue
  have hs := jointLaw_weighted_mismatch_source_le n (s := 4*β) (by positivity)
    (wilsonDensity n β) (wilsonDensity_pos n β) G (fun _ => Real.exp_nonneg _) w
    (fun l => by unfold w; split_ifs <;> positivity)
    (fun l => by unfold w; split_ifs <;> linarith only [ht1])
  have hw : (∑l, w l) = t*L.card := by
    simp [w, mul_comm]
  rw [hw] at hs
  rw [← mul_assoc] at hs
  have hg : (∫ U, G U ∂fineLaw n (wilsonDensity n β)) ≤ Real.exp (partitionCost*T.card) := by
    have h : (∫ U, G U ∂fineLaw n (wilsonDensity n β)) ≤ Real.exp ((T.card : ℝ)*partitionCost) :=
      SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T
    simpa only [mul_comm (T.card : ℝ) partitionCost] using h
  apply hi.trans (hs.trans ?_)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)

abbrev markedFaces {n : ℕ} (X : Finset (Site 4 n)) : Finset (Plaquette 4 n) :=
  X ×ˢ (univ : Finset (Plane 4))

/-- The same backward stencils pay any simultaneous selected cell sector.
The coarse and fine masks can both be unions of overlapping regions. -/
theorem selectedCost_lower_of_sector {n : ℕ} {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ)
    (X : Finset (Site 4 n)) (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n))
    (hP : (markedFaces X).biUnion backwardPlaquettes ⊆ P)
    (hL : (markedFaces X).biUnion support ⊆ L) (x : Joint n)
    (hx : 0 < WilsonFieldPartition.sector θ X x.1) :
    β*θ^2*X.card/(8*energyWitnessCost) ≤ selectedCost β P L x := by
  have hψ (q : Plaquette 4 (doubleIndex n)) : 0 ≤ plaquetteAction q x.2 := by
    rw [plaquetteAction_apply]
    exact (potential_bounds _).1
  have hs := WilsonFieldPartition.sector_energy_lower hθ X x.1 hx
  have hw := coarse_energy_selected_le (markedFaces X) x.1 x.2
  have hp := sum_le_sum_of_subset_of_nonneg hP (fun q _ _ => hψ q)
  have hl := sum_le_sum_of_subset_of_nonneg hL (fun l _ _ => softGap_nonneg x.1 x.2 l)
  have hgap := sum_le_sum (s := L) (fun l _ =>
    (relativeKernelCost_local (by positivity : 0 ≤ 4*β) x.1 x.2 l).1)
  rw [← mul_sum] at hgap
  have hc : 256 ≤ energyWitnessCost := by norm_num [energyWitnessCost]
  have hg := sum_nonneg (s := L) (fun l _ => softGap_nonneg x.1 x.2 l)
  have hW : (θ^2/8)*X.card ≤ energyWitnessCost*(∑q ∈ P, plaquetteAction q x.2) +
      (4*energyWitnessCost)*(∑l ∈ L, softGap x.1 x.2 l) := by
    change (θ^2/8)*X.card ≤ ∑p ∈ markedFaces X,
      potential (holonomy (fun i => x.1 (linkAt p i))) at hs
    simp only [← plaquetteAction_apply] at hs hw
    linarith only [hs, hw, mul_le_mul_of_nonneg_left hp energyWitnessCost_pos.le,
      mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1024),
      mul_le_mul_of_nonneg_right hc hg]
  apply (div_le_iff₀ (by positivity [energyWitnessCost_pos] : (0:ℝ) < 8*energyWitnessCost)).mpr
  change _ ≤ (β*(∑q ∈ P, plaquetteAction q x.2) +
    ∑l ∈ L, relativeKernelCost (4*β) (mean x.2 l) (x.1 l)) * (8*energyWitnessCost)
  linarith only [mul_le_mul_of_nonneg_left hW hβ,
    mul_le_mul_of_nonneg_right hgap energyWitnessCost_pos.le]

private abbrev BoundaryJoint (n : ℕ) := Field n × Joint n

open WilsonPinnedIntegral (pinMap average)

/-- Keep the held output links and integrate the other output links and
the entire old field. The unused Haar slots have total mass one. -/
def boundaryMap {n : ℕ} (D : Finset (Link 4 n)) : C(BoundaryJoint n, Joint n) :=
  ⟨fun p : BoundaryJoint n => (pinMap Dᶜ (p.1, p.2.1), p.2.2),
    ((pinMap Dᶜ).continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩

def boundaryWeight {n : ℕ} (D : Finset (Link 4 n)) (W : C(Joint n, ℝ)) : C(Field n, ℝ) :=
  marginal (volume.prod volume) (W.comp (boundaryMap D))

lemma boundaryWeight_pos {n : ℕ} (D : Finset (Link 4 n)) (W : C(Joint n, ℝ))
    (hW : ∀x, 0 < W x) (b : Field n) : 0 < boundaryWeight D W b :=
  marginal_pos _ _ (fun x => hW (boundaryMap D x)) b

/-- Computing the prior first or integrating the outgoing cavity first
produces the same exact separator normalizer. -/
theorem boundaryWeight_eq_average {n : ℕ} (D : Finset (Link 4 n)) (W : C(Joint n, ℝ)) :
    boundaryWeight D W = average (volume : Measure SU2) Dᶜ (marginal volume W) := by
  ext b
  change (∫x : Joint n, W (boundaryMap D (b,x)) ∂(volume.prod volume)) = _
  have hi : Integrable (fun x : Joint n => W (boundaryMap D (b,x))) (volume.prod volume) :=
    integrable_continuous_fun _
      (W.continuous.comp ((boundaryMap D).continuous.comp (continuous_const.prodMk continuous_id)))
  rw [integral_prod _ hi, WilsonPinnedIntegral.average_apply, ← MeasureTheory.volume_pi]
  rfl

def tilt {X : Type*} [TopologicalSpace X] (t : ℝ) (A : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => Real.exp (t*A x), Real.continuous_exp.comp (continuous_const.mul A.continuous)⟩

def boundaryDebit {n : ℕ} (D : Finset (Link 4 n)) (W A : C(Joint n, ℝ))
    (hW : ∀x, 0 < W x) (t : ℝ) : C(Field n, ℝ) :=
  project (volume.prod volume) (W.comp (boundaryMap D)) (fun x => hW (boundaryMap D x))
    ((tilt t A).comp (boundaryMap D))

theorem boundaryDebit_eq_ratio {n : ℕ} (D : Finset (Link 4 n)) (W A : C(Joint n, ℝ))
    (hW : ∀x, 0 < W x) (t : ℝ) (b : Field n) :
    boundaryDebit D W A hW t b = boundaryWeight D (W*tilt t A) b / boundaryWeight D W b := rfl

private lemma integral_boundaryWeight {n : ℕ} (D : Finset (Link 4 n))
    (W : C(Joint n, ℝ)) : (∫b, boundaryWeight D W b) = ∫x, W x ∂(volume.prod volume) := by
  rw [boundaryWeight_eq_average, MeasureTheory.volume_pi, WilsonPinnedIntegral.integral_average,
    ← MeasureTheory.volume_pi, integral_marginal volume volume]

/-- The squared debit is bounded under the actual unchanged selector
law, using its literal untilted density on both sides. -/
theorem boundaryDebit_sq_le {n : ℕ} (D : Finset (Link 4 n)) (W A : C(Joint n, ℝ))
    (hW : ∀x, 0 < W x) (t : ℝ) :
    expectation volume (boundaryWeight D W) ((boundaryDebit D W A hW t)^2) ≤
      expectation (volume.prod volume) W (tilt (2*t) A) := by
  let f := boundaryMap D
  have h := expectation_project_sq_le volume (volume.prod volume) (W.comp f)
    (fun x => hW (f x)) ((tilt t A).comp f)
  have he : W.comp f *((tilt t A).comp f)^2 = (W*tilt (2*t) A).comp f := by
    ext p
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply]
    change W (f p) * Real.exp (t*A (f p))^2 = W (f p) * Real.exp ((2*t)*A (f p))
    rw [pow_two, ← Real.exp_add, show t*A (f p) + t*A (f p) = (2*t)*A (f p) by ring]
  have hn := integral_marginal (volume : Measure (Field n)) (volume.prod volume)
    ((W*tilt (2*t) A).comp f)
  have hd := integral_marginal (volume : Measure (Field n)) (volume.prod volume) (W.comp f)
  change expectation volume (boundaryWeight D W) ((boundaryDebit D W A hW t)^2) ≤ _ at h
  apply h.trans_eq
  change (∫x, (W.comp f *((tilt t A).comp f)^2) x ∂(volume.prod (volume.prod volume))) /
      (∫x, W.comp f x ∂(volume.prod (volume.prod volume))) =
    (∫x, (W*tilt (2*t) A) x ∂(volume.prod volume)) / ∫x, W x ∂(volume.prod volume)
  rw [he, ← hn, ← hd]
  exact congrArg₂ (· / ·) (integral_boundaryWeight D _) (integral_boundaryWeight D _)

/-- A physical first-generated sector is paid after carrying the exact
tempered partition. The original, same-variable conditional divisor
is retained via the explicit debit. `W` may include an actual source. -/
theorem boundary_sector_paid_le {n : ℕ} (D : Finset (Link 4 n))
    {β θ t : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ) (ht : 0 ≤ t)
    (X : Finset (Site 4 n)) (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n))
    (hP : (markedFaces X).biUnion backwardPlaquettes ⊆ P)
    (hL : (markedFaces X).biUnion support ⊆ L)
    (W : C(Joint n, ℝ)) (hW : ∀x, 0 < W x) (b : Field n) :
    let M : C(Joint n, ℝ) := ⟨fun x => WilsonFieldPartition.sector θ X x.1, by fun_prop⟩
    boundaryWeight D (W*M) b / boundaryWeight D W b ≤
      Real.exp (-(t*β*θ^2*X.card/(8*energyWitnessCost))) *
        boundaryDebit D W (selectedCost β P L) hW t b := by
  intro M
  let A := selectedCost β P L
  let q := β*θ^2*X.card/(8*energyWitnessCost)
  let k := Real.exp (-(t*q))
  have hm (x : Joint n) : (W*M) x ≤ k*(W*tilt t A) x := by
    have hmark := WilsonFieldPartition.sector_bounds θ X x.1
    by_cases h : 0 < M x
    · have hq := selectedCost_lower_of_sector hβ hθ X P L hP hL x h
      have hE : 1 ≤ k*Real.exp (t*A x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith only [mul_le_mul_of_nonneg_left hq ht]
      change W x * M x ≤ k*(W x*Real.exp (t*A x))
      calc
        _ ≤ W x * 1 := mul_le_mul_of_nonneg_left hmark.2 (hW x).le
        _ ≤ W x * (k*Real.exp (t*A x)) := mul_le_mul_of_nonneg_left hE (hW x).le
        _ = _ := by ring
    · have hz : M x = 0 := le_antisymm (le_of_not_gt h) hmark.1
      change W x * M x ≤ k*(W x*Real.exp (t*A x))
      rw [hz, mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hW x).le (Real.exp_nonneg _))
  have hnum : boundaryWeight D (W*M) b ≤ k*boundaryWeight D (W*tilt t A) b := by
    change (∫x : Joint n, (W*M) (boundaryMap D (b,x)) ∂(volume.prod volume)) ≤
      k*(∫x : Joint n, (W*tilt t A) (boundaryMap D (b,x)) ∂(volume.prod volume))
    rw [← integral_const_mul]
    have hc : Continuous (fun x : Joint n => boundaryMap D (b,x)) :=
      (boundaryMap D).continuous.comp (continuous_const.prodMk continuous_id)
    exact integral_mono (integrable_continuous_fun _ ((W*M).continuous.comp hc))
      ((integrable_continuous_fun _ ((W*tilt t A).continuous.comp hc)).const_mul _) (fun x => hm _)
  rw [boundaryDebit_eq_ratio]
  change _ ≤ Real.exp (-(t*β*θ^2*X.card/(8*energyWitnessCost))) * _
  have he : t*q = t*β*θ^2*X.card/(8*energyWitnessCost) := by dsimp [q]; ring
  rw [← he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum (boundaryWeight_pos D W hW b).le

def wilsonJoint (n : ℕ) (β : ℝ) : C(Joint n, ℝ) :=
  WilsonKernelTransport.joint volume (kernel n (4*β)) (wilsonDensity n β)

lemma wilsonJoint_pos (n : ℕ) (β : ℝ) (x : Joint n) : 0 < wilsonJoint n β x :=
  WilsonKernelTransport.joint_pos volume (kernel n (4*β)) _ (wilsonDensity_pos n β) x

/-- Retain a selected source of the coarse field in the same actual joint
weight, including its normalization in the distribution of the separator. -/
def wilsonSourcedJoint (n : ℕ) (β : ℝ) (Q : C(Field n, ℝ)) : C(Joint n, ℝ) :=
  wilsonJoint n β * lift (tilt 1 Q)

lemma wilsonSourcedJoint_pos (n : ℕ) (β : ℝ) (Q : C(Field n, ℝ)) (x : Joint n) :
    0 < wilsonSourcedJoint n β Q x := mul_pos (wilsonJoint_pos n β x) (Real.exp_pos _)

private lemma expectation_tilt_le {n : ℕ} (W G F : C(Joint n, ℝ))
    (hW : ∀x, 0 < W x) (hG : ∀x, 1 ≤ G x) (hF : ∀x, 0 ≤ F x) :
    expectation (volume.prod volume) (W*G) F ≤ expectation (volume.prod volume) W (G*F) := by
  let μ : Measure (Joint n) := volume.prod volume
  have hlo : (∫x, W x ∂μ) ≤ ∫x, (W*G) x ∂μ := by
    apply integral_mono (integrable_continuous_fun _ W.continuous)
      (integrable_continuous_fun _ (W*G).continuous)
    intro x
    simpa only [ContinuousMap.mul_apply, mul_one] using mul_le_mul_of_nonneg_left (hG x) (hW x).le
  have hp : 0 ≤ ∫x, (W*(G*F)) x ∂μ := integral_nonneg (fun x =>
    mul_nonneg (hW x).le (mul_nonneg (zero_le_one.trans (hG x)) (hF x)))
  change (∫x, ((W*G)*F) x ∂μ) / (∫x, (W*G) x ∂μ) ≤
    (∫x, (W*(G*F)) x ∂μ) / (∫x, W x ∂μ)
  rw [mul_assoc]
  exact div_le_div_of_nonneg_left hp (partition_pos μ W hW) hlo

/-- The literal separator debit of the first Wilson step has a second
moment under its actual sourced exterior law. The sole extra input is a
second exponential moment for the complete retained source itself. -/
theorem wilsonSourced_boundaryDebit_sq_le (n : ℕ) (D : Finset (Link 4 n))
    {β t H : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (htmax : 4*t ≤ temperingRate) (hH : 0 ≤ H)
    (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n))
    (Q : C(Field n, ℝ)) (hQ : ∀V, 0 ≤ Q V)
    (hsource : (∫V, Real.exp (2*Q V) ∂coarseLaw n (4*β) (wilsonDensity n β)) ≤ Real.exp H) :
    expectation volume (boundaryWeight D (wilsonSourcedJoint n β Q))
      ((boundaryDebit D (wilsonSourcedJoint n β Q) (selectedCost β P L)
        (wilsonSourcedJoint_pos n β Q) t)^2) ≤
      Real.exp (64*t*L.card + partitionCost*(P ∪ L.biUnion meanCurvatureNeighborhood).card + H) := by
  let W := wilsonJoint n β
  let A := selectedCost β P L
  let F := tilt (4*t) A
  let G := lift (tilt 2 Q) (I := Field (doubleIndex n))
  let B : C(Joint n, ℝ) := lift (tilt 1 Q)
  let μ : Measure (Joint n) := volume.prod volume
  let E := 64*t*L.card + partitionCost*(P ∪ L.biUnion meanCurvatureNeighborhood).card
  have hW := wilsonJoint_pos n β
  have hE : 0 ≤ E := by dsimp [E]; positivity [partitionCost_pos]
  have h₁ : expectation μ W F ≤ Real.exp E := by
    rw [← integral_normalizedLaw μ W hW]
    have h := selectedCost_source_le n hβ (show 0 ≤ 4*t by positivity) htmax P L
    change (∫ x, Real.exp ((4*t)*A x) ∂jointLaw n (4*β) (wilsonDensity n β)) ≤ Real.exp E
    simpa only [E, mul_assoc, show (16:ℝ)*4 = 64 by norm_num, ← mul_assoc] using h
  have h₂ : expectation μ W G ≤ Real.exp H := by
    rw [← integral_normalizedLaw μ W hW]
    exact (integral_joint_coarse n (4*β) _ (wilsonDensity_pos n β) (tilt 2 Q)).trans_le hsource
  have hh := boundaryDebit_sq_le D (wilsonSourcedJoint n β Q) A
    (wilsonSourcedJoint_pos n β Q) t
  apply hh.trans
  have hu := expectation_tilt_le W B (tilt (2*t) A) hW
    (fun x => Real.one_le_exp (by simpa using hQ x.1)) (fun _ => Real.exp_nonneg _)
  apply hu.trans
  have hpt (x : Joint n) : (B * tilt (2*t) A) x ≤ ((1/2 : ℝ) • (F+G)) x := by
    have h := sq_nonneg (Real.exp (Q x.1) - Real.exp ((2*t)*A x))
    rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h
    change Real.exp (1*Q x.1)*Real.exp ((2*t)*A x) ≤
      (1/2 : ℝ)*(Real.exp ((4*t)*A x)+Real.exp (2*Q x.1))
    norm_num at h ⊢
    rw [show (2 : ℝ)*(2*t*A x) = 4*t*A x by ring] at h
    nlinarith only [h]
  apply (expectation_mono μ _ _ _ hW hpt).trans
  have hhalf : ((1/2 : ℝ) • (F+G)) = ContinuousMap.const (Joint n) (1/2) * (F+G) := by
    ext x
    rfl
  rw [hhalf, expectation_const_mul, expectation_add]
  have he := h₁.trans (Real.exp_le_exp.mpr (by linarith only [hH] : E ≤ E+H))
  have hg := h₂.trans (Real.exp_le_exp.mpr (by linarith only [hE] : H ≤ E+H))
  change _ ≤ Real.exp (E+H)
  linarith only [he, hg]

open WilsonKineticResponse (sourceRate sourceRate_pos)
open WilsonKineticWinding (integerEnergy integerEnergy_nonneg continuous_integerEnergy)
open WilsonGeneratedSourceEntry (entropy entropy_pos wilsonRate doubled_rate_budget)

/-- The complete integer-path source on the actual first marginal.
The reference path index is independent of the number of kernels. -/
def retainedSource {n : ℕ} (j : ℕ) (β' : ℝ) (T : Finset (Plaquette 4 n)) : C(Field n, ℝ) :=
  ⟨fun V => sourceRate*β'*integerEnergy j T V,
    (continuous_integerEnergy j T).const_mul _⟩

lemma retainedSource_nonneg {n : ℕ} (j : ℕ) {β' : ℝ} (hβ' : 0 ≤ β')
    (T : Finset (Plaquette 4 n)) (V : Field n) : 0 ≤ retainedSource j β' T V :=
  mul_nonneg (mul_nonneg sourceRate_pos.le hβ') (integerEnergy_nonneg j T V)

lemma retainedSource_second_moment (n j : ℕ) {β β' : ℝ} (hβ : 0 < β)
    (hβ' : β' ≤ β) (T : Finset (Plaquette 4 n)) :
    (∫V, Real.exp (2*retainedSource j β' T V) ∂coarseLaw n (4*β) (wilsonDensity n β)) ≤
      Real.exp (entropy*T.card) := by
  let μ := coarseLaw n (4*β) (wilsonDensity n β)
  let _ : IsProbabilityMeasure μ := coarseLaw_probability n _ _ (wilsonDensity_pos n β)
  have hsource (S : Finset (Plaquette 4 n)) :
      (∫U, Real.exp ((wilsonRate/2)*(2*β)*(∑p ∈ S, plaquetteAction p U)) ∂μ) ≤
        Real.exp (entropy*S.card) := by
    rw [show (wilsonRate/2)*(2*β) = wilsonRate*β by ring]
    simpa only [plaquetteAction_apply, entropy, wilsonRate, μ] using
      wilson_coarse_energy_source_le n hβ (le_refl (4*β)) S
  have hi := WilsonKineticWindingSources.reference_source_of_wilson_sources n j μ
    (by positivity : 0 ≤ 2*β) entropy_pos.le doubled_rate_budget hsource T
  apply (integral_mono (μ := μ)
    (integrable_continuous_fun _ (by fun_prop : Continuous (fun V => Real.exp (2*retainedSource j β' T V))))
    (integrable_continuous_fun _ (by fun_prop : Continuous
      (fun V => Real.exp (sourceRate*(2*β)*integerEnergy j T V)))) ?_).trans hi
  intro V
  change Real.exp (2*(sourceRate*β'*integerEnergy j T V)) ≤ _
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hβ'
    (mul_nonneg sourceRate_pos.le (integerEnergy_nonneg j T V))
  linarith only [h]

/-- The sourced separator moment at the calibrated integer-path rate, at
every volume and for arbitrary held output links and selected witnesses. -/
theorem wilson_retainedSource_boundaryDebit_sq_le (n j : ℕ) (D : Finset (Link 4 n))
    {β β' t : ℝ} (hβ : 0 < β) (hβ' : 0 ≤ β') (hβ'β : β' ≤ β)
    (ht : 0 ≤ t) (htmax : 4*t ≤ temperingRate)
    (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n))
    (T : Finset (Plaquette 4 n)) :
    let Q := retainedSource j β' T
    expectation volume (boundaryWeight D (wilsonSourcedJoint n β Q))
      ((boundaryDebit D (wilsonSourcedJoint n β Q) (selectedCost β P L)
        (wilsonSourcedJoint_pos n β Q) t)^2) ≤
      Real.exp (64*t*L.card + partitionCost*(P ∪ L.biUnion meanCurvatureNeighborhood).card +
        entropy*T.card) :=
  wilsonSourced_boundaryDebit_sq_le n D hβ ht htmax
    (by positivity [entropy_pos]) P L (retainedSource j β' T) (retainedSource_nonneg j hβ' T)
    (retainedSource_second_moment n j hβ hβ'β T)

section RootedHistory

open WilsonBlockGauge (gaugeFix)
open SU2WilsonAveragedGauge (mean_gaugeFix)
open SU2WilsonAveragedRooted (RootConfig rootedSection integral_rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig noisePotential)
open SU2WilsonAveragedFixedRoot (fixedRootMap fixedCost)
open SU2WilsonAveragedLaplace (finestField exp_neg_historyCost linkCount)
open SU2WilsonAveragedRegional (FactorIndex factorValue factorSupport factorValue_depends
  fixedCost_eq_sum_factorValue collar collar_matches_factor kernelFactor)
open WilsonHistoryLocalConfinement (fluctuationFactor fluctuationPlaquettes
  fluctuationFactor_nonneg sum_fluctuationFactor_bounds confinementFactor upperCostFactor)

theorem selectedCost_gaugeFix {n : ℕ} (β : ℝ) (P : Finset (Plaquette 4 (doubleIndex n)))
    (L : Finset (Link 4 n)) (V : Field n) (U : Field (doubleIndex n)) :
    selectedCost β P L (V, gaugeFix U) = selectedCost β P L (V, U) := by
  have hg (p : Plaquette 4 (doubleIndex n)) : plaquetteAction p (gaugeFix U) = plaquetteAction p U :=
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p _ U
  simp only [selectedCost, ContinuousMap.coe_mk, mean_gaugeFix, hg]

/-- Root the still-free older variables after tempering, at any fixed current
field and with a freely chosen reference for the root coordinates. -/
theorem sourced_tempered_marginal_rooted (n : ℕ) (β t : ℝ)
    (P : Finset (Plaquette 4 (doubleIndex n))) (L : Finset (Link 4 n))
    (Q : C(Field n, ℝ)) (V R : Field n) :
    let W := wilsonSourcedJoint n β Q * tilt t (selectedCost β P L)
    marginal volume W V = ∫ u : RootConfig n, W (V, rootedSection n R u) := by
  intro W
  let F : C(Field (doubleIndex n), ℝ) :=
    W.comp ⟨fun U => (V, U), continuous_const.prodMk continuous_id⟩
  change (∫ U : Field (doubleIndex n), F U) = ∫ u, F (rootedSection n R u)
  apply integral_rootedSection n R F
  intro U
  have hw : wilsonJoint n β (V, gaugeFix U) = wilsonJoint n β (V, U) := by
    change (SU2WilsonAveragedBlock.wilsonDensity n β) (gaugeFix U) * density n (4*β) (V, gaugeFix U) =
      (SU2WilsonAveragedBlock.wilsonDensity n β) U * density n (4*β) (V, U)
    rw [SU2WilsonAveragedGauge.density_gaugeFix]
    rw [show (SU2WilsonAveragedBlock.wilsonDensity n β) (gaugeFix U) =
      (SU2WilsonAveragedBlock.wilsonDensity n β) U from
      SU2WilsonAssembly.ScaleTwo.fineDensity_gauge n β _ _]
  change W (V, gaugeFix U) = W (V, U)
  simp only [W, wilsonSourcedJoint, ContinuousMap.mul_apply, tilt, lift, ContinuousMap.coe_mk,
    hw, selectedCost_gaugeFix]

/-- Fractional removal of primitive factors of the exact fixed-root cost.
Each strength belongs to a physical factor, including a complete kernel row. -/
def temperedRootCost (n j : ℕ) (β : ℝ) (V : Field n) (a : FactorIndex n j → ℝ)
    (u : NoiseConfig n j) : ℝ :=
  ∑ f, (1 - a f) * factorValue n j β 4 V f u

/-- A common tempering strength on a selected set of history factors. -/
def selectedStrength {n j : ℕ} (S : Finset (FactorIndex n j)) (t : ℝ) : FactorIndex n j → ℝ :=
  fun f => if f ∈ S then t else 0

theorem temperedRootCost_eq (n j : ℕ) (β t : ℝ) (V : Field n)
    (S : Finset (FactorIndex n j)) (u : NoiseConfig n j) :
    temperedRootCost n j β V (selectedStrength S t) u =
      fixedCost n j β 4 V u - t * ∑ f ∈ S, factorValue n j β 4 V f u := by
  rw [fixedCost_eq_sum_factorValue, temperedRootCost]
  simp only [sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, mul_sum, selectedStrength]

/-- Tempering changes coefficients on the same supports, so the exact
conditional cost increment still reads only the primitive collar. -/
theorem temperedRootCost_update_difference (n j : ℕ) (β : ℝ) (V : Field n)
    (a : FactorIndex n j → ℝ) (S : Finset (NoiseIndex n j)) (b c : NoiseConfig n j)
    (hbc : ∀ i ∈ collar n j S, i ∉ S → b i = c i) (x y : S → SU2) :
    temperedRootCost n j β V a (Function.updateFinset b S x) -
        temperedRootCost n j β V a (Function.updateFinset b S y) =
      temperedRootCost n j β V a (Function.updateFinset c S x) -
        temperedRootCost n j β V a (Function.updateFinset c S y) :=
  WilsonPinnedIntegral.sum_increment_updateFinset_of_collar
    (fun f u => (1 - a f) * factorValue n j β 4 V f u) (factorSupport n j)
    (fun f u v h => congrArg (fun r : ℝ => (1 - a f) * r) (factorValue_depends n j β 4 V f u v h))
    S b c (collar_matches_factor n j S b c hbc) x y

/-- The exact inherited face term may be carried separately. The remaining
primitive cost on the whole group retains a fixed fraction of confinement. -/
theorem temperedRootCost_fluctuation_bounds (n j : ℕ) {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ 1)
    (V : Field n) (a : FactorIndex n j → ℝ) (ha : ∀ f, 0 ≤ a f ∧ a f ≤ t)
    (u : NoiseConfig n j) :
    let inherited := ∑ p ∈ univ \ fluctuationPlaquettes n j,
      (1 - a (.inl p)) * factorValue n j β 4 V (.inl p) u
    (1 - t) * (β * (confinementFactor 4 j)⁻¹ * noisePotential n j u) ≤
        temperedRootCost n j β V a u - inherited ∧
      temperedRootCost n j β V a u - inherited ≤ β * upperCostFactor 4 * noisePotential n j u := by
  intro inherited
  have he : temperedRootCost n j β V a u - inherited =
      ∑ f, (1 - a f) * fluctuationFactor n j β 4 V f u := by
    let T := fluctuationPlaquettes n j
    let g (p : Plaquette 4 (scaleIndex n (j+1))) :=
      (1 - a (.inl p)) * factorValue n j β 4 V (.inl p) u
    have hs := sum_sdiff (f := g) (subset_univ T)
    unfold temperedRootCost
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ p, g p) + _ - (∑ p ∈ univ \ T, g p) = _
    rw [← hs]
    have hfilter : (∑ p : Plaquette 4 (scaleIndex n (j+1)),
        (1 - a (.inl p)) * fluctuationFactor n j β 4 V (.inl p) u) = ∑ p ∈ T, g p := by
      simp only [fluctuationFactor, mul_ite, mul_zero, g, T, ← sum_filter,
        filter_mem_eq_inter, univ_inter]
    rw [hfilter]
    simp only [fluctuationFactor, factorValue]
    abel
  rw [he]
  obtain ⟨hl, hu⟩ := sum_fluctuationFactor_bounds hβ (by norm_num : (0 : ℝ) < 4) n j V u
  refine ⟨(mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht)).trans ?_, ?_⟩
  · rw [mul_sum]
    exact sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (ha f).2 1) (fluctuationFactor_nonneg hβ (by norm_num) n j V f u))
  · refine (sum_le_sum (fun f _ => ?_)).trans hu
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 (ha f).1) (fluctuationFactor_nonneg hβ (by norm_num) n j V f u)

/-- The exact finer faces and incoming rows of the two-kernel history. -/
def incomingFactors (n : ℕ) (P : Finset (Plaquette 4 (scaleIndex n 2)))
    (L : Finset (Link 4 (scaleIndex n 1))) : Finset (FactorIndex n 1) :=
  P.disjSum (L.map ⟨Sum.inr, Sum.inr_injective⟩)

theorem sum_incomingFactors_eq_selectedCost (n : ℕ) (β : ℝ) (V : Field n)
    (P : Finset (Plaquette 4 (scaleIndex n 2))) (L : Finset (Link 4 (scaleIndex n 1)))
    (u : NoiseConfig n 1) :
    (∑ f ∈ incomingFactors n P L, factorValue n 1 β 4 V f u) =
      selectedCost β P L
        (finestField n 0 (fixedRootMap n 0 V (u ∘ Sum.inl)), finestField n 1 (fixedRootMap n 1 V u)) := by
  rw [incomingFactors, Finset.sum_disjSum, Finset.sum_map]
  simp only [selectedCost, ContinuousMap.coe_mk, Function.Embedding.coeFn_mk, factorValue,
    SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark, ContinuousMap.comp_apply,
    plaquetteAction_apply, mul_sum]
  rfl

/-- The two normalized kernels and the original Wilson factor agree with the
tempered rooted cost up to the common aligned constant. In particular it
cancels in ratios on any pinned current fiber. -/
theorem exp_neg_temperedIncoming_eq (n : ℕ) (β t : ℝ) (V : Field n)
    (P : Finset (Plaquette 4 (scaleIndex n 2))) (L : Finset (Link 4 (scaleIndex n 1)))
    (u : NoiseConfig n 1) :
    let x : Joint (scaleIndex n 1) :=
      (finestField n 0 (fixedRootMap n 0 V (u ∘ Sum.inl)), finestField n 1 (fixedRootMap n 1 V u))
    Real.exp (-temperedRootCost n 1 β V (selectedStrength (incomingFactors n P L) t) u) =
      (wilsonJoint (scaleIndex n 1) β x * density n (4*β) (V, x.1) /
        (rho (4*β) (1 : ℍ) 1)^linkCount n 1) * Real.exp (t * selectedCost β P L x) := by
  intro x
  have h : temperedRootCost n 1 β V (selectedStrength (incomingFactors n P L) t) u =
      fixedCost n 1 β 4 V u - t * selectedCost β P L x :=
    (temperedRootCost_eq n 1 β t V (incomingFactors n P L) u).trans
      (congrArg (fun c : ℝ => fixedCost n 1 β 4 V u - t * c)
        (sum_incomingFactors_eq_selectedCost n β V P L u))
  rw [h, show -(fixedCost n 1 β 4 V u - t * selectedCost β P L x) =
    -fixedCost n 1 β 4 V u + t * selectedCost β P L x by ring, Real.exp_add]
  apply congrArg (fun r : ℝ => r * Real.exp (t * selectedCost β P L x))
  have he := exp_neg_historyCost n 1 β 4 V (fixedRootMap n 1 V u)
  change Real.exp (-(fixedCost n 1 β 4 V) u) =
    ((SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n 1) β) x.2 *
      (density (scaleIndex n 1) (4*β) x * density n (4*β) (V, x.1))) /
        (rho (4*β) (1 : ℍ) 1)^linkCount n 1 at he
  rw [he]
  change _ = ((SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n 1) β) x.2 *
    density (scaleIndex n 1) (4*β) x) * density n (4*β) (V, x.1) /
      (rho (4*β) (1 : ℍ) 1)^linkCount n 1
  rw [mul_assoc]

end RootedHistory

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalTempering
