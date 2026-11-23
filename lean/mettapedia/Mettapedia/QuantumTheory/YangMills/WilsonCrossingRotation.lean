/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit

/-!
# Coherent crossing rotations of the normalized Wilson kernel

Two ordered paths in a rooted row share the same crossing link. Half
rotations from their two within-cell links put their sum in a form with
a quadratic local defect. The right rotation of the crossing link
uses the within-cell coordinates held fixed in its Haar integration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCrossingRotation

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open WilsonMaxwellBlock (parity)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockIntegration.Thermal (scalar scalar_bounds)
open SU2WilsonAveragedBlock (Field density)
open SU2WilsonAveragedPaths (mean mean_gauge norm_mean_le)
open SU2WilsonAveragedOddRows
open SU2WilsonAveragedKernel (rho rho_frame frame_apply)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

/-- The principal half rotation. The totalized logarithm defines its value
at the antipode as well, where the global estimate uses the full chord. -/
def halfRotation (B : SU2) : SU2 := expChart ((1/2 : ℝ) • logChart B)

@[fun_prop] theorem measurable_halfRotation : Measurable halfRotation := by
  unfold halfRotation
  have hc : Continuous (fun a : Vector => (1/2:ℝ) • a) := by fun_prop
  exact continuous_expChart.measurable.comp (hc.measurable.comp measurable_logChart)

theorem halfRotation_square {B : SU2} (hB : -1 < scalar B) :
    halfRotation B * halfRotation B = B := by
  rw [← pow_two, halfRotation, expChart_half_square, expChart_logChart B hB]

private lemma halfRotation_chord_sq (B : SU2) :
    ‖quaternion (halfRotation B)-1‖^2 ≤ potential B := by
  rw [norm_quaternion_sub_one_sq, halfRotation, potential_expChart, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), SU2WilsonBlockIntegration.Thermal.potential_eq]
  let r := (1/2:ℝ)*‖logChart B‖
  have h0 : 0 ≤ r := by dsimp [r]; positivity
  have hπ : r ≤ Real.pi/2 := by dsimp [r]; linarith only [(norm_logChart_lt_pi B).le]
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [h0, Real.pi_pos], hπ⟩
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg (logChart B))
    (Real.arccos_le_pi _) (norm_logChart_le B)
  rw [Real.cos_arccos (scalar_bounds B).1 (scalar_bounds B).2,
    show ‖logChart B‖=2*r by dsimp [r]; ring, Real.cos_two_mul] at h
  change 2*(1-Real.cos r) ≤ _
  nlinarith only [h, mul_nonneg hcos (sub_nonneg.mpr (Real.cos_le_one r))]

/-- The two paths using the same crossing variable contribute this sum. -/
def pairCenter (A X B : SU2) : ℍ :=
  quaternion A * quaternion X + quaternion X * quaternion B

/-- Keeping the right within-cell leg fixed, rotate the crossing variable. -/
def pairRotate (B g X : SU2) : SU2 :=
  X * (halfRotation B * g * (halfRotation B)⁻¹)

private lemma quat_mul_inv (g : SU2) : quaternion g * quaternion g⁻¹ = 1 := by
  rw [← quaternion_mul, mul_inv_cancel, quaternion_one]

private lemma inv_chord (g : SU2) : ‖quaternion g⁻¹-1‖ = ‖quaternion g-1‖ := by
  calc
    _ = ‖star (quaternion g-1)‖ := by rw [star_sub, star_one ℍ, quaternion_inv_star]
    _ = _ := norm_star _

private lemma transport_sub_le (a b : SU2) (q : ℍ) :
    ‖quaternion a*q*quaternion b⁻¹-q‖ ≤
      (‖quaternion a-1‖+‖quaternion b-1‖)*‖q‖ := by
  rw [show quaternion a*q*quaternion b⁻¹-q =
    (quaternion a-1)*q*quaternion b⁻¹+q*(quaternion b⁻¹-1) by noncomm_ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_quaternion, mul_one, inv_chord]
  ring

private def pairDefect (a b : SU2) (q : ℍ) : ℍ :=
  quaternion a*q*quaternion b⁻¹+quaternion a⁻¹*q*quaternion b-2*q

private lemma pairDefect_norm_le (a b : SU2) (q : ℍ) :
    ‖pairDefect a b q‖ ≤ (‖quaternion a-1‖+‖quaternion b-1‖)^2*‖q‖ := by
  let r := q-quaternion a⁻¹*q*quaternion b
  have he : pairDefect a b q = quaternion a*r*quaternion b⁻¹-r := by
    have h : quaternion a*(quaternion a⁻¹*q*quaternion b)*quaternion b⁻¹=q := by
      rw [← mul_assoc (quaternion a) (quaternion a⁻¹*q) (quaternion b),
        ← mul_assoc (quaternion a) (quaternion a⁻¹) q, quat_mul_inv, one_mul,
        mul_assoc q, quat_mul_inv, mul_one]
    simp only [pairDefect, r, mul_sub, sub_mul, h]
    noncomm_ring
  have hr : ‖r‖ ≤ (‖quaternion a-1‖+‖quaternion b-1‖)*‖q‖ := by
    dsimp only [r]
    rw [norm_sub_rev]
    simpa only [inv_inv, inv_chord] using transport_sub_le a⁻¹ b⁻¹ q
  rw [he]
  refine (transport_sub_le a b r).trans ?_
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)

private lemma pairCenter_recentered {A B a b : SU2} (hA : a*a=A) (hB : b*b=B) (X : SU2) :
    pairCenter A X B =
      2*quaternion (a*X*b)+pairDefect a b (quaternion (a*X*b)) := by
  have h₁ : a*(a*X*b)*b⁻¹ = A*X := by rw [← hA]; group
  have h₂ : a⁻¹*(a*X*b)*b = X*B := by rw [← hB]; group
  simp only [pairCenter, pairDefect, ← quaternion_mul, h₁, h₂]
  abel

private lemma pairRotate_chord (B g X : SU2) :
    ‖quaternion (pairRotate B g X)-quaternion X‖ = ‖quaternion g-1‖ := by
  let b := halfRotation B
  have he : quaternion (pairRotate B g X)-quaternion X =
      quaternion X*quaternion b*(quaternion g-1)*quaternion b⁻¹ := by
    change quaternion (X*(b*g*b⁻¹))-quaternion X = _
    simp only [quaternion_mul]
    have hu : quaternion X*quaternion b*quaternion b⁻¹=quaternion X := by
      rw [mul_assoc, quat_mul_inv, mul_one]
    calc
      _ = quaternion X*(quaternion b*quaternion g*quaternion b⁻¹)-
          quaternion X*quaternion b*quaternion b⁻¹ := by rw [hu]
      _ = _ := by noncomm_ring
  rw [he, norm_mul, norm_mul, norm_mul, norm_quaternion, norm_quaternion,
    norm_quaternion, one_mul, mul_one]
  simp

private lemma pairCenter_coherent_bound (A X B g : SU2) :
    ‖pairCenter A (pairRotate B g X) B-pairCenter A X B * quaternion g‖ ≤
      4*‖quaternion g-1‖ := by
  let Y := quaternion (pairRotate B g X)
  let x := quaternion X
  let z := quaternion g
  have he : pairCenter A (pairRotate B g X) B-pairCenter A X B*z =
      (quaternion A*(Y-x)+(Y-x)*quaternion B)+pairCenter A X B*(1-z) := by
    dsimp only [pairCenter, Y, x]
    noncomm_ring
  have hx : ‖Y-x‖=‖z-1‖ := pairRotate_chord B g X
  have hz : ‖1-z‖=‖z-1‖ := norm_sub_rev _ _
  have hp : ‖pairCenter A X B‖ ≤ 2 := by
    unfold pairCenter
    exact (norm_add_le _ _).trans_eq (by
      simp only [norm_mul, norm_quaternion, one_mul, one_add_one_eq_two])
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h := norm_add_le (quaternion A*(Y-x)) ((Y-x)*quaternion B)
  simp only [norm_mul, norm_quaternion, one_mul, mul_one, hx, hz] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right hp (norm_nonneg (z-1))]

/-- The coherent transport error is quadratic in the within-cell chords,
uniformly over the crossing link and the rotation. The bound holds at
the antipode by the global pair bound. -/
theorem pairCenter_rotate_error_le (A X B g : SU2) :
    ‖pairCenter A (pairRotate B g X) B-pairCenter A X B*quaternion g‖ ≤
      4*‖quaternion g-1‖*(potential A+potential B) := by
  by_cases h : -1 < scalar A ∧ -1 < scalar B
  · let a := halfRotation A
    let b := halfRotation B
    let q := quaternion (a*X*b)
    let c := ‖quaternion a-1‖+‖quaternion b-1‖
    have hA : a*a=A := halfRotation_square h.1
    have hB : b*b=B := halfRotation_square h.2
    have hrotate : quaternion (a*pairRotate B g X*b)=q*quaternion g := by
      rw [← quaternion_mul]
      apply congrArg quaternion
      change a*(X*(b*g*b⁻¹))*b = (a*X*b)*g
      group
    have hdiff :
        pairCenter A (pairRotate B g X) B-pairCenter A X B*quaternion g =
          pairDefect a b (q*(quaternion g-1))-pairDefect a b q*(quaternion g-1) := by
      rw [pairCenter_recentered hA hB (pairRotate B g X), pairCenter_recentered hA hB X, hrotate]
      change 2*(q*quaternion g)+pairDefect a b (q*quaternion g)-
        (2*q+pairDefect a b q)*quaternion g = _
      unfold pairDefect
      noncomm_ring
    have hq : ‖q‖=1 := norm_quaternion _
    have hsq : c^2 ≤ 2*(potential A+potential B) := by
      dsimp only [c, a, b]
      nlinarith only [halfRotation_chord_sq A, halfRotation_chord_sq B,
        sq_nonneg (‖quaternion (halfRotation A)-1‖-‖quaternion (halfRotation B)-1‖)]
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h₁ := pairDefect_norm_le a b (q*(quaternion g-1))
    have h₂ := pairDefect_norm_le a b q
    rw [norm_mul, hq, one_mul] at h₁
    rw [hq, mul_one] at h₂
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hsq (norm_nonneg (quaternion g-1))])
  · have hp : 2 ≤ potential A+potential B := by
      rcases not_and_or.mp h with h | h
      · have hA := le_antisymm (le_of_not_gt h) (scalar_bounds A).1
        rw [SU2WilsonBlockIntegration.Thermal.potential_eq A, hA]
        linarith only [(potential_bounds B).1]
      · have hB := le_antisymm (le_of_not_gt h) (scalar_bounds B).1
        rw [SU2WilsonBlockIntegration.Thermal.potential_eq B, hB]
        linarith only [(potential_bounds A).1]
    refine (pairCenter_coherent_bound A X B g).trans ?_
    nlinarith only [norm_nonneg (quaternion g-1),
      mul_le_mul_of_nonneg_right hp (norm_nonneg (quaternion g-1))]

section Lattice

variable {n : ℕ}

private def isCrossing (e : Link 4 (doubleIndex n)) : Prop := parity e.1 e.2 = 1

private lemma parity_cell (x : Site 4 n) (ε : Cell 4) (μ : Fin 4) :
    parity (cellPoint x ε) μ = ε μ := by
  apply Fin.ext
  change (cellPoint x ε μ).val % 2 = (ε μ).val
  rw [val_cellPoint]
  have h := (ε μ).isLt
  omega

private lemma isCrossing_crossingLink (l : Link 4 n) (ε : CrossingOffset l.2) :
    isCrossing (crossingLink l ε) := by
  simp only [isCrossing, crossingLink, parity_cell, ε.property]

private lemma not_isCrossing_withinLink (l : Link 4 n) (ε : CrossingOffset l.2) :
    ¬ isCrossing (withinLink l ε) := by
  simp [isCrossing, withinLink, parity_cell, withinOffset]

private lemma crossing_next (l : Link 4 n) (ε : CrossingOffset l.2) :
    ((crossingLink l ε).1+step l.2,l.2) = withinLink (l.1+step l.2,l.2) ε := by
  unfold crossingLink withinLink
  rw [cellPoint_step, cellPoint_within_add]

private def withinField (U : Field (doubleIndex n)) : Field (doubleIndex n) :=
  fun e => if isCrossing e then 1 else U e

private lemma coordinateGauge_within (U : Field (doubleIndex n)) :
    coordinateGauge (withinField U) = coordinateGauge U := by
  apply coordinateGauge_congr
  intro e he
  have h : ¬ isCrossing e := by simp [isCrossing, he.1]
  simp [withinField, h]

private lemma gaugeFix_within (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n))
    (he : ¬ isCrossing e) : gaugeFix (withinField U) e = gaugeFix U e := by
  simp only [gaugeFix, gaugeAct, coordinateGauge_within, withinField, he, ite_false]

private def rotationFactor (g : Field n) (W : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : SU2 :=
  let x := e.1+step e.2
  let c := coordinateGauge W x
  let b := halfRotation (gaugeFix W (x,e.2))
  c⁻¹*(b*g (halfLink e)*b⁻¹)*c

private lemma measurable_rotationFactor (g : Field n) (e : Link 4 (doubleIndex n)) :
    Measurable (fun W => rotationFactor g W e) := by
  have hc : Measurable (fun W : Field (doubleIndex n) => coordinateGauge W (e.1+step e.2)) :=
    (WilsonBlockGauge.continuous_coordinateGauge
    (e.1+step e.2)).measurable
  have hb := measurable_halfRotation.comp
    (((continuous_apply (e.1+step e.2,e.2)).comp
      WilsonBlockGauge.continuous_gaugeFix).measurable)
  exact (hc.inv.mul ((hb.mul measurable_const).mul hb.inv)).mul hc

/-- Rotate all fine crossings of a row by the prescribed right rotation
in the half-rotation coordinates. Inside each cell all variables stay fixed. -/
def rotateCrossings (g : Field n) (U : Field (doubleIndex n)) : Field (doubleIndex n) :=
  fun e => if isCrossing e then U e*rotationFactor g (withinField U) e else U e

private lemma coordinateGauge_rotate (g : Field n) (U : Field (doubleIndex n)) :
    coordinateGauge (rotateCrossings g U) = coordinateGauge U := by
  apply coordinateGauge_congr
  intro f hf
  simp [rotateCrossings, isCrossing, hf.1]

private lemma gaugeFix_rotate_noncrossing (g : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) (he : ¬ isCrossing e) :
    gaugeFix (rotateCrossings g U) e = gaugeFix U e := by
  simp only [gaugeFix, gaugeAct, coordinateGauge_rotate, rotateCrossings, he, ite_false]

private lemma gaugeFix_rotate_crossingLink (g : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) (ε : CrossingOffset l.2) :
    gaugeFix (rotateCrossings g U) (crossingLink l ε) =
      pairRotate (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)) (g l)
        (gaugeFix U (crossingLink l ε)) := by
  let e := crossingLink l ε
  let x := e.1+step e.2
  let f : Link 4 (doubleIndex n) := withinLink (l.1+step l.2,l.2) ε
  have hf : (x,e.2)=f := crossing_next l ε
  have hl : halfLink e=l := SU2WilsonAveragedLines.half_crossing l ε
  have hb : gaugeFix (withinField U) f = gaugeFix U f :=
    gaugeFix_within U f (not_isCrossing_withinLink (l.1+step l.2,l.2) ε)
  have hrot : rotateCrossings g U e =
      U e*(coordinateGauge U x)⁻¹*(halfRotation (gaugeFix U f)*g l*
        (halfRotation (gaugeFix U f))⁻¹)*coordinateGauge U x := by
    rw [rotateCrossings, ite_eq_left (isCrossing_crossingLink l ε)]
    change U e*((coordinateGauge (withinField U) x)⁻¹*
      (halfRotation (gaugeFix (withinField U) (x,e.2))*g (halfLink e)*
        (halfRotation (gaugeFix (withinField U) (x,e.2)))⁻¹)*
        coordinateGauge (withinField U) x) = _
    rw [hf, hb, coordinateGauge_within, hl]
    group
  change gaugeFix (rotateCrossings g U) e = pairRotate (gaugeFix U f) (g l) (gaugeFix U e)
  rw [gaugeFix, gaugeAct, coordinateGauge_rotate, hrot, pairRotate]
  change coordinateGauge U e.1 * _ * (coordinateGauge U x)⁻¹ =
    (coordinateGauge U e.1*U e*(coordinateGauge U x)⁻¹) * _
  group

private lemma mean_gaugeFix (U : Field (doubleIndex n)) (l : Link 4 n) :
    mean (gaugeFix U) l = mean U l := by
  simp only [gaugeFix, mean_gauge, coordinateGauge_doubleSite, inv_one, quaternion_one, one_mul, mul_one]

/-- The sum of the two within-cell potentials in each ordered pair, with
the same factor 1/16 as the original normalized row. -/
def withinDefect (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑ ε : CrossingOffset l.2,
    (potential (gaugeFix U (withinLink l ε))+
      potential (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)))

theorem withinDefect_nonneg (U : Field (doubleIndex n)) (l : Link 4 n) :
    0 ≤ withinDefect U l :=
  mul_nonneg (by norm_num) (sum_nonneg (fun _ _ =>
    add_nonneg (potential_bounds _).1 (potential_bounds _).1))

private lemma withinPotential_le (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n))
    (he : ¬ isCrossing e) :
    potential (gaugeFix U e) ≤
      64*∑ p ∈ linkNeighborhood e, potential (holonomy (fun j => U (linkAt p j))) := by
  open SU2WilsonBlockIntegration in
  have h := gaugeFix_relative_local_le length length_conjugate U e
  have hR : referenceLift (blockField U) e = 1 := by
    have hn : ¬ parity e.1 e.2 = 1 := he
    rw [referenceLift, ite_eq_right hn]
  rw [hR, inv_one, mul_one] at h
  simp only [length_sq_potential, ← mul_sum] at h
  linarith only [h]

/-- Only local gauge-invariant Wilson plaquette actions are needed to
bound the within-cell deficit. The two neighborhoods per crossing
link are kept with their multiplicities. -/
theorem withinDefect_le_plaquettes (U : Field (doubleIndex n)) (l : Link 4 n) :
    withinDefect U l ≤
      4*∑ ε : CrossingOffset l.2,
        ((∑ p ∈ linkNeighborhood (withinLink l ε), potential (holonomy (fun j => U (linkAt p j))))+
         (∑ p ∈ linkNeighborhood (withinLink (l.1+step l.2,l.2) ε),
           potential (holonomy (fun j => U (linkAt p j))))) := by
  let E (e : Link 4 (doubleIndex n)) :=
    ∑ p ∈ linkNeighborhood e, potential (holonomy (fun j => U (linkAt p j)))
  have h : (∑ ε : CrossingOffset l.2, (potential (gaugeFix U (withinLink l ε))+
      potential (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)))) ≤
      ∑ ε,64*(E (withinLink l ε)+E (withinLink (l.1+step l.2,l.2) ε)) := by
    apply sum_le_sum
    intro ε _
    rw [mul_add]
    exact add_le_add (withinPotential_le U _ (not_isCrossing_withinLink l ε))
      (withinPotential_le U _ (not_isCrossing_withinLink (l.1+step l.2,l.2) ε))
  unfold withinDefect
  rw [← mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by dsimp [E]; ring)

theorem mean_rotateCrossings_le (g : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    ‖mean (rotateCrossings g U) l-mean U l*quaternion (g l)‖ ≤
      4*‖quaternion (g l)-1‖*withinDefect U l := by
  let A (ε : CrossingOffset l.2) := gaugeFix U (withinLink l ε)
  let B (ε : CrossingOffset l.2) := gaugeFix U (withinLink (l.1+step l.2,l.2) ε)
  let X (ε : CrossingOffset l.2) := gaugeFix U (crossingLink l ε)
  have h₀ : mean U l = (1/16:ℝ) • ∑ ε, pairCenter (A ε) (X ε) (B ε) := by
    rw [← mean_gaugeFix U l, rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent U)]
    rfl
  have h₁ : mean (rotateCrossings g U) l =
      (1/16:ℝ) • ∑ ε, pairCenter (A ε) (pairRotate (B ε) (g l) (X ε)) (B ε) := by
    rw [← mean_gaugeFix (rotateCrossings g U) l,
      rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent _)]
    apply congrArg (fun q : ℍ => (1/16:ℝ) • q)
    apply sum_congr rfl
    intro ε _
    change pairCenter (gaugeFix (rotateCrossings g U) (withinLink l ε))
      (gaugeFix (rotateCrossings g U) (crossingLink l ε))
      (gaugeFix (rotateCrossings g U) (withinLink (l.1+step l.2,l.2) ε)) = _
    rw [gaugeFix_rotate_noncrossing g U _ (not_isCrossing_withinLink l ε),
      gaugeFix_rotate_crossingLink g U l ε,
      gaugeFix_rotate_noncrossing g U _ (not_isCrossing_withinLink (l.1+step l.2,l.2) ε)]
  rw [h₀, h₁, smul_mul_assoc, ← smul_sub, sum_mul, ← sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  have h := sum_le_sum (s := (univ : Finset (CrossingOffset l.2))) (fun ε _ =>
    pairCenter_rotate_error_le (A ε) (X ε) (B ε) (g l))
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  rw [← mul_sum]
  unfold withinDefect
  dsimp [A, B]
  ring

/-- The crossing rotations preserve the full fine product of normalized
Haar measures. Their coefficients use only the held within-cell field. -/
theorem measurePreserving_rotateCrossings (g : Field n) :
    MeasurePreserving (rotateCrossings g) (volume : Measure (Field (doubleIndex n))) volume := by
  let E := Link 4 (doubleIndex n)
  let p (e : E) := ¬ isCrossing e
  let I := Subtype p → SU2
  let C := {e : E // ¬p e} → SU2
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) p
  have hsplit : MeasurePreserving split (volume : Measure (Field (doubleIndex n)))
      ((volume : Measure I).prod (volume : Measure C)) :=
    volume_preserving_piEquivPiSubtypeProd _ p
  let fill (w : I) : Field (doubleIndex n) := fun e => if h : p e then w ⟨e,h⟩ else 1
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro e
    by_cases h : p e
    · simpa only [fill, dite_eq_left h] using (measurable_pi_apply (⟨e,h⟩ : Subtype p))
    · simpa only [fill, dite_eq_right h] using (measurable_const : Measurable (fun _ : I => (1:SU2)))
  let rot (w : I) (c : C) : C := fun e => c e*rotationFactor g (fill w) e.val
  have hrot : Measurable (Function.uncurry rot) := by
    apply measurable_pi_lambda
    intro e
    exact ((measurable_pi_apply e).comp measurable_snd).mul
      ((measurable_rotationFactor g e.val).comp (hfill.comp measurable_fst))
  have hr (w : I) : MeasurePreserving (rot w) (volume : Measure C) volume := by
    exact measurePreserving_pi (fun _ : {e : E // ¬p e} => (volume : Measure SU2))
      (fun _ => volume) (fun e => measurePreserving_mul_right volume (rotationFactor g (fill w) e.val))
  have hprod := (MeasurePreserving.id (volume : Measure I)).skew_product hrot
    (ae_of_all _ fun w => (hr w).map_eq)
  have he : (fun U => split.symm ((split U).1, rot (split U).1 (split U).2)) =
      rotateCrossings g := by
    have hw (U : Field (doubleIndex n)) : fill (split U).1 = withinField U := by
      funext e
      by_cases h : isCrossing e
      · have hp : ¬p e := fun hh => hh h
        simp only [fill, dite_eq_right hp, withinField, ite_eq_left h]
      · have hp : p e := h
        simp only [fill, dite_eq_left hp, withinField, ite_eq_right h]
        rfl
    funext U e
    change (if hp : p e then (split U).1 ⟨e,hp⟩
      else rot (split U).1 (split U).2 ⟨e,hp⟩) = rotateCrossings g U e
    by_cases h : isCrossing e
    · have hp : ¬p e := fun hh => hh h
      simp only [dite_eq_right hp, rot, hw, rotateCrossings, ite_eq_left h]
      rfl
    · have hp : p e := h
      simp only [dite_eq_left hp, rotateCrossings, ite_eq_right h]
      rfl
  rw [← he]
  exact hsplit.symm split |>.comp (hprod.comp hsplit)

open SU2WilsonAveragedFiniteEnergy (logRho_difference_le log_density_eq_sum)

/-- The full normalized row after coherent crossing motion, viewed in the
original output frame. The estimate includes the field-dependent normalizer. -/
theorem logRho_rotateCrossings_le {s : ℝ} (hs : 0 ≤ s) (g V : Field n)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    |Real.log (rho s (mean (rotateCrossings g U) l) (V l*g l))-
      Real.log (rho s (mean U l) (V l))| ≤
      8*s*‖quaternion (g l)-1‖*withinDefect U l := by
  have hframe : rho s (mean (rotateCrossings g U) l) (V l*g l) =
      rho s (mean (rotateCrossings g U) l*quaternion (g l)⁻¹) (V l) := by
    simpa only [frame_apply, one_mul, quaternion_one, mul_inv_cancel_right] using
      (rho_frame s 1 (g l) (V l*g l) (mean (rotateCrossings g U) l)).symm
  have he : ‖mean (rotateCrossings g U) l*quaternion (g l)⁻¹-mean U l‖ =
      ‖mean (rotateCrossings g U) l-mean U l*quaternion (g l)‖ := by
    rw [← show ‖(mean (rotateCrossings g U) l-mean U l*quaternion (g l))*
        quaternion (g l)⁻¹‖ = ‖mean (rotateCrossings g U) l-mean U l*quaternion (g l)‖ by
      rw [norm_mul, norm_quaternion, mul_one]]
    rw [sub_mul, mul_assoc (mean U l), quat_mul_inv, mul_one]
  rw [hframe]
  refine (logRho_difference_le hs _ _ _ _ (norm_mean_le U l)).trans ?_
  rw [sub_self, norm_zero, mul_zero, add_zero, he]
  exact (mul_le_mul_of_nonneg_left (mean_rotateCrossings_le g U l) (by positivity)).trans_eq (by ring)

/-- Sum of the local within-cell defects charged by the prescribed output
rotations, before any probability estimate. -/
def rotationBudget (g : Field n) (U : Field (doubleIndex n)) : ℝ :=
  ∑ l : Link 4 n, ‖quaternion (g l)-1‖*withinDefect U l

theorem logDensity_rotateCrossings_le {s : ℝ} (hs : 0 ≤ s) (g V : Field n)
    (U : Field (doubleIndex n)) :
    |Real.log (density n s (V*g,rotateCrossings g U))-
      Real.log (density n s (V,U))| ≤ 8*s*rotationBudget g U := by
  rw [log_density_eq_sum, log_density_eq_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold rotationBudget
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  exact (logRho_rotateCrossings_le hs g V U l).trans_eq (by ring)

open SU2WilsonAveragedBlock (coarseDensity conditionalLaw density_pos)

/-- Ratio of the two actual normalized lattice kernels after compensation. -/
def rotatedKernelRatio (s : ℝ) (g V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  density n s (V*g,rotateCrossings g U)/density n s (V,U)

theorem rotatedKernelRatio_bounds {s : ℝ} (hs : 0 ≤ s) (g V : Field n)
    (U : Field (doubleIndex n)) :
    Real.exp (-(8*s*rotationBudget g U)) ≤ rotatedKernelRatio s g V U ∧
      rotatedKernelRatio s g V U ≤ Real.exp (8*s*rotationBudget g U) := by
  have hp : 0 < rotatedKernelRatio s g V U := div_pos (density_pos _ _ _) (density_pos _ _ _)
  have he : Real.log (rotatedKernelRatio s g V U) =
      Real.log (density n s (V*g,rotateCrossings g U))-Real.log (density n s (V,U)) :=
    Real.log_div (density_pos _ _ _).ne' (density_pos _ _ _).ne'
  have h : |Real.log (rotatedKernelRatio s g V U)| ≤ 8*s*rotationBudget g U := by
    rw [he]
    exact logDensity_rotateCrossings_le hs g V U
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr h₁
  · simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr h₂

private lemma rotateCrossings_one (U : Field (doubleIndex n)) :
    rotateCrossings (1 : Field n) U = U := by
  funext e
  simp [rotateCrossings, rotationFactor]

private lemma differentiable_logRotatedKernelRatio (s : ℝ) (V : Field n)
    (U : Field (doubleIndex n)) (a : Link 4 n → Vector) :
    Differentiable ℝ (fun t : ℝ => Real.log (rotatedKernelRatio s
      (fun l => expChart (t • a l)) V U)) := by
  let g (t : ℝ) : Field n := fun l => expChart (t • a l)
  let X (t : ℝ) := rotateCrossings (g t) U
  have hX (e : Link 4 (doubleIndex n)) : ContDiff ℝ 2 (fun t => quaternion (X t e)) := by
    dsimp only [X, rotateCrossings]
    by_cases he : isCrossing e
    · simp only [ite_eq_left he, rotationFactor, quaternion_mul]
      have hG := SU2WilsonAveragedHessian.contDiff_expChart (a (halfLink e))
      change ContDiff ℝ 2 (fun t => quaternion (U e) *
        (quaternion (coordinateGauge (withinField U) (e.1+step e.2))⁻¹ *
          (quaternion (halfRotation (gaugeFix (withinField U) (e.1+step e.2,e.2))) *
            quaternion (expChart (t • a (halfLink e))) *
            quaternion (halfRotation (gaugeFix (withinField U) (e.1+step e.2,e.2)))⁻¹) *
          quaternion (coordinateGauge (withinField U) (e.1+step e.2))))
      fun_prop
    · simp only [ite_eq_right he]
      exact contDiff_const
  have hM (l : Link 4 n) : ContDiff ℝ 2 (fun t => mean (X t) l) :=
    SU2WilsonAveragedHessian.contDiff_meanCurve
      (fun ε t => quaternion (SU2WilsonAveragedPaths.path (X t) l ε))
      (SU2WilsonAveragedHessian.contDiff_path X hX l)
  have hρ (l : Link 4 n) :
      Differentiable ℝ (fun t => Real.log (rho s (mean (X t) l) (V l*g t l))) := by
    have hG := SU2WilsonAveragedHessian.contDiff_expChart (a l)
    have hP : ContDiff ℝ 2 (fun t => quaternion (V l*g t l)) := by
      simpa only [g, quaternion_mul] using contDiff_const.mul hG
    have hZ : ContDiff ℝ 2 (fun q : ℍ => Real.log (SU2WilsonAveragedKernel.Z s q)) :=
      ((SU2WilsonAveragedStein.contDiff_Z s).log
        (fun q => (SU2WilsonAveragedKernel.Z_pos s q).ne')).of_le (by simp)
    have he (t : ℝ) : Real.log (rho s (mean (X t) l) (V l*g t l)) =
      s*⟪quaternion (V l*g t l),mean (X t) l⟫_ℝ-
        Real.log (SU2WilsonAveragedKernel.Z s (mean (X t) l)) := by
      have h := SU2WilsonAveragedHessian.negLogRho_eq s (V l*g t l) (mean (X t) l)
      linarith only [h]
    simp_rw [he]
    have hc : ContDiff ℝ 2 (fun _ : ℝ => s) := contDiff_const
    exact ((hc.mul (hP.inner ℝ (hM l))).sub (hZ.comp (hM l))).differentiable (by norm_num)
  change Differentiable ℝ (fun t => Real.log (rotatedKernelRatio s (g t) V U))
  have he (t : ℝ) : Real.log (rotatedKernelRatio s (g t) V U) =
      (∑ l : Link 4 n, Real.log (rho s (mean (X t) l) (V l*g t l)))-
        Real.log (density n s (V,U)) := by
    rw [rotatedKernelRatio, Real.log_div (density_pos _ _ _).ne' (density_pos _ _ _).ne',
      log_density_eq_sum]
    rfl
  simp_rw [he]
  exact (Differentiable.fun_sum (fun l _ => hρ l)).sub (differentiable_const _)

/-- The compensated incoming score is bounded by the local plaquette
defects throughout the full product-Haar law. The older prior and outgoing
score terms are separate in the pinned formula. -/
theorem compensatedKernelScore_abs_le {s : ℝ} (hs : 0 ≤ s) (V : Field n)
    (U : Field (doubleIndex n)) (a : Link 4 n → Vector) :
    |deriv (fun t : ℝ => Real.log (rotatedKernelRatio s
      (fun l => expChart (t • a l)) V U)) 0| ≤
      8*s*∑ l : Link 4 n, ‖a l‖*withinDefect U l := by
  let g (t : ℝ) : Field n := fun l => expChart (t • a l)
  let f (t : ℝ) := Real.log (rotatedKernelRatio s (g t) V U)
  let q (l : Link 4 n) (t : ℝ) := quaternion (g t l)
  have hg : g 0 = 1 := by funext l; simp [g]
  have hf : f 0 = 0 := by
    simp only [f, hg, rotatedKernelRatio, mul_one, rotateCrossings_one,
      div_self (density_pos _ _ _).ne', Real.log_one]
  have hq (l : Link 4 n) : q l 0 = 1 := by simp only [q, hg, Pi.one_apply, quaternion_one]
  have h₁ := ((differentiable_logRotatedKernelRatio s V U a).differentiableAt
    (x := (0:ℝ))).hasDerivAt.tendsto_slope.norm
  have h₂ (l : Link 4 n) : Tendsto (fun t => ‖slope (q l) 0 t‖)
      (𝓝[≠] (0:ℝ)) (𝓝 ‖a l‖) := by
    simpa only [norm_imaginary] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (a l)).tendsto_slope.norm
  have hlim := (tendsto_finsetSum (univ : Finset (Link 4 n))
    (fun l _ => (h₂ l).mul_const (withinDefect U l))).const_mul (8*s)
  rw [← Real.norm_eq_abs]
  change ‖deriv f 0‖ ≤ _
  apply le_of_tendsto_of_tendsto h₁ hlim
  filter_upwards [] with t
  have h : |f t| ≤ 8*s*rotationBudget (g t) U := by
    dsimp only [f]
    rw [rotatedKernelRatio, Real.log_div (density_pos _ _ _).ne' (density_pos _ _ _).ne']
    exact logDensity_rotateCrossings_le hs (g t) V U
  change ‖slope f 0 t‖ ≤ 8*s*∑ l : Link 4 n, ‖slope (q l) 0 t‖*withinDefect U l
  simp only [slope_def_module, sub_zero, hf, hq, norm_smul, Real.norm_eq_abs, q]
  have he : (∑ l : Link 4 n, |t⁻¹| * ‖quaternion (g t l)-1‖*withinDefect U l) =
      |t⁻¹| * rotationBudget (g t) U := by
    rw [rotationBudget, mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

/-- Exact ratio of generated densities under the normalized conditional
law. The older prior response is evaluated at the same crossing rotation
and remains in the integrand. -/
theorem coarseDensity_rotateCrossings_ratio (s : ℝ) (g V : Field n)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀ U, 0 < W U) :
    coarseDensity n s W (V*g)/coarseDensity n s W V =
      ∫ U, (W (rotateCrossings g U)/W U)*rotatedKernelRatio s g V U ∂conditionalLaw n s W V := by
  let d : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U => W U*density n s (V,U), by fun_prop⟩
  have hd (U : Field (doubleIndex n)) : 0 < d U := mul_pos (hW U) (density_pos _ _ _)
  change _ = ∫ U, (W (rotateCrossings g U)/W U)*rotatedKernelRatio s g V U
    ∂WilsonBlockElimination.normalizedLaw volume d
  rw [WilsonBlockElimination.normalizedLaw_eq_tilted_log _ d hd,
    Mettapedia.ProbabilityTheory.ConditionalMoments.integral_tilted_eq_ratio]
  simp_rw [Real.exp_log (hd _)]
  have hf (U : Field (doubleIndex n)) :
      d U*(W (rotateCrossings g U)/W U*rotatedKernelRatio s g V U) =
        W (rotateCrossings g U)*density n s (V*g,rotateCrossings g U) := by
    change (W U*density n s (V,U))*
      (W (rotateCrossings g U)/W U*
        (density n s (V*g,rotateCrossings g U)/density n s (V,U))) = _
    field_simp [(hW U).ne', (density_pos n s (V,U)).ne']
  simp_rw [hf]
  let F (U : Field (doubleIndex n)) := W U*density n s (V*g,U)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hm := measurePreserving_rotateCrossings g
  have hi := integral_map_of_stronglyMeasurable
    (μ := (volume : Measure (Field (doubleIndex n)))) hm.measurable hF.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ U,F U)/(∫ U,d U) = (∫ U,F (rotateCrossings g U))/(∫ U,d U)
  rw [hi]

/-- A repeated lift of the entire rotation has an exact squared mass
cost. Each coarse direction rotates eight distinct fine crossings. -/
theorem rotateCrossings_mass (g : Field n) (U : Field (doubleIndex n)) :
    (∑ e : Link 4 (doubleIndex n),‖quaternion (rotateCrossings g U e)-quaternion (U e)‖^2) =
      8*∑ l : Link 4 n, ‖quaternion (g l)-1‖^2 := by
  have h (e : Link 4 (doubleIndex n)) :
      ‖quaternion (rotateCrossings g U e)-quaternion (U e)‖ =
        SU2WilsonAveragedLines.crossingLift (fun l => ‖quaternion (g l)-1‖) e := by
    by_cases he : parity e.1 e.2 = 1
    · rw [rotateCrossings, isCrossing, ite_eq_left he, SU2WilsonAveragedLines.crossingLift,
        ite_eq_left he]
      let W := withinField U
      let x := e.1+step e.2
      let c := coordinateGauge W x
      let B := gaugeFix W (x,e.2)
      let v := pairRotate B (g (halfLink e)) 1
      have hrot : U e*rotationFactor g W e = (U e*c⁻¹)*v*c := by
        dsimp only [v, pairRotate, rotationFactor, c, B, x]
        group
      have hU : quaternion (U e)=quaternion (U e*c⁻¹)*quaternion c := by
        rw [← quaternion_mul, inv_mul_cancel_right]
      rw [hrot, quaternion_mul, quaternion_mul (U e*c⁻¹) v, hU, show
        quaternion (U e*c⁻¹)*quaternion v*quaternion c-quaternion (U e*c⁻¹)*quaternion c =
        quaternion (U e*c⁻¹)*(quaternion v-1)*quaternion c by noncomm_ring,
        norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]
      simpa only [quaternion_one] using pairRotate_chord B (g (halfLink e)) 1
    · rw [rotateCrossings, isCrossing, ite_eq_right he, SU2WilsonAveragedLines.crossingLift,
        ite_eq_right he, sub_self, norm_zero]
  simp_rw [h]
  exact SU2WilsonAveragedLines.crossingLift_mass _

private lemma gaugeFix_one :
    gaugeFix (1 : Field (doubleIndex n)) = 1 := by
  have hg : coordinateGauge (1 : Field (doubleIndex n)) = 1 :=
    coordinateGauge_eq_one _ (fun _ _ => rfl)
  rw [gaugeFix, hg]
  funext e
  simp [gaugeAct]

private lemma rotateCrossings_identity (g : Field n) (e : Link 4 (doubleIndex n)) :
    rotateCrossings g 1 e = if parity e.1 e.2 = 1 then g (halfLink e) else 1 := by
  have hw : withinField (1 : Field (doubleIndex n)) = 1 := by
    funext e
    simp [withinField]
  have hg : coordinateGauge (1 : Field (doubleIndex n)) = 1 :=
    coordinateGauge_eq_one _ (fun _ _ => rfl)
  simp [rotateCrossings, isCrossing, rotationFactor, hw, hg, gaugeFix_one, halfRotation]

/-- At the unit input all the within-cell defects vanish, and the
compensated incoming kernel is exactly unchanged. -/
theorem rotatedKernelRatio_identity {s : ℝ} (hs : 0 ≤ s) (g V : Field n) :
    rotatedKernelRatio s g V 1 = 1 := by
  have hd (l : Link 4 n) : withinDefect 1 l = 0 := by
    have hp : potential (1:SU2) = 0 := (SU2WilsonAveragedEntropy.potential_zero_iff _).mpr rfl
    simp [withinDefect, gaugeFix_one, hp]
  have hb : rotationBudget g 1 = 0 := by simp [rotationBudget, hd]
  have h := rotatedKernelRatio_bounds hs g V 1
  simp only [hb, mul_zero, neg_zero, Real.exp_zero] at h
  exact le_antisymm h.2 h.1

/-- The older Wilson action can respond even when the compensated incoming
kernel is unchanged. A rotation supported on one row creates an explicit
plaquette with the prescribed nonidentity holonomy. -/
theorem totalAction_rotateCrossings_identity_pos (l : Link 4 n)
    {ν : Fin 4} (hν : l.2 < ν) (w : SU2) (hw : w ≠ 1) :
    0 < SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
      (rotateCrossings (fun k => if k=l then w else 1) 1) := by
  let g : Field n := fun k => if k=l then w else 1
  let b : Cell 4 := Function.update (Function.update 0 l.2 1) ν 1
  have hbμ : b l.2 = 1 := by simp [b, Function.update_of_ne (ne_of_lt hν)]
  have hbν : b ν=1 := by simp [b]
  let ε : CrossingOffset l.2 := ⟨b,hbμ⟩
  let p : Plaquette 4 (doubleIndex n) := (cellPoint l.1 b,⟨(l.2,ν),hν⟩)
  have h0 : rotateCrossings g 1 (linkAt p 0) = w := by
    change rotateCrossings g 1 (crossingLink l ε) = w
    have h : parity (crossingLink l ε).1 (crossingLink l ε).2=1 := isCrossing_crossingLink l ε
    rw [rotateCrossings_identity, ite_eq_left h, SU2WilsonAveragedLines.half_crossing l ε]
    simp [g]
  have hstep : l.1+step ν ≠ l.1 := by
    intro h
    have hh := WilsonKernelGaugeOrbit.noBoth_singleton l.1 (l.1,ν) (Set.mem_singleton l.1)
    exact hh (Set.mem_singleton_iff.mpr h)
  let ε₁ : CrossingOffset ν := ⟨b,hbν⟩
  let k : Link 4 n := (l.1+step ν,l.2)
  let ε₂ : CrossingOffset k.2 := ⟨withinOffset ν ε₁, by
    change Function.update b ν 0 l.2=1
    rw [Function.update_of_ne (ne_of_lt hν), hbμ]⟩
  have h2 : rotateCrossings g 1 (linkAt p 2) = 1 := by
    have hx : linkAt p 2 = crossingLink k ε₂ := by
      change (cellPoint l.1 b+step ν,l.2) = (cellPoint (l.1+step ν) (withinOffset ν ε₁),l.2)
      rw [cellPoint_step, cellPoint_within_add]
    have hk : k ≠ l := fun h => hstep (congrArg Prod.fst h)
    rw [rotateCrossings_identity, hx, SU2WilsonAveragedLines.half_crossing]
    simp [g, hk]
  have hother (e : Link 4 (doubleIndex n)) (he : e.2=ν) : rotateCrossings g 1 e = 1 := by
    have hh : halfLink e ≠ l := fun h => (ne_of_gt hν) (he.symm.trans (congrArg Prod.snd h))
    simp [rotateCrossings_identity, g, hh]
  have h1 : rotateCrossings g 1 (linkAt p 1) = 1 := hother _ rfl
  have h3 : rotateCrossings g 1 (linkAt p 3) = 1 := hother _ rfl
  have hP : holonomy (fun i => rotateCrossings g 1 (linkAt p i))=w := by
    simp only [holonomy, h0, h1, h2, h3, inv_one, mul_one]
  have hp : 0 < potential w :=
    lt_of_le_of_ne (potential_bounds w).1
      (fun he => hw ((SU2WilsonAveragedEntropy.potential_zero_iff _).mp he.symm))
  have hl := SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction
    (doubleIndex n) (rotateCrossings g 1) p
  rw [hP] at hl
  exact hp.trans_le hl

end Lattice

section Pins

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open SU2WilsonAveragedRegional (rootLink rootLink_injective rootSupport mem_rootSupport rootedSection_depends)
open WilsonKernelGaugeOrbit (fillRoots selectedWeight)
open WilsonRegionalMinimum (currentWeight wilsonPrefix wilsonPrefix_pos)
open SU2WilsonAveragedBlock (coarseDensity conditionalLaw)

variable {n : ℕ}

/-- On the current field, two prescriptions of the pins differ by these
right rotations. Free current coordinates contribute the identity. -/
def pinMultiplier (V : Field n) (S : Finset (RootIndex n)) (u u' : RootConfig n) :
    Field (doubleIndex n) :=
  (rootedSection n V u)⁻¹ * rootedSection n V (fillRoots S u' (fun i => u i.val))

theorem rootedSection_fill_mul_pins (V : Field n) (S : Finset (RootIndex n))
    (u u' : RootConfig n) (b : {i : RootIndex n // i ∉ S} → SU2) :
    rootedSection n V (fillRoots S u' b) =
      rootedSection n V (fillRoots S u b)*pinMultiplier V S u u' := by
  funext e
  by_cases h : ∃ i ∈ rootSupport n e, i ∈ S
  · obtain ⟨i,hi,hS⟩ := h
    have hp (j : RootIndex n) (hj : j ∈ rootSupport n e) : j ∈ S := by
      have he := rootLink_injective n
        (((mem_rootSupport n e j).mp hj).trans ((mem_rootSupport n e i).mp hi).symm)
      rwa [he]
    have h₁ := rootedSection_depends n V e (fillRoots S u b) u
      (fun j hj => by simp only [fillRoots, dite_eq_left (hp j hj)])
    have h₂ := rootedSection_depends n V e (fillRoots S u' b) (fillRoots S u' (fun i => u i.val))
      (fun j hj => by simp only [fillRoots, dite_eq_left (hp j hj)])
    simp only [pinMultiplier, Pi.mul_apply, Pi.inv_apply, h₁, h₂]
    group
  · have hp (j : RootIndex n) (hj : j ∈ rootSupport n e) : j ∉ S :=
      fun hS => h ⟨j,hj,hS⟩
    have h₁ := rootedSection_depends n V e (fillRoots S u' b) (fillRoots S u b)
      (fun j hj => by simp only [fillRoots, dite_eq_right (hp j hj)])
    have h₂ := rootedSection_depends n V e (fillRoots S u' (fun i => u i.val)) u
      (fun j hj => by simp only [fillRoots, dite_eq_right (hp j hj)])
    simp only [pinMultiplier, Pi.mul_apply, Pi.inv_apply, h₁, h₂, inv_mul_cancel, mul_one]

/-- The same normalized comparison in the selected weight. The complete
Haar complement, the outgoing factor, and the older prior ratio are
retained. The incoming kernel ratio has the local bound above. -/
theorem selectedWeight_rotateCrossings (s : ℝ)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hW : ∀ X, 0 < W X)
    (V : Field n) (S : Finset (RootIndex n)) (u u' : RootConfig n) :
    selectedWeight n s W V S 1 u' =
      ∫ b : {i : RootIndex n // i ∉ S} → SU2,
        let U := rootedSection n V (fillRoots S u b)
        let g := pinMultiplier V S u u'
        coarseDensity (doubleIndex n) s W U *
          (∫ X, (W (rotateCrossings g X)/W X)*rotatedKernelRatio s g U X
            ∂conditionalLaw (doubleIndex n) s W U) *
          density n s (V,U*g) := by
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [currentWeight, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one,
    rootedSection_fill_mul_pins V S u u' b]
  let U := rootedSection n V (fillRoots S u b)
  let g := pinMultiplier V S u u'
  rw [← coarseDensity_rotateCrossings_ratio s g U W hW]
  change coarseDensity (doubleIndex n) s W (U*g)*density n s (V,U*g) =
    coarseDensity (doubleIndex n) s W U*
      (coarseDensity (doubleIndex n) s W (U*g)/coarseDensity (doubleIndex n) s W U)*
      density n s (V,U*g)
  have hp := SU2WilsonAveragedBlock.coarseDensity_pos (doubleIndex n) s W hW U
  field_simp [hp.ne']

/-- Specialize the compensated pinned formula to the literal Wilson
history, at the same width in the incoming and outgoing rows. -/
theorem wilsonSelectedWeight_rotateCrossings (h : ℕ) (β : ℝ)
    (V : Field n) (S : Finset (RootIndex n)) (u u' : RootConfig n) :
    selectedWeight n (4*β) (wilsonPrefix n h β) V S 1 u' =
      ∫ b : {i : RootIndex n // i ∉ S} → SU2,
        let U := rootedSection n V (fillRoots S u b)
        let g := pinMultiplier V S u u'
        let W := wilsonPrefix n h β
        coarseDensity (doubleIndex n) (4*β) W U *
          (∫ X, (W (rotateCrossings g X)/W X)*rotatedKernelRatio (4*β) g U X
            ∂conditionalLaw (doubleIndex n) (4*β) W U) *
          density n (4*β) (V,U*g) :=
  selectedWeight_rotateCrossings (4*β) (wilsonPrefix n h β) (wilsonPrefix_pos n h β) V S u u'

end Pins

end Mettapedia.QuantumTheory.YangMills.WilsonCrossingRotation
