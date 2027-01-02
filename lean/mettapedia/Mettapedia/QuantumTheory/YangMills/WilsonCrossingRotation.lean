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

section Contact

/-- The infinitesimal difference between the paired and ordinary right
rotations of a crossing variable. -/
def correctionJet (B : SU2) (z : ℍ) : ℍ :=
  quaternion (halfRotation B)*z*quaternion (halfRotation B)⁻¹-z

theorem correctionJet_norm_le (B : SU2) (z : ℍ) :
    ‖correctionJet B z‖ ≤ 2*‖quaternion (halfRotation B)-1‖*‖z‖ := by
  simpa only [correctionJet, two_mul] using
    transport_sub_le (halfRotation B) (halfRotation B) z

/-- In the direction of the original rotation the adjoint defect is
quadratic. The identity holds also at the totalized half rotation. -/
theorem correctionJet_diagonal (B : SU2) (z : ℍ) :
    2*⟪z,correctionJet B z⟫_ℝ = -‖correctionJet B z‖^2 := by
  have h := norm_sub_sq_real
    (quaternion (halfRotation B)*z*quaternion (halfRotation B)⁻¹) z
  simp only [norm_mul, norm_quaternion, one_mul, mul_one] at h
  unfold correctionJet
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [h, real_inner_comm z (quaternion (halfRotation B)*z*quaternion (halfRotation B)⁻¹)]

/-- The derivative of the pair center in the correction direction. -/
def pairCorrectionJet (A X B : SU2) (z : ℍ) : ℍ :=
  quaternion (A*X)*correctionJet B z+quaternion X*correctionJet B z*quaternion B

theorem pairCorrectionJet_contact_le (A X B V : SU2) (z : ℍ) :
    |⟪quaternion V*z,pairCorrectionJet A X B z⟫_ℝ| ≤
      ‖z‖^2*(12*potential B+2*potential (A*X*V⁻¹)+2*potential (X*B*V⁻¹)) := by
  let d := correctionJet B z
  let c := ‖quaternion (halfRotation B)-1‖
  let u := ‖quaternion (A*X)-quaternion V‖
  let v := ‖quaternion (X*B)-quaternion V‖
  let w := ‖quaternion B-1‖
  have hd : ‖d‖ ≤ 2*c*‖z‖ := correctionJet_norm_le B z
  have hc : c^2 ≤ potential B := halfRotation_chord_sq B
  have hu : u^2 = 2*potential (A*X*V⁻¹) := by
    have h := norm_quaternion_sub_one_sq (A*X*V⁻¹)
    have he : quaternion (A*X*V⁻¹)-1 =
        (quaternion (A*X)-quaternion V)*quaternion V⁻¹ := by
      rw [sub_mul, quat_mul_inv, ← quaternion_mul]
    rw [he, norm_mul, norm_quaternion, mul_one] at h
    exact h
  have hv : v^2 = 2*potential (X*B*V⁻¹) := by
    have h := norm_quaternion_sub_one_sq (X*B*V⁻¹)
    have he : quaternion (X*B*V⁻¹)-1 =
        (quaternion (X*B)-quaternion V)*quaternion V⁻¹ := by
      rw [sub_mul, quat_mul_inv, ← quaternion_mul]
    rw [he, norm_mul, norm_quaternion, mul_one] at h
    exact h
  have hw : w^2 = 2*potential B := norm_quaternion_sub_one_sq B
  let r := pairCorrectionJet A X B z - (2:ℝ) • (quaternion V*d)
  have he : r = (quaternion (A*X)-quaternion V)*d+
      (quaternion (X*B)-quaternion V)*d+
      quaternion X*(d*(quaternion B-1)-(quaternion B-1)*d) := by
    simp only [r, pairCorrectionJet, d, quaternion_mul, two_smul]
    noncomm_ring
  have hr : ‖r‖ ≤ ‖d‖*(u+v+2*w) := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h₁ := norm_add_le ((quaternion (A*X)-quaternion V)*d)
      ((quaternion (X*B)-quaternion V)*d)
    have h₂ := norm_sub_le (d*(quaternion B-1)) ((quaternion B-1)*d)
    simp only [norm_mul, norm_quaternion, one_mul] at h₁ h₂ ⊢
    change ‖(quaternion (A*X)-quaternion V)*d+(quaternion (X*B)-quaternion V)*d‖ +
      ‖d*(quaternion B-1)-(quaternion B-1)*d‖ ≤ _
    change _ ≤ u*‖d‖+v*‖d‖ at h₁
    change _ ≤ ‖d‖*w+w*‖d‖ at h₂
    linarith only [h₁,h₂]
  have hlead : ⟪quaternion V*z,(2:ℝ) • (quaternion V*d)⟫_ℝ = -‖d‖^2 := by
    rw [inner_smul_right]
    have h := (quaternionLeft V).inner_map_map z d
    rw [quaternionLeft_apply, quaternionLeft_apply] at h
    simpa only [h] using correctionJet_diagonal B z
  have hi : |⟪quaternion V*z,r⟫_ℝ| ≤ ‖z‖*(‖d‖*(u+v+2*w)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_quaternion, one_mul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have hsum : pairCorrectionJet A X B z = (2:ℝ) • (quaternion V*d)+r := by
    dsimp [r]
    abel
  rw [hsum, inner_add_right, hlead]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (sq_nonneg ‖d‖)]
  refine (add_le_add_right hi _).trans ?_
  have hds : ‖d‖^2 ≤ (2*c*‖z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hmul : ‖z‖*(‖d‖*(u+v+2*w)) ≤ ‖z‖*(2*c*‖z‖*(u+v+2*w)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by dsimp [u,v,w]; positivity))
      (norm_nonneg _)
  have hpoly : 4*c^2+2*c*(u+v+2*w) ≤
      12*potential B+2*potential (A*X*V⁻¹)+2*potential (X*B*V⁻¹) := by
    nlinarith only [sq_nonneg (c-u), sq_nonneg (c-v), sq_nonneg (c-w), hc, hu, hv, hw]
  calc
    _ ≤ (2*c*‖z‖)^2+‖z‖*(2*c*‖z‖*(u+v+2*w)) := add_le_add hds hmul
    _ = ‖z‖^2*(4*c^2+2*c*(u+v+2*w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)

end Contact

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

/-- The eight offsets of a row enumerate exactly its crossing links. -/
def crossingRowEquiv (l : Link 4 n) :
    CrossingOffset l.2 ≃ {e : Link 4 (doubleIndex n) // parity e.1 e.2 = 1 ∧ halfLink e = l} := by
  refine Equiv.ofBijective (fun ε => ⟨crossingLink l ε,
    isCrossing_crossingLink l ε, SU2WilsonAveragedLines.half_crossing l ε⟩) ⟨?_,?_⟩
  · intro ε ε' h
    have hx : cellPoint l.1 ε.val = cellPoint l.1 ε'.val :=
      congrArg (fun e : {e : Link 4 (doubleIndex n) //
        parity e.1 e.2 = 1 ∧ halfLink e = l} => e.val.1) h
    have hsite : (l.1,ε.val) = (l.1,ε'.val) := (cellPoint_bijective 4 n).1 hx
    exact Subtype.ext (congrArg Prod.snd hsite)
  · rintro ⟨e,he,hl⟩
    obtain ⟨⟨x,ε⟩,hx⟩ := (cellEquiv 4 n).surjective e.1
    change cellPoint x ε = e.1 at hx
    have hε : ε e.2 = 1 := by rw [← parity_cell x ε e.2, hx]; exact he
    have hxl : (x,e.2) = l := by
      calc
        _ = halfLink (cellPoint x ε,e.2) := (halfLink_cellPoint x ε e.2).symm
        _ = l := by rw [hx]; exact hl
    cases hxl
    refine ⟨⟨ε,hε⟩, Subtype.ext ?_⟩
    exact Prod.ext hx rfl

@[simp] theorem crossingRowEquiv_apply_val (l : Link 4 n) (ε : CrossingOffset l.2) :
    (crossingRowEquiv l ε).val = crossingLink l ε := rfl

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

theorem mean_gaugeFix (U : Field (doubleIndex n)) (l : Link 4 n) :
    mean (gaugeFix U) l = mean U l := by
  simp only [gaugeFix, mean_gauge, coordinateGauge_doubleSite, inv_one, quaternion_one, one_mul, mul_one]

/-- The sum of the two within-cell potentials in each ordered pair, with
the same factor 1/16 as the original normalized row. -/
def withinDefect (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑ ε : CrossingOffset l.2,
    (potential (gaugeFix U (withinLink l ε))+
      potential (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)))

@[fun_prop] theorem continuous_withinDefect (l : Link 4 n) :
    Continuous (fun U : Field (doubleIndex n) => withinDefect U l) := by
  have hp (e : Link 4 (doubleIndex n)) :
      Continuous (fun U : Field (doubleIndex n) => potential (gaugeFix U e)) := by
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re]
    exact continuous_const.sub (Quaternion.continuous_re.comp (continuous_quaternion.comp
      ((continuous_apply e).comp WilsonBlockGauge.continuous_gaugeFix)))
  unfold withinDefect
  have h := continuous_finsetSum (univ : Finset (CrossingOffset l.2)) fun ε _ =>
    (hp (withinLink l ε)).add (hp (withinLink (l.1+step l.2,l.2) ε))
  exact h.const_mul (1/16:ℝ)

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

private def crossingRightMul (r : Field (doubleIndex n) → Link 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) : Field (doubleIndex n) :=
  fun e => if isCrossing e then U e*r (withinField U) e else U e

private lemma withinField_crossingRightMul
    (r : Field (doubleIndex n) → Link 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) :
    withinField (crossingRightMul r U) = withinField U := by
  funext e
  by_cases h : isCrossing e <;> simp [withinField, crossingRightMul, h]

private lemma measurePreserving_crossingRightMul
    (r : Field (doubleIndex n) → Link 4 (doubleIndex n) → SU2)
    (hm : ∀ e, Measurable (fun W => r W e)) :
    MeasurePreserving (crossingRightMul r) (volume : Measure (Field (doubleIndex n))) volume := by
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
  let rot (w : I) (c : C) : C := fun e => c e*r (fill w) e.val
  have hrot : Measurable (Function.uncurry rot) := by
    apply measurable_pi_lambda
    intro e
    exact ((measurable_pi_apply e).comp measurable_snd).mul
      ((hm e.val).comp (hfill.comp measurable_fst))
  have hr (w : I) : MeasurePreserving (rot w) (volume : Measure C) volume := by
    exact measurePreserving_pi (fun _ : {e : E // ¬p e} => (volume : Measure SU2))
      (fun _ => volume) (fun e => measurePreserving_mul_right volume (r (fill w) e.val))
  have hprod := (MeasurePreserving.id (volume : Measure I)).skew_product hrot
    (ae_of_all _ fun w => (hr w).map_eq)
  have he : (fun U => split.symm ((split U).1, rot (split U).1 (split U).2)) =
      crossingRightMul r := by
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
      else rot (split U).1 (split U).2 ⟨e,hp⟩) = crossingRightMul r U e
    by_cases h : isCrossing e
    · have hp : ¬p e := fun hh => hh h
      simp only [dite_eq_right hp, rot, hw, crossingRightMul, ite_eq_left h]
      rfl
    · have hp : p e := h
      simp only [dite_eq_left hp, crossingRightMul, ite_eq_right h]
      rfl
  rw [← he]
  exact hsplit.symm split |>.comp (hprod.comp hsplit)

/-- The crossing rotations preserve the full fine product of normalized
Haar measures. Their coefficients use only the held within-cell field. -/
theorem measurePreserving_rotateCrossings (g : Field n) :
    MeasurePreserving (rotateCrossings g) (volume : Measure (Field (doubleIndex n))) volume :=
  measurePreserving_crossingRightMul (rotationFactor g) (measurable_rotationFactor g)

private def crossingRightMulEquiv
    (r : Field (doubleIndex n) → Link 4 (doubleIndex n) → SU2)
    (hm : ∀ e, Measurable (fun W => r W e)) :
    Field (doubleIndex n) ≃ᵐ Field (doubleIndex n) where
  toFun := crossingRightMul r
  invFun := crossingRightMul (fun W e => (r W e)⁻¹)
  left_inv U := by
    funext e
    by_cases h : isCrossing e
    · simp only [crossingRightMul, ite_eq_left h, withinField_crossingRightMul,
        mul_inv_cancel_right]
    · simp [crossingRightMul, h]
  right_inv U := by
    funext e
    by_cases h : isCrossing e
    · simp only [crossingRightMul, ite_eq_left h, withinField_crossingRightMul, inv_mul_cancel_right]
    · simp [crossingRightMul, h]
  measurable_toFun := (measurePreserving_crossingRightMul r hm).measurable
  measurable_invFun := (measurePreserving_crossingRightMul _ (fun e => (hm e).inv)).measurable

/-- The right translation of a crossing in the frame of its held head leg. -/
def correctionMultiplier (B g : SU2) : SU2 :=
  g⁻¹*halfRotation B*g*(halfRotation B)⁻¹

@[simp] theorem correctionMultiplier_one (B : SU2) : correctionMultiplier B 1 = 1 := by
  simp [correctionMultiplier]

private lemma correctionMultiplier_chord_le (B g : SU2) :
    ‖quaternion (correctionMultiplier B g)-1‖ ≤ 2*‖quaternion g-1‖ := by
  let b := halfRotation B
  have he : quaternion (correctionMultiplier B g)-1 =
      quaternion g⁻¹*(quaternion b*(quaternion g-1)-(quaternion g-1)*quaternion b)*quaternion b⁻¹ := by
    have h : quaternion g⁻¹*(quaternion g*quaternion b)*quaternion b⁻¹ = 1 := by
      rw [← quaternion_mul, ← quaternion_mul, ← quaternion_mul,
        show g⁻¹*(g*b)*b⁻¹=1 by group, quaternion_one]
    rw [show correctionMultiplier B g = g⁻¹*b*g*b⁻¹ from rfl]
    simp only [quaternion_mul]
    rw [show quaternion b*(quaternion g-1)-(quaternion g-1)*quaternion b =
      quaternion b*quaternion g-quaternion g*quaternion b by noncomm_ring]
    rw [mul_sub, sub_mul, h, mul_assoc (quaternion g⁻¹) (quaternion b)]
  rw [he, norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]
  simpa only [norm_mul, norm_quaternion, one_mul, mul_one, two_mul] using
    norm_sub_le (quaternion b*(quaternion g-1)) ((quaternion g-1)*quaternion b)

private def correctionFactor (g : Field n) (W : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : SU2 :=
  let x := e.1 + step e.2
  let c := coordinateGauge W x
  c⁻¹*correctionMultiplier (gaugeFix W (x,e.2)) (g (halfLink e))*c

private lemma measurable_correctionFactor (g : Field n) (e : Link 4 (doubleIndex n)) :
    Measurable (fun W => correctionFactor g W e) := by
  have hc : Measurable (fun W : Field (doubleIndex n) => coordinateGauge W (e.1+step e.2)) :=
    (WilsonBlockGauge.continuous_coordinateGauge (e.1+step e.2)).measurable
  have hb := measurable_halfRotation.comp
    (((continuous_apply (e.1+step e.2,e.2)).comp
      WilsonBlockGauge.continuous_gaugeFix).measurable)
  have hg : Measurable (fun _ : Field (doubleIndex n) => g (halfLink e)) := measurable_const
  exact (hc.inv.mul (((hg.inv.mul hb).mul hg).mul hb.inv)).mul hc

/-- The relative motion between the paired and ordinary right rotations.
It fixes the within-cell field and acts through a group commutator on each
crossing link in rooted coordinates. -/
def correctCrossings (g : Field n) : Field (doubleIndex n) ≃ᵐ Field (doubleIndex n) :=
  crossingRightMulEquiv (correctionFactor g) (measurable_correctionFactor g)

theorem measurePreserving_correctCrossings (g : Field n) :
    MeasurePreserving (correctCrossings g) (volume : Measure (Field (doubleIndex n))) volume :=
  measurePreserving_crossingRightMul (correctionFactor g) (measurable_correctionFactor g)

@[simp] theorem correctCrossings_one (U : Field (doubleIndex n)) :
    correctCrossings (1 : Field n) U = U := by
  funext e
  change crossingRightMul (correctionFactor (1 : Field n)) U e = U e
  by_cases h : isCrossing e <;> simp [crossingRightMul, correctionFactor, h]

theorem coordinateGauge_correct (g : Field n) (U : Field (doubleIndex n)) :
    coordinateGauge (correctCrossings g U) = coordinateGauge U := by
  apply coordinateGauge_congr
  intro f hf
  change crossingRightMul (correctionFactor g) U f = U f
  simp [crossingRightMul, isCrossing, hf.1]

private lemma gaugeFix_correct_noncrossing (g : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) (he : ¬ isCrossing e) :
    gaugeFix (correctCrossings g U) e = gaugeFix U e := by
  simp only [gaugeFix, gaugeAct, coordinateGauge_correct]
  change _*crossingRightMul (correctionFactor g) U e*_ = _
  rw [crossingRightMul, ite_eq_right he]

theorem gaugeFix_correct_crossingLink (g : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) (ε : CrossingOffset l.2) :
    gaugeFix (correctCrossings g U) (crossingLink l ε) =
      gaugeFix U (crossingLink l ε)*
        correctionMultiplier (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)) (g l) := by
  let e := crossingLink l ε
  let x := e.1+step e.2
  let f := withinLink (l.1+step l.2,l.2) ε
  have hf : (x,e.2)=f := crossing_next l ε
  have hl : halfLink e=l := SU2WilsonAveragedLines.half_crossing l ε
  have hb : gaugeFix (withinField U) f = gaugeFix U f :=
    gaugeFix_within U f (not_isCrossing_withinLink (l.1+step l.2,l.2) ε)
  change gaugeFix (correctCrossings g U) e = gaugeFix U e*_
  simp only [gaugeFix, gaugeAct, coordinateGauge_correct]
  change coordinateGauge U e.1*crossingRightMul (correctionFactor g) U e*
    (coordinateGauge U x)⁻¹ = (coordinateGauge U e.1*U e*(coordinateGauge U x)⁻¹)*
      correctionMultiplier (gaugeFix U f) (g l)
  rw [crossingRightMul, ite_eq_left (isCrossing_crossingLink l ε), correctionFactor,
    coordinateGauge_within, hf, hb, hl]
  dsimp only [x]
  group

/-- The two held legs of a row are fixed by the crossing correction. -/
theorem gaugeFix_correct_withinLink (g : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) (ε : CrossingOffset l.2) :
    gaugeFix (correctCrossings g U) (withinLink l ε) = gaugeFix U (withinLink l ε) :=
  gaugeFix_correct_noncrossing g U _ (not_isCrossing_withinLink l ε)

private lemma correctionMultiplier_jet (B : SU2) (a : Vector) :
    HasDerivAt (fun t : ℝ => quaternion (correctionMultiplier B (expChart (t • a))))
      (correctionJet B (imaginary a)) 0 := by
  let h := SU2WilsonAveragedHessian.hasDerivAt_expChart a
  have hh := ((h.star.mul_const (quaternion (halfRotation B))).fun_mul h).mul_const
    (quaternion (halfRotation B)⁻¹)
  simp only [zero_smul, expChart_zero, quaternion_one, star_one, mul_one, one_mul,
    SU2WilsonAveragedHessian.imaginary_star, neg_mul] at hh
  have he : (-(imaginary a*quaternion (halfRotation B))+
      quaternion (halfRotation B)*imaginary a)*quaternion (halfRotation B)⁻¹ =
      correctionJet B (imaginary a) := by
    rw [add_mul, neg_mul, mul_assoc (imaginary a), quat_mul_inv, mul_one, correctionJet, sub_eq_add_neg]
    abel
  rw [he] at hh
  simpa only [correctionMultiplier, quaternion_mul, quaternion_inv_star] using hh

/-- The same Haar correction used as a curve of older fields. -/
def correctionCurve (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (t : ℝ) : Field (doubleIndex n) :=
  correctCrossings (fun l => expChart (t • a l)) U

@[simp] theorem correctionCurve_zero (U : Field (doubleIndex n)) (a : Link 4 n → Vector) :
    correctionCurve U a 0 = U := by
  have h : (fun l => expChart ((0:ℝ) • a l)) = (1 : Field n) := by funext l; simp
  rw [correctionCurve, h, correctCrossings_one]

private lemma crossing_head_noncrossing (e : Link 4 (doubleIndex n)) (he : isCrossing e) :
    ¬ isCrossing (e.1+step e.2,e.2) := by
  obtain ⟨⟨x,ε⟩,hx⟩ := (cellEquiv 4 n).surjective e.1
  change cellPoint x ε = e.1 at hx
  have hε : ε e.2 = 1 := by rw [← parity_cell x ε e.2, hx]; exact he
  let l : Link 4 n := (x,e.2)
  let i : CrossingOffset l.2 := ⟨ε,hε⟩
  have hh : crossingLink l i = e := Prod.ext hx rfl
  rw [← hh]
  change ¬ isCrossing ((crossingLink l i).1+step l.2,l.2)
  rw [crossing_next]
  exact not_isCrossing_withinLink _ _

/-- The Wilson potential of the held head leg of a crossing. -/
def correctionLegPotential (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n)) : ℝ :=
  if isCrossing e then potential (gaugeFix U (e.1+step e.2,e.2)) else 0

theorem correctionLegPotential_nonneg (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n)) :
    0 ≤ correctionLegPotential U e := by
  by_cases h : isCrossing e
  · simp only [correctionLegPotential, ite_eq_left h]
    exact (potential_bounds _).1
  · simp [correctionLegPotential, h]

theorem correctionLegPotential_le_two (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n)) :
    correctionLegPotential U e ≤ 2 := by
  by_cases h : isCrossing e
  · simp only [correctionLegPotential, ite_eq_left h]
    exact (potential_bounds _).2
  · simp [correctionLegPotential, h]

theorem correctionLegPotential_le_plaquettes (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    correctionLegPotential U e ≤ 64*∑ p ∈ linkNeighborhood (e.1+step e.2,e.2),
      potential (holonomy (fun j => U (linkAt p j))) := by
  by_cases h : isCrossing e
  · simpa only [correctionLegPotential, ite_eq_left h] using
      withinPotential_le U (e.1+step e.2,e.2) (crossing_head_noncrossing e h)
  · rw [correctionLegPotential, ite_eq_right h]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (potential_bounds _).1)

private lemma correctionCurve_quaternion (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) (he : isCrossing e) (t : ℝ) :
    quaternion (correctionCurve U a t e) =
      quaternion (U e*(coordinateGauge U (e.1+step e.2))⁻¹)*
      quaternion (correctionMultiplier (gaugeFix U (e.1+step e.2,e.2))
        (expChart (t • a (halfLink e))))*quaternion (coordinateGauge U (e.1+step e.2)) := by
  change quaternion (crossingRightMul (correctionFactor (fun l => expChart (t • a l))) U e) = _
  rw [crossingRightMul, ite_eq_left he, correctionFactor, coordinateGauge_within,
    gaugeFix_within U _ (crossing_head_noncrossing e he), ← quaternion_mul, ← quaternion_mul]
  refine congrArg quaternion ?_
  group

theorem contDiff_correctionMultiplier (B : SU2) (a : Vector) :
    ContDiff ℝ 2 (fun t : ℝ => quaternion (correctionMultiplier B (expChart (t • a)))) := by
  let b := halfRotation B
  have hg := SU2WilsonAveragedHessian.contDiff_expChart a
  have hgi : ContDiff ℝ 2 (fun t : ℝ => star (quaternion (expChart (t • a)))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hg
  have hk := ((hgi.mul (contDiff_const (c := quaternion b))).mul hg).mul
    (contDiff_const (c := quaternion b⁻¹))
  simpa only [correctionMultiplier, quaternion_mul, quaternion_inv_star, b] using hk

theorem contDiff_correctionCurve (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) :
    ContDiff ℝ 2 (fun t : ℝ => quaternion (correctionCurve U a t e)) := by
  by_cases h : isCrossing e
  · let c := coordinateGauge U (e.1+step e.2)
    have hk := contDiff_correctionMultiplier (gaugeFix U (e.1+step e.2,e.2)) (a (halfLink e))
    rw [show (fun t : ℝ => quaternion (correctionCurve U a t e)) = _
      from funext (correctionCurve_quaternion U a e h)]
    exact ((contDiff_const (c := quaternion (U e*c⁻¹))).mul hk).mul
      (contDiff_const (c := quaternion c))
  · change ContDiff ℝ 2 (fun t : ℝ =>
      quaternion (crossingRightMul (correctionFactor (fun l => expChart (t • a l))) U e))
    simp only [crossingRightMul, ite_eq_right h]
    exact contDiff_const

/-- The ambient quaternion tangent of the older physical field. -/
def correctionTangent (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) : ℍ :=
  deriv (fun t : ℝ => quaternion (correctionCurve U a t e)) 0

private lemma correctionTangent_crossing (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) (he : isCrossing e) :
    correctionTangent U a e =
      quaternion (U e*(coordinateGauge U (e.1+step e.2))⁻¹)*
      correctionJet (gaugeFix U (e.1+step e.2,e.2)) (imaginary (a (halfLink e)))*
        quaternion (coordinateGauge U (e.1+step e.2)) := by
  rw [correctionTangent, funext (correctionCurve_quaternion U a e he)]
  exact (((correctionMultiplier_jet (gaugeFix U (e.1+step e.2,e.2)) (a (halfLink e))).const_mul
    (quaternion (U e*(coordinateGauge U (e.1+step e.2))⁻¹))).mul_const
      (quaternion (coordinateGauge U (e.1+step e.2)))).deriv

theorem correctionTangent_norm_le (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) :
    ‖correctionTangent U a e‖ ≤ 2*Real.sqrt (correctionLegPotential U e)*
      SU2WilsonAveragedLines.crossingLift (fun l => ‖a l‖) e := by
  by_cases he : isCrossing e
  · rw [correctionTangent_crossing U a e he, norm_mul, norm_mul, norm_quaternion,
      norm_quaternion, one_mul, mul_one, correctionLegPotential, ite_eq_left he,
      SU2WilsonAveragedLines.crossingLift, ite_eq_left (show parity e.1 e.2 = 1 from he)]
    refine (correctionJet_norm_le _ _).trans ?_
    rw [norm_imaginary]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _)
    exact Real.le_sqrt_of_sq_le (halfRotation_chord_sq _)
  · simp only [correctionTangent, correctionCurve, correctCrossings, crossingRightMulEquiv,
      crossingRightMul, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ite_eq_right he,
      deriv_const, norm_zero, correctionLegPotential, Real.sqrt_zero, mul_zero, zero_mul, le_refl]

theorem correctionTangent_inner_zero (U : Field (doubleIndex n)) (a : Link 4 n → Vector)
    (e : Link 4 (doubleIndex n)) :
    ⟪correctionTangent U a e,quaternion (U e)⟫_ℝ = 0 := by
  let f (t : ℝ) := quaternion (correctionCurve U a t e)
  have h : HasDerivAt f (correctionTangent U a e) 0 :=
    ((contDiff_correctionCurve U a e).differentiable (by norm_num) 0).hasDerivAt
  have he : (fun t => ⟪f t,f t⟫_ℝ) = fun _ => (1:ℝ) := by
    funext t
    simp only [real_inner_self_eq_norm_sq, f, norm_quaternion, one_pow]
  have hd := h.inner ℝ h
  rw [he] at hd
  have hzero := hd.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [f, correctionCurve_zero] at hzero
  linarith only [hzero, real_inner_comm (correctionTangent U a e) (quaternion (U e))]

theorem measurable_correctionTangent (a : Link 4 n → Vector) (e : Link 4 (doubleIndex n)) :
    Measurable (fun U : Field (doubleIndex n) => correctionTangent U a e) := by
  by_cases he : isCrossing e
  · let x := e.1+step e.2
    have hc : Measurable (fun U : Field (doubleIndex n) => coordinateGauge U x) :=
      (WilsonBlockGauge.continuous_coordinateGauge x).measurable
    have hb := continuous_quaternion.measurable.comp
      (measurable_halfRotation.comp
        (((continuous_apply (x,e.2)).comp WilsonBlockGauge.continuous_gaugeFix).measurable))
    have hb' := continuous_quaternion.measurable.comp
      ((measurable_halfRotation.comp (((continuous_apply (x,e.2)).comp
        WilsonBlockGauge.continuous_gaugeFix).measurable)).inv)
    have hU := continuous_quaternion.measurable.comp ((measurable_pi_apply e).mul hc.inv)
    have hz : Measurable (fun _ : Field (doubleIndex n) => imaginary (a (halfLink e))) :=
      measurable_const
    simp only [correctionTangent_crossing _ _ _ he, correctionJet]
    exact (hU.mul (((hb.mul hz).mul hb').sub hz)).mul (continuous_quaternion.measurable.comp hc)
  · simp only [correctionTangent, correctionCurve, correctCrossings, crossingRightMulEquiv,
      crossingRightMul, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ite_eq_right he, deriv_const]
    exact measurable_const

private lemma mean_correctCrossings (g : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    mean (correctCrossings g U) l = (1/16 : ℝ) • ∑ ε : CrossingOffset l.2,
      let B := gaugeFix U (withinLink (l.1+step l.2,l.2) ε)
      pairCenter (gaugeFix U (withinLink l ε))
        (gaugeFix U (crossingLink l ε)*correctionMultiplier B (g l)) B := by
  rw [← mean_gaugeFix (correctCrossings g U) l, rooted_mean_eq_crossing_sum _
    (gaugeFix_idempotent _)]
  apply congrArg (fun q : ℍ => (1/16:ℝ) • q)
  apply sum_congr rfl
  intro ε _
  change pairCenter (gaugeFix (correctCrossings g U) (withinLink l ε))
    (gaugeFix (correctCrossings g U) (crossingLink l ε))
    (gaugeFix (correctCrossings g U) (withinLink (l.1+step l.2,l.2) ε)) = _
  rw [gaugeFix_correct_noncrossing g U _ (not_isCrossing_withinLink l ε),
    gaugeFix_correct_noncrossing g U _ (not_isCrossing_withinLink (l.1+step l.2,l.2) ε),
    gaugeFix_correct_crossingLink]

/-- Retain the within-cell links and the crossings of one coarse row. -/
def crossingRowField (U : Field (doubleIndex n)) (l : Link 4 n) : Field (doubleIndex n) :=
  fun e => if isCrossing e ∧ halfLink e ≠ l then 1 else U e

theorem mean_crossingRowField (U : Field (doubleIndex n)) (l : Link 4 n) :
    mean (crossingRowField U l) l = mean U l := by
  have hn (e : Link 4 (doubleIndex n)) (he : ¬ isCrossing e) : crossingRowField U l e = U e := by
    simp [crossingRowField, he]
  have hc : coordinateGauge (crossingRowField U l) = coordinateGauge U := by
    apply coordinateGauge_congr
    intro e he
    exact hn e (by simp [isCrossing, he.1])
  have hg (e : Link 4 (doubleIndex n)) (he : crossingRowField U l e = U e) :
      gaugeFix (crossingRowField U l) e = gaugeFix U e := by
    simp only [gaugeFix, gaugeAct, hc, he]
  rw [← mean_gaugeFix (crossingRowField U l) l, ← mean_gaugeFix U l,
    rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent _),
    rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent _)]
  apply congrArg (fun q : ℍ => (1/16:ℝ) • q)
  apply sum_congr rfl
  intro ε _
  rw [hg _ (hn _ (not_isCrossing_withinLink l ε)),
    hg _ (hn _ (not_isCrossing_withinLink (l.1+step l.2,l.2) ε)), hg]
  simp only [crossingRowField, SU2WilsonAveragedLines.half_crossing, ne_self_iff_false, and_false, ite_false]

/-- At fixed within-cell links the two adjacent normalized kernels
factor over individual crossing rows. Each row factor retains its
field-dependent kernel normalizer. -/
theorem density_factor_crossingRows (s : ℝ) (U : Field n) (X : Field (doubleIndex n))
    (Y : Field (doubleIndex (doubleIndex n))) :
    density (doubleIndex n) s (X,Y)*density n s (U,X) =
      (∏ e ∈ univ.filter (fun e : Link 4 (doubleIndex n) => parity e.1 e.2 ≠ 1),
        rho s (mean Y e) (X e)) *
      ∏ l : Link 4 n,
        (∏ e ∈ univ.filter (fun e : Link 4 (doubleIndex n) => parity e.1 e.2 = 1 ∧ halfLink e = l),
          rho s (mean Y e) (X e)) * rho s (mean (crossingRowField X l) l) (U l) := by
  let E := Link 4 (doubleIndex n)
  let F (e : E) := rho s (mean Y e) (X e)
  let C : Finset E := univ.filter (fun e => parity e.1 e.2 = 1)
  let D : Finset E := univ.filter (fun e => parity e.1 e.2 ≠ 1)
  have hprod : (∏ e : E, F e) = (∏ e ∈ D,F e)*(∏ e ∈ C,F e) := by
    simpa only [D, C, not_not] using
      (prod_filter_mul_prod_filter_not (univ : Finset E) (fun e => parity e.1 e.2 ≠ 1) F).symm
  have hrows : (∏ e ∈ C,F e) =
      ∏ l : Link 4 n,∏ e ∈ C.filter (fun e => halfLink e = l),F e := by
    symm
    exact prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) F
  have hrows' : (∏ e ∈ C,F e) = ∏ l : Link 4 n,
      ∏ e ∈ univ.filter (fun e : E => parity e.1 e.2 = 1 ∧ halfLink e = l),F e := by
    refine hrows.trans (prod_congr rfl fun l _ => ?_)
    apply prod_congr
    · ext e
      simp [C]
    · intro e _
      rfl
  change (∏ e : E,F e)*(∏ l : Link 4 n,rho s (mean X l) (U l)) =
    (∏ e ∈ D,F e)*∏ l : Link 4 n,
      (∏ e ∈ univ.filter (fun e : E => parity e.1 e.2 = 1 ∧ halfLink e = l),F e)*
        rho s (mean (crossingRowField X l) l) (U l)
  rw [hprod, hrows', mul_assoc, prod_mul_distrib]
  simp only [mean_crossingRowField]

/-- The rowwise pin error, including dispersion of the sixteen paths
as well as mismatch of the retained link to their mean. -/
def pinDefect (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  1-SU2WilsonAveragedKernel.pairing (V l) (mean U l)

@[fun_prop] theorem continuous_pinDefect (l : Link 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n) => pinDefect p.1 p.2 l) := by
  unfold pinDefect SU2WilsonAveragedKernel.pairing
  fun_prop

theorem pinDefect_le_meanDefect_add_softGap (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    pinDefect V U l ≤
      SU2WilsonAveragedClassical.meanDefect U l+SU2WilsonAveragedCurvature.softGap V U l := by
  unfold pinDefect SU2WilsonAveragedCurvature.softGap
  linarith only [SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l]

private lemma relative_potential (V X : SU2) :
    potential (X*V⁻¹) = 1-⟪quaternion V,quaternion X⟫_ℝ := by
  calc
    _ = 1-⟪quaternion X,quaternion V⟫_ℝ := by
      rw [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re,
        quaternion_mul, quaternion_inv_star, Quaternion.inner_def]
    _ = _ := by linarith only [real_inner_comm (quaternion V) (quaternion X)]

theorem pinDefect_eq_pair_sum (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    pinDefect V U l = (1/16:ℝ)*∑ ε : CrossingOffset l.2,
      let X := gaugeFix U (crossingLink l ε)
      (potential (gaugeFix U (withinLink l ε)*X*(V l)⁻¹)+
        potential (X*gaugeFix U (withinLink (l.1+step l.2,l.2) ε)*(V l)⁻¹)) := by
  rw [pinDefect, SU2WilsonAveragedKernel.pairing, ← mean_gaugeFix U l,
    rooted_mean_eq_crossing_sum _ (gaugeFix_idempotent U), inner_smul_right]
  simp only [inner_sum, relative_potential, quaternion_mul, inner_add_right, sum_add_distrib,
    sum_sub_distrib, sum_const, card_univ, card_crossingOffset, nsmul_eq_mul]
  norm_num
  ring

theorem pinDefect_nonneg (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    0 ≤ pinDefect V U l := by
  rw [pinDefect_eq_pair_sum]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    add_nonneg (potential_bounds _).1 (potential_bounds _).1)

/-- The incoming contribution to the negative log score for an actual
right rotation of the retained links. Its normalizer is independent of
the retained rotation. -/
def incomingPinScore (s : ℝ) (V : Field n) (a : Link 4 n → Vector)
    (U : Field (doubleIndex n)) : ℝ :=
  -s*∑ l : Link 4 n, ⟪quaternion (V l)*imaginary (a l),mean U l⟫_ℝ

@[fun_prop] theorem continuous_incomingPinScore (s : ℝ) (V : Field n)
    (a : Link 4 n → Vector) : Continuous (incomingPinScore s V a) := by
  unfold incomingPinScore
  fun_prop

/-- The diagonal contact of the pin score and its crossing correction. -/
def incomingPinContact (s : ℝ) (V : Field n) (a : Link 4 n → Vector)
    (U : Field (doubleIndex n)) : ℝ :=
  (-s/16)*∑ l : Link 4 n, ∑ ε : CrossingOffset l.2,
    ⟪quaternion (V l)*imaginary (a l),
      pairCorrectionJet (gaugeFix U (withinLink l ε)) (gaugeFix U (crossingLink l ε))
        (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)) (imaginary (a l))⟫_ℝ

theorem hasDerivAt_incomingPinContact (s : ℝ) (V : Field n) (a : Link 4 n → Vector)
    (U : Field (doubleIndex n)) :
    HasDerivAt (fun t : ℝ => incomingPinScore s V a
      (correctCrossings (fun l => expChart (t • a l)) U)) (incomingPinContact s V a U) 0 := by
  let g (t : ℝ) : Field n := fun l => expChart (t • a l)
  let A (l : Link 4 n) (ε : CrossingOffset l.2) := gaugeFix U (withinLink l ε)
  let X (l : Link 4 n) (ε : CrossingOffset l.2) := gaugeFix U (crossingLink l ε)
  let B (l : Link 4 n) (ε : CrossingOffset l.2) :=
    gaugeFix U (withinLink (l.1+step l.2,l.2) ε)
  have hp (l : Link 4 n) (ε : CrossingOffset l.2) : HasDerivAt
      (fun t : ℝ => pairCenter (A l ε) (X l ε*correctionMultiplier (B l ε) (g t l)) (B l ε))
      (pairCorrectionJet (A l ε) (X l ε) (B l ε) (imaginary (a l))) 0 := by
    have hh := correctionMultiplier_jet (B l ε) (a l)
    simpa only [g, pairCenter, pairCorrectionJet, quaternion_mul, mul_assoc] using
      (hh.const_mul (quaternion (A l ε)*quaternion (X l ε))).fun_add
        ((hh.const_mul (quaternion (X l ε))).mul_const (quaternion (B l ε)))
  have h (l : Link 4 n) (ε : CrossingOffset l.2) :=
    (hasDerivAt_const (0:ℝ) (quaternion (V l)*imaginary (a l))).inner ℝ (hp l ε)
  have hd := (HasDerivAt.fun_sum (u := (univ : Finset (Link 4 n))) (fun l _ =>
    HasDerivAt.fun_sum (u := (univ : Finset (CrossingOffset l.2))) (fun ε _ => h l ε))).const_mul
      (-s/16)
  simp only [inner_zero_left, add_zero] at hd
  have he : (fun t : ℝ => incomingPinScore s V a (correctCrossings (g t) U)) =
      fun t => (-s/16)*∑ l : Link 4 n, ∑ ε : CrossingOffset l.2,
        ⟪quaternion (V l)*imaginary (a l),
          pairCenter (A l ε) (X l ε*correctionMultiplier (B l ε) (g t l)) (B l ε)⟫_ℝ := by
    funext t
    simp only [incomingPinScore, mean_correctCrossings, inner_smul_right,
      inner_sum, ← mul_sum, A, X, B]
    ring
  rw [he]
  exact hd

/-- All contacts, including the diagonal and nearby links, are charged
with the squared coarse coefficients and local defects. -/
theorem incomingPinContact_abs_le {s : ℝ} (hs : 0 ≤ s) (V : Field n)
    (a : Link 4 n → Vector) (U : Field (doubleIndex n)) :
    |incomingPinContact s V a U| ≤
      s*∑ l : Link 4 n, ‖a l‖^2*(12*withinDefect U l+2*pinDefect V U l) := by
  let A (l : Link 4 n) (ε : CrossingOffset l.2) := gaugeFix U (withinLink l ε)
  let X (l : Link 4 n) (ε : CrossingOffset l.2) := gaugeFix U (crossingLink l ε)
  let B (l : Link 4 n) (ε : CrossingOffset l.2) :=
    gaugeFix U (withinLink (l.1+step l.2,l.2) ε)
  have h (l : Link 4 n) :
      |∑ ε : CrossingOffset l.2, ⟪quaternion (V l)*imaginary (a l),
        pairCorrectionJet (A l ε) (X l ε) (B l ε) (imaginary (a l))⟫_ℝ| ≤
        16*(‖a l‖^2*(12*withinDefect U l+2*pinDefect V U l)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := sum_le_sum (fun ε (_ : ε ∈ (univ : Finset (CrossingOffset l.2))) =>
      pairCorrectionJet_contact_le (A l ε) (X l ε) (B l ε) (V l) (imaginary (a l)))
    simp only [norm_imaginary] at hh
    refine hh.trans ?_
    calc
      _ ≤ ∑ ε : CrossingOffset l.2, ‖a l‖^2*
          (12*(potential (A l ε)+potential (B l ε))+
            2*(potential (A l ε*X l ε*(V l)⁻¹)+potential (X l ε*B l ε*(V l)⁻¹))) := by
        apply sum_le_sum
        intro ε _
        have hp := mul_nonneg (sq_nonneg ‖a l‖) (potential_bounds (A l ε)).1
        nlinarith only [hp]
      _ = _ := by
        simp only [withinDefect, pinDefect_eq_pair_sum, A, X, B, ← mul_sum, sum_add_distrib]
        ring
  rw [incomingPinContact, abs_mul, abs_div, abs_neg, abs_of_nonneg hs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
  change (s/16)*|∑ l, ∑ ε : CrossingOffset l.2, ⟪quaternion (V l)*imaginary (a l),
    pairCorrectionJet (A l ε) (X l ε) (B l ε) (imaginary (a l))⟫_ℝ| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro l _
  exact (mul_le_mul_of_nonneg_left (h l) (by positivity)).trans_eq (by ring)

private lemma pairCenter_correct_sub_le (A X B g : SU2) :
    ‖pairCenter A (X*correctionMultiplier B g) B-pairCenter A X B‖ ≤
      4*‖quaternion g-1‖ := by
  let d := quaternion (correctionMultiplier B g)-1
  have he : pairCenter A (X*correctionMultiplier B g) B-pairCenter A X B =
      quaternion A*quaternion X*d+quaternion X*d*quaternion B := by
    simp only [pairCenter, quaternion_mul, d]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_quaternion, one_mul, mul_one]
  linarith only [correctionMultiplier_chord_le B g]

private lemma mean_correctCrossings_sub_le (g : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    ‖mean (correctCrossings g U) l-mean U l‖ ≤ 2*‖quaternion (g l)-1‖ := by
  have h := mean_correctCrossings (1 : Field n) U l
  simp only [correctCrossings_one, Pi.one_apply, correctionMultiplier_one, mul_one] at h
  rw [h, mean_correctCrossings, ← smul_sub, ← sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  have hp := sum_le_sum (s := univ) (fun ε (_ : ε ∈ (univ : Finset (CrossingOffset l.2))) =>
    pairCenter_correct_sub_le (gaugeFix U (withinLink l ε)) (gaugeFix U (crossingLink l ε))
      (gaugeFix U (withinLink (l.1+step l.2,l.2) ε)) (g l))
  refine (mul_le_mul_of_nonneg_left hp (by norm_num)).trans_eq ?_
  rw [sum_const, card_univ, card_crossingOffset, nsmul_eq_mul]
  norm_num
  ring

theorem incomingPinScore_correctCrossings_sub_le (s : ℝ) (V : Field n)
    (a : Link 4 n → Vector) (g : Field n) (U : Field (doubleIndex n)) :
    |incomingPinScore s V a (correctCrossings g U)-incomingPinScore s V a U| ≤
      2 * |s| * ∑ l : Link 4 n, ‖a l‖*‖quaternion (g l)-1‖ := by
  rw [incomingPinScore, incomingPinScore, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_neg]
  simp only [← inner_sub_right]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [show 2 * |s| = |s| * 2 by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  refine (abs_real_inner_le_norm _ _).trans ?_
  simp only [norm_mul, norm_quaternion, one_mul, norm_imaginary]
  exact (mul_le_mul_of_nonneg_left (mean_correctCrossings_sub_le g U l) (norm_nonneg _)).trans_eq
    (by ring)

open SU2WilsonAveragedFiniteEnergy (logRho_difference_le log_density_eq_sum)
open SU2WilsonAveragedBlock (density_pos)

/-- The output derivative of the actual normalized kernel. Its
normalizer depends only on the input field. -/
theorem hasDerivAt_negLogDensity_output (s : ℝ) (U : Field (doubleIndex n))
    (V : ℝ → Field n) (J : Link 4 n → ℍ) (t : ℝ)
    (hV : ∀ l, HasDerivAt (fun r => quaternion (V r l)) (J l) t) :
    HasDerivAt (fun r : ℝ => -Real.log (density n s (V r,U)))
      (-s*∑ l : Link 4 n, ⟪J l,mean U l⟫_ℝ) t := by
  let Z := SU2WilsonAveragedKernel.Z s
  have hf (r : ℝ) : -Real.log (density n s (V r,U)) =
      ∑ l : Link 4 n, (Real.log (Z (mean U l))-
        s*⟪quaternion (V r l),mean U l⟫_ℝ) := by
    rw [log_density_eq_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    rw [SU2WilsonAveragedHessian.negLogRho_eq]
    simp only [Z, neg_mul]
    ring
  have h (l : Link 4 n) :=
    (hasDerivAt_const t (Real.log (Z (mean U l)))).fun_sub
      (((hV l).inner ℝ (hasDerivAt_const t (mean U l))).const_mul s)
  simp only [inner_zero_right, zero_add] at h
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Link 4 n))) (fun l _ => h l)
  simp_rw [hf]
  simpa only [zero_sub, sum_neg_distrib, ← mul_sum, neg_mul] using hd

theorem hasDerivAt_negLogDensity_pin (s : ℝ) (V : Field n)
    (a : Link 4 n → Vector) (U : Field (doubleIndex n)) :
    HasDerivAt (fun t : ℝ => -Real.log (density n s
      (V*(fun l => expChart (t • a l)),U))) (incomingPinScore s V a U) 0 := by
  apply hasDerivAt_negLogDensity_output
  intro l
  simpa only [Pi.mul_apply, quaternion_mul] using
    (SU2WilsonAveragedHessian.hasDerivAt_expChart (a l)).const_mul (quaternion (V l))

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

section ChangeOfVariables

open WilsonBlockElimination (normalizedLaw isProbabilityMeasure_normalizedLaw normalizedLaw_eq_tilted_log)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The finite difference of the density transported by a reference
measure symmetry, divided by the original density. -/
def displacementScore (W : C(X,ℝ)) (e : X ≃ᵐ X) (t : ℝ) (x : X) : ℝ :=
  (W (e.symm x)/W x-1)/t

/-- A finite change-of-variables identity for the full normalized law.
The symmetry need only be measurable. -/
theorem covariance_displacementScore (μ : Measure X) [IsProbabilityMeasure μ]
    (W F : C(X,ℝ)) (hW : ∀ x, 0 < W x) (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ μ) (t : ℝ) :
    _root_.ProbabilityTheory.covariance F (displacementScore W e t) (normalizedLaw μ W) =
      ((∫ x,F (e x) ∂normalizedLaw μ W)-(∫ x,F x ∂normalizedLaw μ W))/t := by
  let π := normalizedLaw μ W
  let : IsProbabilityMeasure π := isProbabilityMeasure_normalizedLaw μ W hW
  let R := displacementScore W e t
  have hintegral (f : X → ℝ) :
      (∫ x,f x ∂π) = (∫ x,W x*f x ∂μ)/(∫ x,W x ∂μ) := by
    change (∫ x,f x ∂normalizedLaw μ W) = _
    rw [normalizedLaw_eq_tilted_log μ W hW,
      Mettapedia.ProbabilityTheory.ConditionalMoments.integral_tilted_eq_ratio]
    simp only [Real.exp_log (hW _)]
  have hweights (H : C(X,ℝ)) :
      (∫ x,H x*R x ∂π) = ((∫ x,H (e x) ∂π)-(∫ x,H x ∂π))/t := by
    let A (x : X) := W (e.symm x)*H x
    let B (x : X) := W x*H x
    have hA : Measurable A := (W.continuous.measurable.comp e.symm.measurable).mul H.continuous.measurable
    have hB : Integrable B μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (W.continuous.mul H.continuous)
    have hiA : Integrable A μ := by
      refine ((MemLp.of_bound (p := 1) hA.aestronglyMeasurable (‖W‖*‖H‖)
        (ae_of_all _ fun x => ?_))).integrable (by norm_num)
      dsimp only [A]
      rw [norm_mul]
      exact mul_le_mul (W.norm_coe_le_norm _) (H.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
    have hsub (x : X) : W x*(H x*R x) = (A x-B x)/t := by
      dsimp only [A,B,R,displacementScore]
      have hp : W x*(W (e.symm x)/W x) = W (e.symm x) := by
        field_simp [(hW x).ne']
      rw [show W x*(H x*((W (e.symm x)/W x-1)/t)) =
        ((W x*(W (e.symm x)/W x)-W x)*H x)/t by ring, hp]
      ring
    have hmap := integral_map_of_stronglyMeasurable (μ := μ) he.measurable hA.stronglyMeasurable
    rw [he.map_eq] at hmap
    have heA : (∫ x,A x ∂μ) = ∫ x,W x*H (e x) ∂μ := by
      simpa only [A, MeasurableEquiv.symm_apply_apply] using hmap
    rw [hintegral, hintegral, hintegral]
    simp_rw [hsub]
    rw [integral_div, integral_sub hiA hB, heA]
    dsimp [B]
    ring
  have hz : (∫ x,R x ∂π)=0 := by
    simpa only [ContinuousMap.const_apply, one_mul, sub_self, zero_div] using
      hweights (ContinuousMap.const X (1:ℝ))
  let Wrecip : C(X,ℝ) := ⟨fun x => (W x)⁻¹, W.continuous.inv₀ (fun x => (hW x).ne')⟩
  have hRm : Measurable R := by
    exact ((((W.continuous.measurable.comp e.symm.measurable).div
      W.continuous.measurable).sub measurable_const).div_const t)
  have hRp : MemLp R 2 π := by
    refine MemLp.of_bound hRm.aestronglyMeasurable ((‖W‖*‖Wrecip‖+1)/‖t‖) (ae_of_all _ fun x => ?_)
    dsimp only [R, displacementScore]
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [div_eq_mul_inv, norm_mul, norm_one]
    apply add_le_add_left
    exact mul_le_mul (W.norm_coe_le_norm _) (Wrecip.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  have hFp : MemLp F 2 π :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [_root_.ProbabilityTheory.covariance_eq_sub hFp hRp, hz, mul_zero, sub_zero]
  exact hweights F

end ChangeOfVariables

section Pins

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open SU2WilsonAveragedRegional (rootLink rootLink_injective rootSupport mem_rootSupport rootedSection_depends)
open WilsonKernelGaugeOrbit (fillRoots selectedWeight)
open WilsonRegionalMinimum (currentWeight wilsonPrefix wilsonPrefix_pos)
open SU2WilsonAveragedBlock (coarseDensity conditionalLaw density_pos)
open WilsonBlockElimination (normalizedLaw isProbabilityMeasure_normalizedLaw)

variable {n : ℕ}

/-- The exact actual two-layer Wilson density at fixed retained pins,
before either the free current coordinates or the older field is integrated. -/
def wilsonPinnedJointWeight (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    C((({i : RootIndex n // i ∉ S} → SU2) × Field (doubleIndex (doubleIndex n))),ℝ) :=
  ⟨fun p =>
    let U := rootedSection n V (fillRoots S u p.1)
    wilsonPrefix n h β p.2*density (doubleIndex n) (4*β) (U,p.2)*density n (4*β) (V,U),
    by fun_prop⟩

theorem wilsonPinnedJointWeight_pos (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (p : _ × _) :
    0 < wilsonPinnedJointWeight h β V S u p :=
  mul_pos (mul_pos (wilsonPrefix_pos n h β p.2) (density_pos _ _ _)) (density_pos _ _ _)

theorem wilsonPinnedJointWeight_partition (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) :
    (∫ p,wilsonPinnedJointWeight h β V S u p ∂(volume.prod volume)) =
      selectedWeight n (4*β) (wilsonPrefix n h β) V S 1 u := by
  let W := wilsonPinnedJointWeight h β V S u
  change (∫ p,W p ∂(volume.prod volume)) = _
  rw [integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ W.continuous)]
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [W, wilsonPinnedJointWeight, ContinuousMap.coe_mk, ContinuousMap.one_apply,
    mul_one, currentWeight]
  change _ = (∫ X, wilsonPrefix n h β X*density (doubleIndex n) (4*β)
        (rootedSection n V (fillRoots S u b),X))*density n (4*β)
        (V,rootedSection n V (fillRoots S u b))
  rw [← integral_mul_const]

/-- The covariance with the full transported density score tends to the
diagonal contact. An outgoing marked term depending on the free current
field can be included without changing this contact. -/
theorem tendsto_wilsonPinned_crossingCovariance (h : ℕ) (β : ℝ) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (a : Link 4 (doubleIndex n) → Vector)
    (O : C(({i : RootIndex n // i ∉ S} → SU2),ℝ)) :
    let W := wilsonPinnedJointWeight h β V S u
    let π := normalizedLaw (volume.prod volume) W
    let U (b : {i : RootIndex n // i ∉ S} → SU2) := rootedSection n V (fillRoots S u b)
    let F : C(_,ℝ) := ⟨fun p => incomingPinScore (4*β) (U p.1) a p.2+O p.1, by
      let B := {i : RootIndex n // i ∉ S} → SU2
      let X := Field (doubleIndex (doubleIndex n))
      have hu : Continuous U := by dsimp only [U]; fun_prop
      have hU (l : Link 4 (doubleIndex n)) : Continuous (fun p : B × X => quaternion (U p.1 l)) := by
        have h := continuous_quaternion.comp ((continuous_apply l).comp
          (hu.comp (show Continuous (fun p : B × X => p.1) from continuous_fst)))
        exact h
      have hM (l : Link 4 (doubleIndex n)) : Continuous (fun p : B × X => mean p.2 l) :=
        (SU2WilsonAveragedPaths.continuous_mean l).comp continuous_snd
      have h := continuous_finsetSum (univ : Finset (Link 4 (doubleIndex n))) fun l _ =>
        ((hU l).mul_const (imaginary (a l))).inner (hM l) (𝕜 := ℝ)
      have hh := (h.const_mul (-(4 * β))).add (O.continuous.comp continuous_fst)
      exact hh⟩
    let T (t : ℝ) := (MeasurableEquiv.refl _).prodCongr
      (correctCrossings (fun l => expChart (t • a l)))
    Tendsto (fun t => _root_.ProbabilityTheory.covariance F (displacementScore W (T t) t) π)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ p,incomingPinContact (4*β) (U p.1) a p.2 ∂π)) := by
  intro W π U F T
  let B := {i : RootIndex n // i ∉ S} → SU2
  let X := Field (doubleIndex (doubleIndex n))
  let μ : Measure (B × X) := volume.prod volume
  let s := 4*β
  let g (t : ℝ) : Field (doubleIndex n) := fun l => expChart (t • a l)
  have hW (p : B × X) : 0 < W p := wilsonPinnedJointWeight_pos h β V S u p
  let : IsProbabilityMeasure π := isProbabilityMeasure_normalizedLaw μ W hW
  have hT (t : ℝ) : MeasurePreserving (T t) μ μ :=
    (MeasurePreserving.id (volume : Measure B)).prod (measurePreserving_correctCrossings (g t))
  have hT0 (p : B × X) : T 0 p = p := by
    have hg : g 0 = 1 := by funext l; simp [g]
    change (p.1, correctCrossings (g 0) p.2) = p
    rw [hg, correctCrossings_one]
  have hInt (t : ℝ) : Integrable (fun p => F (T t p)) π :=
    ((MemLp.of_bound (p := 1) (F.continuous.measurable.comp (T t).measurable).aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun p => F.norm_coe_le_norm (T t p)))).integrable (by norm_num)
  have hFInt : Integrable F π :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun π F.continuous
  have hcov (t : ℝ) :
      _root_.ProbabilityTheory.covariance F (displacementScore W (T t) t) π =
        ∫ p,slope (fun r => F (T r p)) 0 t ∂π := by
    rw [covariance_displacementScore μ W F hW (T t) (hT t), ← integral_sub (hInt t) hFInt,
      ← integral_div]
    simp only [slope_def_field, sub_zero, hT0]
  simp_rw [hcov]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * |s| * ∑ l : Link 4 (doubleIndex n), ‖a l‖*(‖a l‖+1)) ?_ ?_
      (integrable_const _) ?_
  · filter_upwards [] with t
    simp only [slope_def_field, sub_zero, hT0]
    exact (((F.continuous.measurable.comp (T t).measurable).sub
      F.continuous.measurable).div_const t).aestronglyMeasurable
  · have hnear (l : Link 4 (doubleIndex n)) :
        ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), ‖slope (fun r => quaternion (g r l)) 0 t‖ ≤ ‖a l‖+1 := by
      have hlim := (SU2WilsonAveragedHessian.hasDerivAt_expChart (a l)).tendsto_slope.norm
      rw [norm_imaginary] at hlim
      exact hlim.eventually_le_const (by linarith)
    have hall := Filter.eventually_all.mpr hnear
    filter_upwards [hall] with t ht
    refine ae_of_all _ fun p => ?_
    have hg (l : Link 4 (doubleIndex n)) : quaternion (g 0 l) = 1 := by simp [g]
    simp only [slope_def_module, sub_zero, hg, norm_smul, Real.norm_eq_abs] at ht
    rw [slope_def_module, sub_zero, hT0, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hdif : F (T t p)-F p =
        incomingPinScore s (U p.1) a (correctCrossings (g t) p.2)-
        incomingPinScore s (U p.1) a p.2 := by
      change (incomingPinScore s (U p.1) a (correctCrossings (g t) p.2)+O p.1)-
        (incomingPinScore s (U p.1) a p.2+O p.1) = _
      ring
    rw [hdif]
    refine (mul_le_mul_of_nonneg_left (incomingPinScore_correctCrossings_sub_le
      s (U p.1) a (g t) p.2) (abs_nonneg _)).trans ?_
    rw [show |t⁻¹| * (2 * |s| * ∑ l, ‖a l‖*‖quaternion (g t l)-1‖) =
      (2 * |s|) * ∑ l, ‖a l‖*(|t⁻¹| * ‖quaternion (g t l)-1‖) by
      rw [mul_sum, mul_sum, mul_sum]
      apply sum_congr rfl
      intro l _
      ring]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (ht l) (norm_nonneg _)
  · exact ae_of_all _ fun p =>
      ((hasDerivAt_incomingPinContact s (U p.1) a p.2).add_const (O p.1)).tendsto_slope

/-- Local first moments under the actual pinned law pay this contact
with the square of the counting norm of the physical pin tangent. -/
theorem abs_wilsonPinned_crossingContact_le (h : ℕ) {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (S : Finset (RootIndex n)) (u : RootConfig n) (a : Link 4 (doubleIndex n) → Vector)
    (d m : ℝ) :
    let W := wilsonPinnedJointWeight h β V S u
    let π := normalizedLaw (volume.prod volume) W
    let U (b : {i : RootIndex n // i ∉ S} → SU2) := rootedSection n V (fillRoots S u b)
    (∀ l, a l ≠ 0 → (∫ p,withinDefect p.2 l ∂π) ≤ d) →
    (∀ l, a l ≠ 0 → (∫ p,pinDefect (U p.1) p.2 l ∂π) ≤ m) →
    |∫ p,incomingPinContact (4*β) (U p.1) a p.2 ∂π| ≤
      (4*β)*(12*d+2*m)*∑ l, ‖a l‖^2 := by
  intro W π U hD hP
  let B := {i : RootIndex n // i ∉ S} → SU2
  let X := Field (doubleIndex (doubleIndex n))
  let s := 4*β
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let : IsProbabilityMeasure π := isProbabilityMeasure_normalizedLaw _ W
    (wilsonPinnedJointWeight_pos h β V S u)
  let D (l : Link 4 (doubleIndex n)) (p : B × X) := withinDefect p.2 l
  let P (l : Link 4 (doubleIndex n)) (p : B × X) := pinDefect (U p.1) p.2 l
  let E (l : Link 4 (doubleIndex n)) (p : B × X) := ‖a l‖^2*(12*D l p+2*P l p)
  have hDi (l : Link 4 (doubleIndex n)) : Integrable (D l) π :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun π
      ((continuous_withinDefect l).comp (continuous_snd : Continuous (Prod.snd : B × X → X)))
  have hPi (l : Link 4 (doubleIndex n)) : Integrable (P l) π := by
    let f (p : B × X) : Field (doubleIndex n) × X := (U p.1,p.2)
    have hf : Continuous f := by unfold f U; fun_prop
    have hc := (continuous_pinDefect (n := doubleIndex n) l).comp' hf
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun π hc
  have hEi (l : Link 4 (doubleIndex n)) : Integrable (E l) π :=
    (((hDi l).const_mul 12).add ((hPi l).const_mul 2)).const_mul _
  have hSi : Integrable (fun p => ∑ l, E l p) π := by
    exact integrable_finsetSum _ fun l _ => hEi l
  have hi (l : Link 4 (doubleIndex n)) :
      (∫ p,E l p ∂π) ≤ ‖a l‖^2*(12*d+2*m) := by
    by_cases ha : a l = 0
    · simp [E, ha]
    simp only [E, integral_const_mul]
    rw [integral_add ((hDi l).const_mul 12) ((hPi l).const_mul 2), integral_const_mul,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hD l ha) (by norm_num))
      (mul_le_mul_of_nonneg_left (hP l ha) (by norm_num))) (sq_nonneg _)
  let f (p : B × X) := incomingPinContact s (U p.1) a p.2
  change |∫ p,f p ∂π| ≤ s*(12*d+2*m)*∑ l,‖a l‖^2
  calc
    _ ≤ ∫ p,‖f p‖ ∂π := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm f
    _ ≤ ∫ p,s*∑ l,E l p ∂π :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hSi.const_mul s)
        (ae_of_all _ fun p => by
          simpa only [Real.norm_eq_abs, f, E, D, P] using
            incomingPinContact_abs_le hs (U p.1) a p.2)
    _ = s*∑ l,(∫ p,E l p ∂π) := by rw [integral_const_mul, integral_finsetSum _ fun l _ => hEi l]
    _ ≤ s*∑ l,‖a l‖^2*(12*d+2*m) := mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => hi l) hs
    _ = _ := by rw [← sum_mul]; ring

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
