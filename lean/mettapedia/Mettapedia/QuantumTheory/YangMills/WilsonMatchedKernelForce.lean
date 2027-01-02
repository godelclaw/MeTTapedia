/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelForceRemainder

/-!
# Matching the normalized Wilson kernel force

Compare the mismatch and the retained finite-width normalizer force with
one quadratic form at an aligned rooted reference. The comparison uses
ambient tangent chords at that reference and ordered two-link velocities.
The error is quadratic in the local chords, globally over the group.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonMatchedKernelForce
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector quaternion quaternion_mul norm_quaternion imaginary norm_imaginary
  expChart expChart_zero)
open SU2WilsonAveragedCurvature (PathIndex average average_sub average_const average_norm_le)
open SU2WilsonAveragedClassical (relativeKernelCost)
open WilsonCrossingContact (pathRate norm_pathRate_sub_le)
open WilsonActionTaylor (relativeScore norm_relative_increment_error)
open WilsonFiniteKernelExtraction (coefficient coefficient_nonneg coefficient_le remainder)

/-- The orthogonal tangent component of the chord at its unit reference. -/
def tangentChord (v w : SU2) : ℍ := relativeScore v w * quaternion w

/-- The first variation of the ordered product in the tangent chords of
its two letters. -/
def pathChord (x y x₀ y₀ : SU2) : ℍ :=
  tangentChord x x₀ * quaternion y₀ + quaternion x₀ * tangentChord y y₀

theorem pathChord_error_le (x y x₀ y₀ : SU2) :
    ‖quaternion (x*y) - quaternion (x₀*y₀) - pathChord x y x₀ y₀‖ ≤
      ‖quaternion x - quaternion x₀‖^2 + ‖quaternion y - quaternion y₀‖^2 := by
  let d := quaternion x - quaternion x₀
  let e := quaternion y - quaternion y₀
  have he : quaternion (x*y) - quaternion (x₀*y₀) - pathChord x y x₀ y₀ =
      ((d - tangentChord x x₀)*quaternion y₀ + quaternion x₀*(e-tangentChord y y₀)) + d*e := by
    unfold pathChord d e
    simp only [quaternion_mul]
    noncomm_ring
  rw [he]
  have h := (norm_add_le ((d-tangentChord x x₀)*quaternion y₀ +
    quaternion x₀*(e-tangentChord y y₀)) (d*e)).trans
    (add_le_add (norm_add_le ((d-tangentChord x x₀)*quaternion y₀)
      (quaternion x₀*(e-tangentChord y y₀))) (le_refl ‖d*e‖))
  simp only [norm_mul,norm_quaternion,one_mul,mul_one,d,e,tangentChord,
    norm_relative_increment_error] at h
  exact h.trans (by nlinarith only [sq_nonneg (‖d‖-‖e‖)])

private theorem norm_path_sub_le (x y x₀ y₀ : SU2) :
    ‖quaternion (x*y)-quaternion (x₀*y₀)‖ ≤
      ‖quaternion x-quaternion x₀‖ + ‖quaternion y-quaternion y₀‖ := by
  have h : quaternion (x*y)-quaternion (x₀*y₀) =
      (quaternion x-quaternion x₀)*quaternion y + quaternion x₀*(quaternion y-quaternion y₀) := by
    simp only [quaternion_mul]
    noncomm_ring
  rw [h]
  simpa only [norm_mul,norm_quaternion,mul_one,one_mul] using
    norm_add_le ((quaternion x-quaternion x₀)*quaternion y)
      (quaternion x₀*(quaternion y-quaternion y₀))

private theorem norm_pathRate_le (x y : SU2) (b c : Vector) :
    ‖pathRate x y b c‖ ≤ ‖b‖+‖c‖ := by
  unfold pathRate
  simpa only [norm_mul,norm_quaternion,norm_imaginary,one_mul,mul_one] using
    norm_add_le (quaternion x*imaginary b*quaternion y) (quaternion x*quaternion y*imaginary c)

private theorem norm_average_le {f : PathIndex → ℍ} {A : ℝ} (h : ∀ i,‖f i‖ ≤ A) :
    ‖average f‖ ≤ A := by
  apply (average_norm_le _).trans
  calc
    _ ≤ (1/16:ℝ)*∑ _ : PathIndex,A :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by norm_num)
    _ = _ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell]; ring

private theorem abs_average_le {f : PathIndex → ℝ} {A : ℝ} (h : ∀ i, |f i| ≤ A) :
    |(1/16:ℝ)*∑ i,f i| ≤ A := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  calc
    _ ≤ (1/16:ℝ)*∑ i,|f i| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1/16:ℝ)*∑ _ : PathIndex,A :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by norm_num)
    _ = _ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell]; ring

private theorem abs_inner_sub_le (x X y Y : ℍ) :
    |⟪x,y⟫_ℝ-⟪X,Y⟫_ℝ| ≤ ‖x-X‖*‖Y‖+‖x‖*‖y-Y‖ := by
  have he : ⟪x,y⟫_ℝ-⟪X,Y⟫_ℝ = ⟪x-X,Y⟫_ℝ+⟪x,y-Y⟫_ℝ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- The kinetic force uses the same finite-width coefficient as the exact
normalized row. Its input and velocity coordinates live at one reference. -/
def kineticRowForce (s : ℝ) (v v' : ℍ) (p p' : PathIndex → ℍ) : ℝ :=
  s*⟪v-average p,v'-average p'⟫_ℝ +
    coefficient s*((1/16:ℝ)*∑ i,⟪p i-average p,p' i⟫_ℝ)

/-- The quadratic cost at the aligned reference with the finite-width
normalizer term included. -/
def rowQuadratic (s : ℝ) (v : ℍ) (p : PathIndex → ℍ) : ℝ :=
  (s/2)*‖v-average p‖^2 +
    (coefficient s/2)*((1/16:ℝ)*∑ i,‖p i-average p‖^2)

/-- Exact polarization of the quadratic cost. The normalization term
pairs against the centered path coordinates. -/
theorem rowQuadratic_add (s : ℝ) (v v' : ℍ) (p p' : PathIndex → ℍ) :
    rowQuadratic s (v+v') (p+p') =
      rowQuadratic s v p + kineticRowForce s v v' p p' + rowQuadratic s v' p' := by
  have hm : average (p+p') = average p+average p' := SU2WilsonAveragedCurvature.average_add p p'
  have hc : (∑ i,⟪p i-average p,average p'⟫_ℝ)=0 := by
    rw [←sum_inner,SU2WilsonAveragedCurvature.sum_eq_smul_average,
      SU2WilsonAveragedCurvature.average_centered,smul_zero,inner_zero_left]
  have hcs : (∑ i,⟪p i-average p,p' i-average p'⟫_ℝ) =
      ∑ i,⟪p i-average p,p' i⟫_ℝ := by
    simp only [inner_sub_right,sum_sub_distrib,hc,sub_zero]
  unfold rowQuadratic kineticRowForce
  rw [hm,show v+v'-(average p+average p')=(v-average p)+(v'-average p') by abel,
    norm_add_sq_real]
  simp only [Pi.add_apply]
  simp_rw [show ∀ i,(p i+p' i)-(average p+average p')=(p i-average p)+(p' i-average p') by
    intro i; abel, norm_add_sq_real, sum_add_distrib, ←mul_sum, hcs]
  ring

private theorem rowRate_error {s ρ A B : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (v v₀ v' v₀' t : ℍ) (p p' u w : PathIndex → ℍ)
    (hv : ‖v-v₀‖ ≤ ρ) (hvt : ‖v-v₀-t‖ ≤ ρ^2/2)
    (hvr : ‖v₀'‖ ≤ A) (hvd : ‖v'-v₀'‖ ≤ ρ*A)
    (hp : ∀ i,‖p i-v₀‖ ≤ 2*ρ) (hpt : ∀ i,‖p i-v₀-u i‖ ≤ 2*ρ^2)
    (hpr : ∀ i,‖w i‖ ≤ B) (hpd : ∀ i,‖p' i-w i‖ ≤ 2*ρ*B)
    (hunit : ∀ i,⟪p i,p' i⟫_ℝ = 0) :
    |(s*⟪v-average p,v'-average p'⟫_ℝ -
      coefficient s*⟪average p,average p'⟫_ℝ) - kineticRowForce s t v₀' u w| ≤
      (9*s+96)*ρ^2*(A+B) := by
  have hpm : ‖average p-v₀‖ ≤ 2*ρ := by
    rw [←average_const v₀,←average_sub]
    exact norm_average_le hp
  have htm : ‖average p-v₀-average u‖ ≤ 2*ρ^2 := by
    rw [←average_const v₀,←average_sub,←average_sub]
    exact norm_average_le hpt
  have hwm : ‖average w‖ ≤ B := norm_average_le hpr
  have hdm : ‖average p'-average w‖ ≤ 2*ρ*B := by
    rw [←average_sub]
    exact norm_average_le hpd
  have hX : ‖v-average p‖ ≤ 3*ρ := by
    rw [show v-average p = (v-v₀)-(average p-v₀) by abel]
    linarith only [(norm_sub_le _ _).trans (add_le_add hv hpm)]
  have hXt : ‖(v-average p)-(t-average u)‖ ≤ (5/2:ℝ)*ρ^2 := by
    rw [show (v-average p)-(t-average u) = (v-v₀-t)-(average p-v₀-average u) by abel]
    linarith only [(norm_sub_le _ _).trans (add_le_add hvt htm)]
  have hY : ‖v₀'-average w‖ ≤ A+B := (norm_sub_le _ _).trans (add_le_add hvr hwm)
  have hYt : ‖(v'-average p')-(v₀'-average w)‖ ≤ 2*ρ*(A+B) := by
    rw [show (v'-average p')-(v₀'-average w) = (v'-v₀')-(average p'-average w) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add hvd hdm)).trans (by
      nlinarith only [mul_nonneg hρ hA])
  have hM : |⟪v-average p,v'-average p'⟫_ℝ-⟪t-average u,v₀'-average w⟫_ℝ| ≤
      9*ρ^2*(A+B) := by
    calc
      _ ≤ _ := abs_inner_sub_le _ _ _ _
      _ ≤ (5/2:ℝ)*ρ^2*(A+B)+(3*ρ)*(2*ρ*(A+B)) :=
        add_le_add (mul_le_mul hXt hY (norm_nonneg _) (by positivity))
          (mul_le_mul hX hYt (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ρ) (add_nonneg hA hB)]
  have hP (i : PathIndex) :
      |⟪p i-average p,p' i⟫_ℝ-⟪u i-average u,w i⟫_ℝ| ≤ 12*ρ^2*B := by
    have hC : ‖p i-average p‖ ≤ 4*ρ := by
      rw [show p i-average p = (p i-v₀)-(average p-v₀) by abel]
      linarith only [(norm_sub_le _ _).trans (add_le_add (hp i) hpm)]
    have hCt : ‖(p i-average p)-(u i-average u)‖ ≤ 4*ρ^2 := by
      rw [show (p i-average p)-(u i-average u) = (p i-v₀-u i)-(average p-v₀-average u) by abel]
      linarith only [(norm_sub_le _ _).trans (add_le_add (hpt i) htm)]
    calc
      _ ≤ _ := abs_inner_sub_le _ _ _ _
      _ ≤ (4*ρ^2)*B+(4*ρ)*(2*ρ*B) :=
        add_le_add (mul_le_mul hCt (hpr i) (norm_nonneg _) (by positivity))
          (mul_le_mul hC (hpd i) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hcenter : -⟪average p,average p'⟫_ℝ =
      (1/16:ℝ)*∑ i,⟪p i-average p,p' i⟫_ℝ := by
    conv_lhs => rw [show average p' = (1/16:ℝ) • ∑ i,p' i from rfl,
      real_inner_smul_right,inner_sum]
    simp only [inner_sub_left,hunit,zero_sub,sum_neg_distrib]
    ring
  have hR : |(-⟪average p,average p'⟫_ℝ) - (1/16:ℝ)*∑ i,⟪u i-average u,w i⟫_ℝ| ≤
      12*ρ^2*B := by
    rw [hcenter,←mul_sub,←sum_sub_distrib]
    exact abs_average_le hP
  rw [kineticRowForce]
  have he : s*⟪v-average p,v'-average p'⟫_ℝ - coefficient s*⟪average p,average p'⟫_ℝ -
      (s*⟪t-average u,v₀'-average w⟫_ℝ +
        coefficient s*((1/16:ℝ)*∑ i,⟪u i-average u,w i⟫_ℝ)) =
      s*(⟪v-average p,v'-average p'⟫_ℝ-⟪t-average u,v₀'-average w⟫_ℝ) +
        coefficient s*((-⟪average p,average p'⟫_ℝ)-(1/16:ℝ)*∑ i,⟪u i-average u,w i⟫_ℝ) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hs,abs_mul,abs_of_nonneg (coefficient_nonneg hs)]
  calc
    _ ≤ s*(9*ρ^2*(A+B))+coefficient s*(12*ρ^2*B) :=
      add_le_add (mul_le_mul_of_nonneg_left hM hs) (mul_le_mul_of_nonneg_left hR (coefficient_nonneg hs))
    _ ≤ s*(9*ρ^2*(A+B))+8*(12*ρ^2*B) :=
      add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right (coefficient_le hs) (show 0 ≤ 12*ρ^2*B by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ρ) hA]

private theorem pathRate_inner_zero (x y : SU2) (a b : Vector) :
    ⟪quaternion (x*y),pathRate x y a b⟫_ℝ = 0 := by
  let f := fun (t : ℝ) => quaternion (x*expChart (t • a))*quaternion (y*expChart (t • b))
  have hd : HasDerivAt f (pathRate x y a b) 0 := by
    have hg (v : SU2) (c : Vector) :=
      (SU2WilsonAveragedHessian.hasDerivAt_expChart c).const_mul (quaternion v)
    simpa only [f,quaternion_mul,zero_smul,expChart_zero,SU2WilsonCoordinates.quaternion_one,
      mul_one,pathRate,mul_assoc,add_comm] using (hg x a).fun_mul (hg y b)
  have h := hd.inner ℝ hd
  have hu (t : ℝ) : ⟪f t,f t⟫_ℝ = 1 := by
    simp [f,norm_mul,norm_quaternion]
  rw [funext hu] at h
  have hz := h.unique (hasDerivAt_const 0 (1:ℝ))
  have hv : f 0 = quaternion (x*y) := by simp [f,quaternion_mul]
  rw [hv] at hz
  linarith only [hz,real_inner_comm (pathRate x y a b) (quaternion (x*y))]

/-- A uniform quadratic force comparison for sixteen ordered paths.
The radius bounds the actual link chords at the common aligned reference.
The estimate retains the finite-width coefficient and permits all chords
up to the diameter of the group. -/
theorem alignedRow_force_error {s ρ B : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (v v₀ : SU2) (x y x₀ y₀ : PathIndex → SU2) (a : Vector) (b c : PathIndex → Vector)
    (halign : ∀ i,x₀ i*y₀ i = v₀)
    (hv : ‖quaternion v-quaternion v₀‖ ≤ ρ)
    (hx : ∀ i,‖quaternion (x i)-quaternion (x₀ i)‖ ≤ ρ)
    (hy : ∀ i,‖quaternion (y i)-quaternion (y₀ i)‖ ≤ ρ)
    (hvel : ∀ i,‖b i‖+‖c i‖ ≤ B) :
    let m := average (fun i => quaternion (x i*y i))
    let r := average (fun i => pathRate (x i) (y i) (b i) (c i))
    |(s*⟪quaternion v-m,quaternion v*imaginary a-r⟫_ℝ-coefficient s*⟪m,r⟫_ℝ) -
      kineticRowForce s (tangentChord v v₀) (quaternion v₀*imaginary a)
        (fun i => pathChord (x i) (y i) (x₀ i) (y₀ i))
        (fun i => pathRate (x₀ i) (y₀ i) (b i) (c i))| ≤
      (9*s+96)*ρ^2*(‖a‖+B) := by
  dsimp only
  refine rowRate_error hs hρ (norm_nonneg a) hB _ _ _ _ _ _ _ _ _
    hv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [tangentChord,norm_relative_increment_error]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  · simp [norm_mul,norm_quaternion,norm_imaginary]
  · rw [←sub_mul,norm_mul,norm_imaginary]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · intro i
    rw [←halign i]
    linarith only [norm_path_sub_le (x i) (y i) (x₀ i) (y₀ i),hx i,hy i]
  · intro i
    rw [←halign i]
    linarith only [pathChord_error_le (x i) (y i) (x₀ i) (y₀ i),
      pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,pow_le_pow_left₀ (norm_nonneg _) (hy i) 2]
  · intro i
    exact (norm_pathRate_le _ _ _ _).trans (hvel i)
  · intro i
    exact (norm_pathRate_sub_le _ _ _ _ _ _).trans
      ((mul_le_mul (hvel i) (add_le_add (hx i) (hy i)) (by positivity) hB).trans_eq (by ring))
  · intro i
    exact pathRate_inner_zero _ _ _ _

open StrongCouplingCrossing (Link step)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (path mean)
open SU2WilsonAveragedClassical (path_eq_gaugeFix_pair referenceLift_pair)
open WilsonBlockGauge (gaugeFix gaugeFix_referenceLift IsTree referenceLift)
open WilsonCrossingContact (translateField translateField_rooted)
open MaxwellAveragedBlock (cellPoint)

private def firstEdge {n : ℕ} (l : Link 4 n) (i : PathIndex) : Link 4 (doubleIndex n) :=
  (cellPoint l.1 i,l.2)

private def secondEdge {n : ℕ} (l : Link 4 n) (i : PathIndex) : Link 4 (doubleIndex n) :=
  (cellPoint l.1 i+step l.2,l.2)

private def rowRate {n : ℕ} (X : Field (doubleIndex n)) (b : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) (i : PathIndex) : ℍ :=
  pathRate (X (firstEdge l i)) (X (secondEdge l i)) (b (firstEdge l i)) (b (secondEdge l i))

/-- A direction budget on the sixteen ordered pairs. Repeated link
occurrences are charged with their multiplicities. -/
def rowSpeed {n : ℕ} (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  ∑ i : PathIndex, (‖b (firstEdge l i)‖ + ‖b (secondEdge l i)‖)

theorem sum_rowSpeed {n : ℕ} (b : Link 4 (doubleIndex n) → Vector) :
    (∑ l : Link 4 n,rowSpeed b l) = 2*∑ e,‖b e‖ :=
  SU2WilsonAveragedRooted.sum_cells_pair n (fun e => ‖b e‖)

theorem sum_rowSpeed_sq_le {n : ℕ} (b : Link 4 (doubleIndex n) → Vector) :
    (∑ l : Link 4 n,(rowSpeed b l)^2) ≤ 64*∑ e,‖b e‖^2 := by
  calc
    _ ≤ ∑ l : Link 4 n,32*∑ i : PathIndex, (‖b (firstEdge l i)‖^2+‖b (secondEdge l i)‖^2) := by
      apply sum_le_sum
      intro l _
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset PathIndex) (fun _ => (1:ℝ))
        (fun i => ‖b (firstEdge l i)‖+‖b (secondEdge l i)‖)
      norm_num [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin] at h
      have hpoint : (∑ i : PathIndex,(‖b (firstEdge l i)‖+‖b (secondEdge l i)‖)^2) ≤
          2*∑ i : PathIndex,(‖b (firstEdge l i)‖^2+‖b (secondEdge l i)‖^2) := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (‖b (firstEdge l i)‖-‖b (secondEdge l i)‖)]
      exact h.trans ((mul_le_mul_of_nonneg_left hpoint (by norm_num : (0:ℝ) ≤ 16)).trans_eq
        (by rw [←mul_assoc]; norm_num))
    _ = _ := by
      rw [←mul_sum]
      simp only [firstEdge,secondEdge,SU2WilsonAveragedRooted.sum_cells_pair n (fun e => ‖b e‖^2)]
      ring

private theorem sum_norm_mul_rowSpeed_le {n : ℕ} (a : Link 4 n → Vector)
    (b : Link 4 (doubleIndex n) → Vector) :
    (∑ l,‖a l‖*rowSpeed b l) ≤
      8*Real.sqrt (∑ l,‖a l‖^2)*Real.sqrt (∑ e,‖b e‖^2) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun l => ‖a l‖) (rowSpeed b)).trans ?_
  have h := Real.sqrt_le_sqrt (sum_rowSpeed_sq_le b)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),show Real.sqrt 64 = 8 by
    rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
  rw [show (8:ℝ)*Real.sqrt (∑ l,‖a l‖^2)*Real.sqrt (∑ e,‖b e‖^2) =
    Real.sqrt (∑ l,‖a l‖^2)*(8*Real.sqrt (∑ e,‖b e‖^2)) by ring]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- The two nonradial terms on the absolute rooted section. -/
def rootedForceCore {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  let r := average (rowRate X b l)
  s*⟪quaternion (V l)-mean X l,quaternion (V l)*imaginary (a l)-r⟫_ℝ -
    coefficient s*⟪mean X l,r⟫_ℝ

/-- The quadratic comparison force at the reference lift of the retained
field. The same ambient tangent chords can be passed to adjacent layers. -/
def rootedKineticForce {n : ℕ} (s : ℝ) (V V₀ : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  let X₀ := referenceLift V₀
  kineticRowForce s (tangentChord (V l) (V₀ l)) (quaternion (V₀ l)*imaginary (a l))
    (fun i => pathChord (X (firstEdge l i)) (X (secondEdge l i)) (X₀ (firstEdge l i)) (X₀ (secondEdge l i)))
    (rowRate X₀ b l)

private theorem hasDerivAt_rowMean {n : ℕ} (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    HasDerivAt (fun t => mean (translateField X b t) l) (average (rowRate X b l)) 0 := by
  have he (t : ℝ) : mean (translateField X b t) l =
      (1/16:ℝ) • ∑ i : PathIndex,quaternion (translateField X b t (firstEdge l i)) *
        quaternion (translateField X b t (secondEdge l i)) := by
    simp only [mean,path_eq_gaugeFix_pair,translateField_rooted X hX b hb,quaternion_mul,firstEdge,secondEdge]
  have hd (e : Link 4 (doubleIndex n)) :
      HasDerivAt (fun t => quaternion (translateField X b t e))
        (quaternion (X e)*imaginary (b e)) 0 := by
    simpa only [translateField,quaternion_mul] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (b e)).const_mul (quaternion (X e))
  have hd' (i : PathIndex) :
      HasDerivAt (fun t => quaternion (translateField X b t (firstEdge l i)) *
        quaternion (translateField X b t (secondEdge l i))) (rowRate X b l i) 0 := by
    simpa only [translateField,zero_smul,expChart_zero,mul_one,rowRate,pathRate,mul_assoc,add_comm] using
      (hd (firstEdge l i)).fun_mul (hd (secondEdge l i))
  rw [funext he]
  exact (HasDerivAt.fun_sum (u := (univ : Finset PathIndex)) (fun i _ => hd' i)).const_smul (1/16:ℝ)

/-- The rooted force core is the derivative of the actual normalized row
with its already-controlled radial remainder removed. -/
theorem hasDerivAt_rootedForceCore {n : ℕ} (s : ℝ) (V : Field n)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    HasDerivAt (fun t => relativeKernelCost s (mean (translateField X b t) l)
        (translateField V a t l) - remainder s (mean (translateField X b t) l))
      (rootedForceCore s V X a b l) 0 := by
  let m := fun t => mean (translateField X b t) l
  let v := fun t => translateField V a t l
  have hm : HasDerivAt m (average (rowRate X b l)) 0 := hasDerivAt_rowMean X hX b hb l
  have hv : HasDerivAt (fun t => quaternion (v t)) (quaternion (V l)*imaginary (a l)) 0 := by
    simpa only [v,translateField,quaternion_mul] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (a l)).const_mul (quaternion (V l))
  have hrem : DifferentiableAt ℝ (fun t => remainder s (m t)) 0 :=
    ((WilsonFiniteKernelExtraction.contDiff_remainder s 1).differentiable (by norm_num)
      (m 0)).comp 0 hm.differentiableAt
  have h := (WilsonKernelForceRemainder.hasDerivAt_kernelScore s v m 0 hv.differentiableAt
    hm.differentiableAt).fun_sub hrem.hasDerivAt
  have hm₀ : m 0 = mean X l := by
    have hz : translateField X b 0 = X := by
      funext e
      simp only [translateField,zero_smul,expChart_zero,mul_one]
    simp only [m,hz]
  have hv₀ : v 0 = V l := by simp only [v,translateField,zero_smul,expChart_zero,mul_one]
  simp only [WilsonKernelForceRemainder.rowForce,add_sub_cancel_right,hv.deriv,hm.deriv,hm₀,hv₀] at h
  exact h

/-- The local squared radius on the physical links used by this row. -/
def rowChordSq {n : ℕ} (V V₀ : Field n) (X : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  ‖quaternion (V l)-quaternion (V₀ l)‖^2 +
    ∑ e ∈ SU2WilsonAveragedRegional.meanEdges n l,
      ‖quaternion (X e)-quaternion (referenceLift V₀ e)‖^2

private theorem firstEdge_mem {n : ℕ} (l : Link 4 n) (i : PathIndex) :
    firstEdge l i ∈ SU2WilsonAveragedRegional.meanEdges n l :=
  mem_biUnion.mpr ⟨i,mem_univ _,by simp [firstEdge]⟩

private theorem secondEdge_mem {n : ℕ} (l : Link 4 n) (i : PathIndex) :
    secondEdge l i ∈ SU2WilsonAveragedRegional.meanEdges n l :=
  mem_biUnion.mpr ⟨i,mem_univ _,by simp [secondEdge]⟩

/-- Global pointwise comparison of the actual rooted row with its
finite-width quadratic reference. Its constant is independent of volume
and does not depend on the least path-mean norm. -/
theorem rootedForceCore_error_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (V V₀ : Field n) (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    |rootedForceCore s V X a b l-rootedKineticForce s V V₀ X a b l| ≤
      (9*s+96)*rowChordSq V V₀ X l*(‖a l‖+rowSpeed b l) := by
  let M := rowChordSq V V₀ X l
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hv : ‖quaternion (V l)-quaternion (V₀ l)‖ ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _)))
  have he (e) (hm : e ∈ SU2WilsonAveragedRegional.meanEdges n l) :
      ‖quaternion (X e)-quaternion (referenceLift V₀ e)‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    exact (single_le_sum (f := fun k => ‖quaternion (X k)-quaternion (referenceLift V₀ k)‖^2)
      (fun _ _ => sq_nonneg _) hm).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hvel (i : PathIndex) : ‖b (firstEdge l i)‖+‖b (secondEdge l i)‖ ≤ rowSpeed b l :=
    single_le_sum (f := fun k => ‖b (firstEdge l k)‖+‖b (secondEdge l k)‖)
      (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ i)
  have hmean : mean X l = average (fun i => quaternion (X (firstEdge l i)*X (secondEdge l i))) := by
    simp only [mean,average,path_eq_gaugeFix_pair,hX,firstEdge,secondEdge]
  have h := alignedRow_force_error hs (Real.sqrt_nonneg M)
    (show 0 ≤ rowSpeed b l from sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (V l) (V₀ l) (fun i => X (firstEdge l i)) (fun i => X (secondEdge l i))
    (fun i => referenceLift V₀ (firstEdge l i)) (fun i => referenceLift V₀ (secondEdge l i))
    (a l) (fun i => b (firstEdge l i)) (fun i => b (secondEdge l i))
    (fun i => referenceLift_pair V₀ l.1 i l.2) hv (fun i => he _ (firstEdge_mem l i))
    (fun i => he _ (secondEdge_mem l i)) hvel
  dsimp only at h
  rw [←hmean,Real.sq_sqrt hM] at h
  exact h

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection continuous_rootedSection)
open SU2WilsonAveragedRegional (rootSupport card_rootSupport_le rootedSection_depends meanEdges meanSupport
  card_meanSupport_le)
open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonHistoryCollarConcentration (selectedPotential selectedPotential_nonneg selectedPotential_le
  continuous_selectedPotential)

/-- The squared chords on selected physical links are paid by precisely
the root coordinates on which those links depend. -/
theorem sum_chord_sq_rootedSection_le {n : ℕ} (R : Field n) (u : RootConfig n)
    (E : Finset (Link 4 (doubleIndex n))) :
    (∑ e ∈ E,‖quaternion (rootedSection n R u e)-quaternion (referenceLift R e)‖^2) ≤
      2*selectedPotential (E.biUnion (rootSupport n)) u := by
  let S := E.biUnion (rootSupport n)
  let w (i : RootIndex n) := if i ∈ S then u i else 1
  have hw (e) (he : e∈E) : rootedSection n R u e = rootedSection n R w e := by
    apply rootedSection_depends
    intro i hi
    exact (ite_eq_left (mem_biUnion.mpr ⟨e,he,hi⟩)).symm
  have hsum : (∑ i,potential (w i))=selectedPotential S u := by
    rw [←sum_subset (subset_univ S) (fun i _ hi => by
      simp only [w,ite_eq_right hi,SU2WilsonAssembly.Periodic.potential_one])]
    exact sum_congr rfl (fun i hi => by simp only [w,ite_eq_left hi])
  have hnorm (v r : SU2) : ‖quaternion v-quaternion r‖^2=2*potential (v*r⁻¹) := by
    rw [←WilsonActionTaylor.norm_relative_chord,SU2WilsonCoordinates.norm_quaternion_sub_one_sq]
  calc
    _ = 2*∑ e ∈ E,potential (rootedSection n R w e*(referenceLift R e)⁻¹) := by
      rw [mul_sum]
      exact sum_congr rfl (fun e he => by rw [hw e he,hnorm])
    _ ≤ 2*∑ e,potential (rootedSection n R w e*(referenceLift R e)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun e _ _ => (potential_bounds _).1))
        (by norm_num)
    _ = _ := by rw [SU2WilsonAveragedFixedRoot.fullDistance_rootedSection,hsum]

/-- A marked root potential can be read at the same embedded coordinates
of a longer history. -/
theorem selectedPotential_map {ι κ : Type*} (S : Finset ι) (e : ι ↪ κ) (u : κ → SU2) :
    selectedPotential (S.map e) u=selectedPotential S (fun i => u (e i)) := by
  simp only [selectedPotential,sum_map]

open MeasureTheory

/-- Convert a local potential source into a squared error bound with
polynomial dependence on the source budget. -/
theorem integral_sq_le_of_local_source {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (S : Finset ι)
    {h τ K d : ℝ} (hh : 0 ≤ h) (hτ : 0 < τ) (hd : (S.card:ℝ) ≤ d)
    (f : (ι → SU2) → ℝ) (hf : Continuous f)
    (hbound : ∀ w,|f w| ≤ K*selectedPotential S w)
    (hsource : (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (h*S.card)) :
    (∫ w,(f w)^2 ∂μ) ≤ (K/τ)^2*((2*h*d)^2+8) := by
  let F := selectedPotential S
  let c := h*d
  let g (w : ι → SU2) := Real.exp (τ*F w-c)
  let M := (K/τ)^2
  have hF : Continuous F := continuous_selectedPotential S
  have hc : 0 ≤ c := mul_nonneg hh ((Nat.cast_nonneg S.card).trans hd)
  have hg : Continuous g := (((continuous_const.mul hF).sub continuous_const).rexp)
  have hE : (∫ w,g w ∂μ) ≤ 1 := by
    simp_rw [g,Real.exp_sub,div_eq_mul_inv]
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hsource.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hd hh))) (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq ?_
    exact mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hp (w) : (f w)^2 ≤ M*((2*c)^2+8*g w) := by
    have ht := Mettapedia.ProbabilityTheory.FiniteExponentialSources.power_le_shifted_exp
      (mul_nonneg hτ.le (selectedPotential_nonneg S w)) hc 2
    have ht' : (τ*F w)^2 ≤ (2*c)^2+8*g w := by
      norm_num at ht
      exact ht
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hbound w) 2
    rw [sq_abs] at hb
    calc
      _ ≤ (K*F w)^2 := hb
      _ = M*(τ*F w)^2 := by dsimp [M]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)
  have hi : Integrable (fun w => (f w)^2) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hf.pow 2)
  have hg' : Integrable g μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hg
  refine (integral_mono hi (((integrable_const _).add (hg'.const_mul 8)).const_mul M) hp).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hg'.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  calc
    _ ≤ M*((2*c)^2+8*1) := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE (by norm_num))) (sq_nonneg _)
    _ = _ := by dsimp [M,c]; ring

attribute [local fun_prop] Quaternion.continuous_im

open SU2WilsonCoordinates (continuous_quaternion)

private lemma continuous_path_rate {Ω : Type*} [TopologicalSpace Ω] {x y : Ω → SU2}
    (hx : Continuous x) (hy : Continuous y) (b c : Vector) :
    Continuous (fun w => pathRate (x w) (y w) b c) := by
  have hf := continuous_quaternion.comp hx
  have hg := continuous_quaternion.comp hy
  have h := ((hf.mul_const (imaginary b)).mul hg).add ((hf.mul hg).mul_const (imaginary c))
  exact h

private lemma continuous_row_average {n : ℕ} (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    Continuous (fun X : Field (doubleIndex n) => average (rowRate X b l)) := by
  have hr (i : PathIndex) : Continuous (fun X : Field (doubleIndex n) => rowRate X b l i) :=
    continuous_path_rate (continuous_apply (firstEdge l i)) (continuous_apply (secondEdge l i))
      (b (firstEdge l i)) (b (secondEdge l i))
  have h := (continuous_finsetSum univ (fun i _ => hr i)).const_smul (1/16:ℝ)
  exact h

private lemma continuous_tangent_chord {Ω : Type*} [TopologicalSpace Ω] {x : Ω → SU2}
    (hx : Continuous x) (v : SU2) : Continuous (fun w => tangentChord (x w) v) := by
  have h := (Quaternion.continuous_im.comp
    (continuous_quaternion.comp (hx.mul_const v⁻¹))).mul_const (quaternion v)
  exact h

private lemma continuous_kinetic_force {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}
    (s : ℝ) (R : Field n) (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) {V : Ω → Field n} {X : Ω → Field (doubleIndex n)} (hV : Continuous V) (hX : Continuous X) :
    Continuous (fun w => rootedKineticForce s (V w) R (X w) a b l) := by
  let Y := referenceLift R
  let v := quaternion (R l)*imaginary (a l)
  let r := rowRate Y b l
  have hc (e : Link 4 (doubleIndex n)) := continuous_tangent_chord ((continuous_apply e).comp hX) (Y e)
  have hp (i : PathIndex) := ((hc (firstEdge l i)).mul_const (quaternion (Y (secondEdge l i)))).add
    ((hc (secondEdge l i)).const_mul (quaternion (Y (firstEdge l i))))
  have hm := (continuous_finsetSum univ (fun i _ => hp i)).const_smul (1/16:ℝ)
  have hh := (continuous_tangent_chord ((continuous_apply l).comp hV) (R l)).sub hm
  have hL := (hh.inner (continuous_const (y := v - average r)) (𝕜 := ℝ)).const_mul s
  have hR := continuous_finsetSum univ fun i _ =>
    ((hp i).sub hm).inner (continuous_const (y := r i)) (𝕜 := ℝ)
  have h := hL.add ((hR.const_mul (1/16:ℝ)).const_mul (coefficient s))
  exact h

private theorem continuous_rowForce_error {n : ℕ} (s : ℝ) (R : Field n)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n) =>
      rootedForceCore s p.1 p.2 a b l-rootedKineticForce s p.1 R p.2 a b l) := by
  let P := Field n × Field (doubleIndex n)
  have hV : Continuous (fun p : P => p.1) := continuous_fst
  have hX : Continuous (fun p : P => p.2) := continuous_snd
  have hv := continuous_quaternion.comp ((continuous_apply l).comp hV)
  have hm := (SU2WilsonAveragedPaths.continuous_mean l).comp hX
  have hr := (continuous_row_average b l).comp hX
  have hL := (((hv.sub hm).inner ((hv.mul_const (imaginary (a l))).sub hr) (𝕜 := ℝ)).const_mul s).sub
    ((hm.inner hr (𝕜 := ℝ)).const_mul (coefficient s))
  have h := hL.sub (continuous_kinetic_force s R a b l hV hX)
  exact h

/-- A local exponential source on at most thirty-three roots pays the
quadratic comparison error in the exact nonradial force. The retained
output may fluctuate in the same measure as all incoming paths. -/
theorem rootedForceCore_mean_sq_of_source {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (e : RootIndex n ↪ ι)
    (W : (ι → SU2) → Field n) (R : Field n) (hW : Continuous W)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n)
    (D : Finset ι) (hD : D.card ≤ 1)
    (hWl : ∀ w,‖quaternion (W w l)-quaternion (R l)‖^2 ≤ 2*selectedPotential D w)
    {s τ h : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hsource : ∀ S : Finset ι,
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (h*S.card)) :
    let X (w : ι → SU2) := rootedSection n R (fun i => w (e i))
    (∫ w,(rootedForceCore s (W w) (X w) a b l-rootedKineticForce s (W w) R (X w) a b l)^2 ∂μ) ≤
      (4*(9*s+96)*(‖a l‖+rowSpeed b l)/τ)^2*((66*h)^2+8) := by
  intro X
  let S₁ := (meanSupport n l).map e
  let S := D ∪ S₁
  let K := 4*(9*s+96)*(‖a l‖+rowSpeed b l)
  let f (w : ι → SU2) :=
    rootedForceCore s (W w) (X w) a b l-rootedKineticForce s (W w) R (X w) a b l
  have hK₀ : 0 ≤ (9*s+96)*(‖a l‖+rowSpeed b l) := by
    apply mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) ?_)
    exact sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcard : (S.card:ℝ) ≤ 33 := by
    have h₁ : S₁.card ≤ 32 := by
      simpa only [S₁,card_map] using card_meanSupport_le n l
    have h : S.card ≤ 33 := (card_union_le D S₁).trans (add_le_add hD h₁)
    exact_mod_cast h
  have hcoord : Continuous (fun w : ι → SU2 => fun i : RootIndex n => w (e i)) :=
    continuous_pi fun i => continuous_apply (e i)
  have hX : Continuous X := (continuous_rootedSection n R).comp hcoord
  let fields (w : ι → SU2) : Field n × Field (doubleIndex n) := (W w,X w)
  have hfields : Continuous fields := hW.prodMk hX
  have hf : Continuous f := by
    have h := (continuous_rowForce_error s R a b l).comp hfields
    simpa only [Function.comp_def,fields,Prod.fst,Prod.snd] using h
  have hbound (w) : |f w| ≤ K*selectedPotential S w := by
    have h₁ : (∑ k ∈ meanEdges n l,‖quaternion (X w k)-quaternion (referenceLift R k)‖^2) ≤
        2*selectedPotential S₁ w := by
      rw [selectedPotential_map]
      exact sum_chord_sq_rootedSection_le R (fun i => w (e i)) (meanEdges n l)
    have hchord : rowChordSq (W w) R (X w) l ≤ 4*selectedPotential S w := by
      have hD' := selectedPotential_le (show D ⊆ S from subset_union_left) w
      have hS' := selectedPotential_le (show S₁ ⊆ S from subset_union_right) w
      unfold rowChordSq
      linarith only [hWl w,h₁,hD',hS']
    have hroot : gaugeFix (X w) = X w := SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
    calc
      _ ≤ (9*s+96)*rowChordSq (W w) R (X w) l*(‖a l‖+rowSpeed b l) :=
        rootedForceCore_error_le hs (W w) R (X w) hroot a b l
      _ = ((9*s+96)*(‖a l‖+rowSpeed b l))*rowChordSq (W w) R (X w) l := by ring
      _ ≤ ((9*s+96)*(‖a l‖+rowSpeed b l))*(4*selectedPotential S w) :=
        mul_le_mul_of_nonneg_left hchord hK₀
      _ = _ := by unfold K; ring
  have hmoment := integral_sq_le_of_local_source μ S hh hτ hcard f hf hbound (hsource S)
  rw [show 2*h*(33:ℝ) = 66*h by ring] at hmoment
  exact hmoment

open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedRootMap)
open SU2WilsonAveragedRelativeEntropy (coarsestField)
open SU2WilsonAveragedLines (olderField olderIndex olderField_fixedRootMap)
open WilsonKernelForceRemainder (coarsestRoots coarsest_fixedRoot_eq)
open WilsonHistoryCollarConcentration (pinnedLaw pinnedLaw_probability pinned_curved_local_exponential_moment
  curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget)

/-- Both adjacent normalized kernels have quadratic nonradial force
errors in the same full pinned Wilson history. The middle field is
integrated in both bounds and its chord is taken at the same reference. -/
theorem pinned_curved_two_layer_forceCore_mean_sq (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n (j+1))) (z : NoiseConfig n (j+1))
    (hpin : ∀ i∈P,β*potential (z i) ≤ uP)
    (b : Link 4 (doubleIndex n) → Vector) (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) :
    let s := α*β
    let τ := β*curvedNoiseSourceRate α (j+1)
    let H := max 0 (2*curvedShellBudget α (j+1) uV uP+1)
    let μ := pinnedLaw n (j+1) β α V P z
    let X (w : NoiseConfig n (j+1)) := coarsestField n (j+1) (fixedRootMap n (j+1) V w)
    let Y (w : NoiseConfig n (j+1)) := olderField n j (fixedRootMap n (j+1) V w)
    let C := (4*(9*s+96)/τ)^2*((66*H)^2+8)
    (∀ l : Link 4 n,
      (∫ w,(rootedForceCore s V (X w) 0 b l-rootedKineticForce s V V (X w) 0 b l)^2 ∂μ) ≤
        C*(rowSpeed b l)^2) ∧
    (∀ l : Link 4 (doubleIndex n),
      (∫ w,(rootedForceCore s (X w) (Y w) b c l-
        rootedKineticForce s (X w) (referenceLift V) (Y w) b c l)^2 ∂μ) ≤
        C*(‖b l‖+rowSpeed c l)^2) := by
  intro s τ H μ X Y C
  let : IsProbabilityMeasure μ := pinnedLaw_probability n (j+1) β α V P z
  have hτ : 0 < τ := mul_pos hβ (curvedNoiseSourceRate_pos hα _)
  have hH : 0 ≤ H := le_max_left _ _
  have hs : 0 ≤ s := mul_nonneg hα.le hβ.le
  have hsource (S : Finset (NoiseIndex n (j+1))) :
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card) :=
    (pinned_curved_local_exponential_moment hα (j+1) hβ huV huP n V hV P z hpin S).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hX (w : NoiseConfig n (j+1)) : X w =
      rootedSection n V (fun i => w (coarsestRoots n (j+1) i)) := coarsest_fixedRoot_eq n (j+1) V w
  have hY (w : NoiseConfig n (j+1)) : Y w =
      rootedSection (doubleIndex n) (referenceLift V) (fun i => w (olderIndex n j i)) :=
    olderField_fixedRootMap n V j w
  constructor
  · intro l
    simp_rw [hX]
    have h := rootedForceCore_mean_sq_of_source μ (coarsestRoots n (j+1)) (fun _ => V) V
      continuous_const 0 b l ∅ (by simp) (by intro w; simp [selectedPotential]) hs hτ hH hsource
    refine h.trans_eq ?_
    simp only [Pi.zero_apply,norm_zero,zero_add]
    dsimp [C]
    ring
  · intro l
    let D := (rootSupport n l).map (coarsestRoots n (j+1))
    have hD : D.card ≤ 1 := by simpa only [D,card_map] using card_rootSupport_le n l
    have hc : Continuous X := by
      rw [funext hX]
      exact (continuous_rootedSection n V).comp (continuous_pi fun i => continuous_apply _)
    have hD' (w : NoiseConfig n (j+1)) :
        ‖quaternion (X w l)-quaternion (referenceLift V l)‖^2 ≤ 2*selectedPotential D w := by
      rw [hX,selectedPotential_map]
      simpa only [singleton_biUnion,sum_singleton] using
        sum_chord_sq_rootedSection_le V (fun i => w (coarsestRoots n (j+1) i)) {l}
    simp_rw [hY]
    have h := rootedForceCore_mean_sq_of_source μ (olderIndex n j) X (referenceLift V)
      hc b c l D hD hD' hs hτ hH hsource
    refine h.trans_eq ?_
    dsimp [C]
    ring


/-- One raw pin score in the original incoming kernel. -/
def pinForceRow {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (l : Link 4 n) : ℝ :=
  -s*⟪quaternion (V l)*imaginary (a l),mean X l⟫_ℝ

theorem incomingPinScore_eq_sum {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) :
    WilsonCrossingRotation.incomingPinScore s V a X = ∑ l,pinForceRow s V X a l := by
  simp only [WilsonCrossingRotation.incomingPinScore,pinForceRow,mul_sum]

/-- Variation of a raw pin score along the incoming physical links. -/
def pinForceContact {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  -s*⟪quaternion (V l)*imaginary (a l),average (rowRate X b l)⟫_ℝ

theorem hasDerivAt_pinForceRow {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (hX : gaugeFix X = X) (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    HasDerivAt (fun t => pinForceRow s V (translateField X b t) a l)
      (pinForceContact s V X a b l) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (quaternion (V l)*imaginary (a l))).inner ℝ
    (hasDerivAt_rowMean X hX b hb l)
  simpa only [pinForceRow,pinForceContact,inner_zero_left,add_zero] using h.const_mul (-s)

theorem hasDerivAt_incomingPinScore {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (hX : gaugeFix X = X) (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) :
    HasDerivAt (fun t => WilsonCrossingRotation.incomingPinScore s V a (translateField X b t))
      (∑ l,pinForceContact s V X a b l) 0 := by
  simp_rw [incomingPinScore_eq_sum]
  exact HasDerivAt.fun_sum fun l _ => hasDerivAt_pinForceRow s V X hX a b hb l

@[fun_prop] theorem continuous_pinForceContact {n : ℕ} (s : ℝ) (V : Field n)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    Continuous (fun X : Field (doubleIndex n) => pinForceContact s V X a b l) := by
  have h := ((continuous_const (y := quaternion (V l)*imaginary (a l))).inner
    (continuous_row_average b l) (𝕜 := ℝ)).const_mul (-s)
  exact h

private theorem inner_rightVelocity_self (v : SU2) (a : Vector) :
    ⟪quaternion v*imaginary a,quaternion v⟫_ℝ=0 := by
  have h : ⟪quaternion v*imaginary a,quaternion v⟫_ℝ =
      -⟪quaternion v*imaginary a,quaternion v⟫_ℝ := by
    nth_rw 2 [real_inner_comm]
    simp only [Quaternion.inner_def,star_mul,SU2WilsonAveragedHessian.imaginary_star,
      neg_mul,mul_neg,Quaternion.re_neg,neg_neg,mul_assoc]
  linarith only [h]

/-- The linear pin force is the output-slot pairing of the very same
quadratic kernel used for the held force. -/
theorem pinForceRow_error_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (V : Field n)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (a : Link 4 n → Vector) (l : Link 4 n) :
    |pinForceRow s V X a l-rootedKineticForce s V V X a 0 l| ≤
      2*s*‖a l‖*∑ e ∈ meanEdges n l,
        ‖quaternion (X e)-quaternion (referenceLift V e)‖^2 := by
  let R := referenceLift V
  let p (i : PathIndex) := quaternion (X (firstEdge l i)*X (secondEdge l i))
  let t (i : PathIndex) := pathChord (X (firstEdge l i)) (X (secondEdge l i))
    (R (firstEdge l i)) (R (secondEdge l i))
  let u := quaternion (V l)*imaginary (a l)
  let M := ∑ e ∈ meanEdges n l, ‖quaternion (X e)-quaternion (R e)‖^2
  have hmean : mean X l = SU2WilsonAveragedCurvature.average p := by
    simp only [mean,SU2WilsonAveragedCurvature.average,p,path_eq_gaugeFix_pair,hX,firstEdge,secondEdge]
  have hnorm : ‖mean X l-quaternion (V l)-SU2WilsonAveragedCurvature.average t‖ ≤ 2*M := by
    rw [hmean,←average_const (quaternion (V l)),←average_sub,←average_sub]
    apply norm_average_le
    intro i
    have hp :
        ‖p i-quaternion (V l)-t i‖ ≤ ‖quaternion (X (firstEdge l i))-quaternion (R (firstEdge l i))‖^2 +
          ‖quaternion (X (secondEdge l i))-quaternion (R (secondEdge l i))‖^2 := by
      rw [←referenceLift_pair V l.1 i l.2]
      exact pathChord_error_le _ _ _ _
    have hmass (e) (he : e ∈ meanEdges n l) :
        ‖quaternion (X e)-quaternion (R e)‖^2 ≤ M :=
      single_le_sum (f := fun k => ‖quaternion (X k)-quaternion (R k)‖^2)
        (fun _ _ => sq_nonneg _) he
    exact hp.trans (by linarith only [hmass _ (firstEdge_mem l i),hmass _ (secondEdge_mem l i)])
  have hvel : rowRate R 0 l = 0 := by funext i; simp [rowRate,pathRate]
  have htan : tangentChord (V l) (V l) = 0 := by
    simp [tangentChord,relativeScore]
  have hz : SU2WilsonAveragedCurvature.average (0 : PathIndex → ℍ) = 0 := average_const 0
  have hkin : rootedKineticForce s V V X a 0 l = -s*⟪u,SU2WilsonAveragedCurvature.average t⟫_ℝ := by
    change kineticRowForce s (tangentChord (V l) (V l)) u t (rowRate R 0 l) = _
    simp only [kineticRowForce,hvel,htan,hz,zero_sub,sub_zero,inner_neg_left,Pi.zero_apply,
      inner_zero_right,sum_const_zero,mul_zero,add_zero,neg_mul,mul_neg,
      real_inner_comm (SU2WilsonAveragedCurvature.average t) u]
  rw [hkin]
  have he : pinForceRow s V X a l - -s*⟪u,SU2WilsonAveragedCurvature.average t⟫_ℝ =
      -s*⟪u,mean X l-quaternion (V l)-SU2WilsonAveragedCurvature.average t⟫_ℝ := by
    unfold pinForceRow
    simp only [inner_sub_right,show ⟪u,quaternion (V l)⟫_ℝ=0 from inner_rightVelocity_self _ _,sub_zero]
    ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg hs]
  have hu : ‖u‖=‖a l‖ := by simp [u,norm_mul,norm_quaternion,norm_imaginary]
  calc
    _ ≤ s*(‖u‖*(2*M)) := by
      gcongr
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    _ = _ := by rw [hu]; unfold M R; ring

/-- The raw pin force and its common quadratic reference have a bounded
row error at thermal scale under the full two-kernel history. -/
theorem pinned_curved_pinForceRow_mean_sq (n : ℕ) {β uV uP : ℝ}
    (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n 1)) (z : NoiseConfig n 1)
    (hpin : ∀ i∈P,β*potential (z i) ≤ uP)
    (a : Link 4 n → Vector) (l : Link 4 n) :
    let s := 4*β
    let τ := β*curvedNoiseSourceRate 4 1
    let H := max 0 (2*curvedShellBudget 4 1 uV uP+1)
    let μ := pinnedLaw n 1 β 4 V P z
    let X (w : NoiseConfig n 1) := coarsestField n 1 (fixedRootMap n 1 V w)
    (∫ w,(pinForceRow s V (X w) a l-rootedKineticForce s V V (X w) a 0 l)^2 ∂μ) ≤
      (4*s*‖a l‖/τ)^2*((64*H)^2+8) := by
  intro s τ H μ X
  let e := coarsestRoots n 1
  let S := (meanSupport n l).map e
  let f (w : NoiseConfig n 1) := pinForceRow s V (X w) a l-rootedKineticForce s V V (X w) a 0 l
  let : IsProbabilityMeasure μ := pinnedLaw_probability n 1 β 4 V P z
  have hs : 0 ≤ s := mul_nonneg (by norm_num) hβ.le
  have hτ : 0 < τ := mul_pos hβ (curvedNoiseSourceRate_pos (by norm_num : (0:ℝ)<4) 1)
  have hH : 0 ≤ H := le_max_left _ _
  have hsource : (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card) :=
    (pinned_curved_local_exponential_moment (by norm_num : (0:ℝ)<4) 1 hβ huV huP n V hV P z hpin
      S).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hS : (S.card:ℝ) ≤ 32 := by
    have h : S.card ≤ 32 := by simpa only [S,card_map] using card_meanSupport_le n l
    exact_mod_cast h
  have hX (w : NoiseConfig n 1) : X w = rootedSection n V (fun i => w (e i)) :=
    coarsest_fixedRoot_eq n 1 V w
  have hcoord : Continuous (fun w : NoiseConfig n 1 => fun i : RootIndex n => w (e i)) :=
    continuous_pi fun i => continuous_apply (e i)
  have hcont : Continuous X := by
    rw [funext hX]
    exact (continuous_rootedSection n V).comp hcoord
  have hF : Continuous (fun U : Field (doubleIndex n) =>
      pinForceRow s V U a l-rootedKineticForce s V V U a 0 l) := by
    have hL := ((continuous_const (y := quaternion (V l)*imaginary (a l))).inner
      (SU2WilsonAveragedPaths.continuous_mean l) (𝕜 := ℝ)).const_mul (-s)
    have h := hL.sub (continuous_kinetic_force s V a 0 l (continuous_const (y := V)) continuous_id)
    exact h
  have hf : Continuous f := by
    have h := hF.comp hcont
    simpa only [f,Function.comp_def] using h
  have hlocal (w : NoiseConfig n 1) : |f w| ≤ (4*s*‖a l‖)*selectedPotential S w := by
    have hm : (∑ k ∈ meanEdges n l,‖quaternion (X w k)-quaternion (referenceLift V k)‖^2) ≤
        2*selectedPotential S w := by
      rw [hX,selectedPotential_map]
      exact sum_chord_sq_rootedSection_le V (fun i => w (e i)) (meanEdges n l)
    have hg : gaugeFix (X w) = X w := by
      rw [hX]
      exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
    calc
      _ ≤ 2*s*‖a l‖*∑ k ∈ meanEdges n l,
          ‖quaternion (X w k)-quaternion (referenceLift V k)‖^2 :=
        pinForceRow_error_le hs V (X w) hg a l
      _ ≤ (2*s*‖a l‖)*(2*selectedPotential S w) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have h := integral_sq_le_of_local_source μ S hH hτ hS f hf hlocal hsource
  rwa [show 2*H*(32:ℝ)=64*H by ring] at h

private theorem rootedSection_chord_moments {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (e : RootIndex n ↪ ι) (R : Field n)
    {τ h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h)
    (hsource : ∀ S : Finset ι,
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (h*S.card))
    (k : Link 4 (doubleIndex n)) :
    let δ (w : ι → SU2) := ‖quaternion (rootedSection n R (fun i => w (e i)) k) -
      quaternion (referenceLift R k)‖
    (∫ w,(δ w)^2 ∂μ) ≤ 2*h/τ ∧ (∫ w,δ w ∂μ) ≤ Real.sqrt (2*h/τ) := by
  intro δ
  let S := (rootSupport n k).map e
  have hc : Continuous δ := by
    have hcoord : Continuous (fun w : ι → SU2 => fun i : RootIndex n => w (e i)) :=
      continuous_pi fun i => continuous_apply (e i)
    have hfield : Continuous (fun w : ι → SU2 => rootedSection n R (fun i => w (e i))) :=
      (continuous_rootedSection n R).comp hcoord
    exact ((SU2WilsonCoordinates.continuous_quaternion.comp
      ((continuous_apply k).comp hfield)).sub continuous_const).norm
  have hcard : (S.card:ℝ) ≤ 1 := by
    exact_mod_cast (show S.card ≤ 1 by simpa only [S,card_map] using card_rootSupport_le n k)
  have hlocal (w : ι → SU2) : (δ w)^2 ≤ 2*selectedPotential S w := by
    change (δ w)^2 ≤ 2*selectedPotential ((rootSupport n k).map e) w
    rw [selectedPotential_map]
    simpa only [singleton_biUnion,sum_singleton,δ] using
      sum_chord_sq_rootedSection_le R (fun i => w (e i)) {k}
  have hΦ := continuous_selectedPotential S
  have hex : Continuous (fun w => τ*selectedPotential S w) := continuous_const.mul hΦ
  have hi {f : (ι → SU2) → ℝ} (hf : Continuous f) : Integrable f μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf
  have hlog := Real.log_le_log (Real.exp_pos _) ((convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hi hex) (hi hex.rexp)).trans (hsource S))
  rw [Real.log_exp,Real.log_exp,integral_const_mul] at hlog
  have hm : (∫ w,selectedPotential S w ∂μ) ≤ h/τ :=
    (le_div_iff₀ hτ).mpr (by linarith only [hlog,mul_le_mul_of_nonneg_left hcard hh])
  have hsq : (∫ w,(δ w)^2 ∂μ) ≤ 2*h/τ := by
    have hmono := integral_mono (hi (hc.pow 2)) (hi (continuous_const.mul hΦ)) hlocal
    change (∫ w,(δ w)^2 ∂μ) ≤ ∫ w,2*selectedPotential S w ∂μ at hmono
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))
  refine ⟨hsq,Real.le_sqrt_of_sq_le ?_⟩
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun w => Set.mem_Ici.mpr (norm_nonneg _))
    (hi hc) (hi (hc.pow 2))
  exact hj.trans hsq

private theorem integral_pinForceContact_sub_le_of_path {n : ℕ} {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (V : Field n) (R : Field (doubleIndex n)) (X : Ω → Field (doubleIndex n)) (hX : Continuous X)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hpath : ∀ l i, |∫ w,⟪quaternion (V l)*imaginary (a l),rowRate (X w) b l i-rowRate R b l i⟫_ℝ ∂μ| ≤
      A*‖a l‖*(‖b (firstEdge l i)‖+‖b (secondEdge l i)‖)) :
    |(∫ w,∑ l,pinForceContact s V (X w) a b l ∂μ) -
      ∑ l,pinForceContact s V R a b l| ≤
      (s*A/2)*Real.sqrt (∑ l,‖a l‖^2)*Real.sqrt (∑ e,‖b e‖^2) := by
  let C (l : Link 4 n) (w : Ω) := pinForceContact s V (X w) a b l-pinForceContact s V R a b l
  let G (l : Link 4 n) (i : PathIndex) (w : Ω) :=
    ⟪quaternion (V l)*imaginary (a l),rowRate (X w) b l i-rowRate R b l i⟫_ℝ
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf
  have hC (l : Link 4 n) : Integrable (C l) μ :=
    hi (((continuous_pinForceContact s V a b l).comp hX).sub continuous_const)
  have hG (l : Link 4 n) (i : PathIndex) : Integrable (G l i) μ := by
    apply hi
    have hf := (continuous_apply (firstEdge l i)).comp hX
    have hg := (continuous_apply (secondEdge l i)).comp hX
    have hp := continuous_path_rate hf hg (b (firstEdge l i)) (b (secondEdge l i))
    have h := (continuous_const (y := quaternion (V l)*imaginary (a l))).inner
      (hp.sub (continuous_const (y := rowRate R b l i))) (𝕜 := ℝ)
    exact h
  have hrow (l : Link 4 n) : |∫ w,C l w ∂μ| ≤ (s*A/16)*‖a l‖*rowSpeed b l := by
    have he (w : Ω) : C l w = (-s/16)*∑ i,G l i w := by
      unfold C pinForceContact
      rw [←mul_sub,←inner_sub_right,←average_sub]
      simp only [SU2WilsonAveragedCurvature.average,real_inner_smul_right,inner_sum,G]
      ring
    simp_rw [he]
    rw [integral_const_mul,integral_finsetSum univ (f := G l) (fun i _ => hG l i),abs_mul,abs_div,
      abs_neg,abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    calc
      _ ≤ (s/16)*∑ i,|∫ w,G l i w ∂μ| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (s/16)*∑ i, A*‖a l‖*(‖b (firstEdge l i)‖+‖b (secondEdge l i)‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpath l i) (by positivity)
      _ = _ := by rw [←mul_sum]; unfold rowSpeed; ring
  have he : (∫ w,∑ l,pinForceContact s V (X w) a b l ∂μ) - ∑ l,pinForceContact s V R a b l =
      ∑ l,∫ w,C l w ∂μ := by
    have hsum : Integrable (fun w => ∑ l,pinForceContact s V (X w) a b l) μ := by
      apply hi
      exact continuous_finsetSum univ (fun l _ => (continuous_pinForceContact s V a b l).comp hX)
    rw [←integral_finsetSum univ (f := C) (fun l _ => hC l)]
    simp only [C,sum_sub_distrib]
    rw [integral_sub hsum (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [he]
  calc
    _ ≤ ∑ l,|∫ w,C l w ∂μ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l,(s*A/16)*‖a l‖*rowSpeed b l := sum_le_sum fun l _ => hrow l
    _ = (s*A/16)*(∑ l,‖a l‖*rowSpeed b l) := by simp_rw [mul_assoc]; rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_norm_mul_rowSpeed_le a b) (by positivity)).trans_eq (by ring)

private theorem abs_integral_inner_pathRate_sub_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y : Ω → SU2) (hx : Continuous x) (hy : Continuous y) (x₀ y₀ : SU2)
    (u : ℍ) (b c : Vector) {d : ℝ}
    (hdx : (∫ w,‖quaternion (x w)-quaternion x₀‖ ∂μ) ≤ d)
    (hdy : (∫ w,‖quaternion (y w)-quaternion y₀‖ ∂μ) ≤ d) :
    |∫ w,⟪u,pathRate (x w) (y w) b c-pathRate x₀ y₀ b c⟫_ℝ ∂μ| ≤ 2*d*‖u‖*(‖b‖+‖c‖) := by
  let F (w : Ω) := ⟪u,pathRate (x w) (y w) b c-pathRate x₀ y₀ b c⟫_ℝ
  let X (w : Ω) := ‖quaternion (x w)-quaternion x₀‖
  let Y (w : Ω) := ‖quaternion (y w)-quaternion y₀‖
  let B := ‖u‖*(‖b‖+‖c‖)
  have hF : Continuous F := by
    have h := (continuous_const (y := u)).inner
      ((continuous_path_rate hx hy b c).sub (continuous_const (y := pathRate x₀ y₀ b c))) (𝕜 := ℝ)
    exact h
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf
  have hp (w : Ω) : |F w| ≤ B*(X w+Y w) := by
    unfold F B X Y
    rw [mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_pathRate_sub_le _ _ _ _ _ _) (norm_nonneg _))
  calc
    _ ≤ ∫ w,|F w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w,B*(X w+Y w) ∂μ := integral_mono (hi hF.abs) (hi (continuous_const.mul (hX.add hY))) hp
    _ = B*((∫ w,X w ∂μ)+(∫ w,Y w ∂μ)) := by rw [integral_const_mul,integral_add (hi hX) (hi hY)]
    _ ≤ B*(2*d) := mul_le_mul_of_nonneg_left (by linarith only [hdx,hdy]) (by positivity)
    _ = _ := by unfold B; ring

/-- The exact incoming mixed pin contact has a volume-uniform square-summed
comparison under the full pinned law. No support-size restriction on
either of the two directions is needed. -/
theorem pinned_curved_pinForceContact_sub_le (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n j)) (z : NoiseConfig n j)
    (hpin : ∀ i∈P,β*potential (z i) ≤ uP)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) :
    let s := α*β
    let τ := β*curvedNoiseSourceRate α j
    let H := max 0 (2*curvedShellBudget α j uV uP+1)
    let μ := pinnedLaw n j β α V P z
    let X (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
    |(∫ w,∑ l,pinForceContact s V (X w) a b l ∂μ) -
      ∑ l,pinForceContact s V (referenceLift V) a b l| ≤
      s*Real.sqrt (2*H/τ)*Real.sqrt (∑ l,‖a l‖^2)*Real.sqrt (∑ e,‖b e‖^2) := by
  intro s τ H μ X
  let : IsProbabilityMeasure μ := pinnedLaw_probability n j β α V P z
  let e := coarsestRoots n j
  have hτ : 0 < τ := mul_pos hβ (curvedNoiseSourceRate_pos hα _)
  have hH : 0 ≤ H := le_max_left _ _
  have hsource (S : Finset (NoiseIndex n j)) :
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card) :=
    (pinned_curved_local_exponential_moment hα j hβ huV huP n V hV P z hpin S).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hX (w : NoiseConfig n j) : X w = rootedSection n V (fun i => w (e i)) :=
    coarsest_fixedRoot_eq n j V w
  have hc : Continuous X := by
    rw [funext hX]
    exact (continuous_rootedSection n V).comp (continuous_pi fun i => continuous_apply (e i))
  let d := Real.sqrt (2*H/τ)
  have hmom (k : Link 4 (doubleIndex n)) :
      (∫ w,‖quaternion (X w k)-quaternion (referenceLift V k)‖ ∂μ) ≤ d := by
    simp_rw [hX]
    exact (rootedSection_chord_moments μ e V hτ hH hsource k).2
  have hp := integral_pinForceContact_sub_le_of_path μ (mul_nonneg hα.le hβ.le)
    (show 0 ≤ 2*d by positivity) V (referenceLift V) X hc a b (fun l i => by
      have h := abs_integral_inner_pathRate_sub_le μ
        (fun w => X w (firstEdge l i)) (fun w => X w (secondEdge l i))
        ((continuous_apply _).comp hc) ((continuous_apply _).comp hc)
        (referenceLift V (firstEdge l i)) (referenceLift V (secondEdge l i))
        (quaternion (V l)*imaginary (a l)) (b (firstEdge l i)) (b (secondEdge l i))
        (hmom _) (hmom _)
      simpa only [rowRate,norm_mul,norm_quaternion,one_mul,norm_imaginary] using h)
  refine hp.trans_eq ?_
  rw [show s*(2*d)/2 = s*d by ring]

private def pathRateLinear (b c : Vector) : ℍ × ℍ →ₗ[ℝ] ℍ where
  toFun p := p.1*(imaginary b+imaginary c)+imaginary b*p.2+p.2*imaginary c
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add]
    abel
  map_smul' r p := by
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,mul_smul_comm,smul_add]

private theorem norm_pathRateLinear_le (b c : Vector) (p q : ℍ) :
    ‖pathRateLinear b c (p,q)‖ ≤ (‖b‖+‖c‖)*(‖p‖+‖q‖) := by
  change ‖p*(imaginary b+imaginary c)+imaginary b*q+q*imaginary c‖ ≤ _
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans ?_
  simp only [norm_mul,norm_imaginary]
  have h := mul_le_mul_of_nonneg_left (norm_add_le (imaginary b) (imaginary c)) (norm_nonneg p)
  simp only [norm_imaginary] at h
  linarith only [h]

private theorem norm_pathRate_sub_linear_le (x y : SU2) (b c : Vector) :
    let d := quaternion x-1
    let e := quaternion y-1
    ‖pathRate x y b c-pathRate 1 1 b c-pathRateLinear b c (d,e)‖ ≤
      (‖b‖+‖c‖)*((‖d‖^2+‖e‖^2)/2) := by
  intro d e
  have h : pathRate x y b c-pathRate 1 1 b c-pathRateLinear b c (d,e) =
      d*imaginary b*e+d*e*imaginary c := by
    change pathRate x y b c-pathRate 1 1 b c-(d*(imaginary b+imaginary c)+imaginary b*e+e*imaginary c) = _
    simp only [pathRate,SU2WilsonCoordinates.quaternion_one]
    dsimp [d,e]
    noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_imaginary]
  calc
    _ = (‖b‖+‖c‖)*(‖d‖*‖e‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖d‖-‖e‖)]) (by positivity)

private def realPart (q : ℍ) : ℍ := q.re • (1:ℍ)

private theorem norm_realPart_chord (x : SU2) :
    ‖realPart (quaternion x-1)‖ = ‖quaternion x-1‖^2/2 := by
  rw [realPart,norm_smul,norm_one,mul_one,Real.norm_eq_abs,Quaternion.re_sub,Quaternion.re_one,
    SU2WilsonCoordinates.norm_quaternion_sub_one_sq]
  have h : (quaternion x).re-1 = -potential x := by
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,SU2WilsonCoordinates.scalar_eq_quaternion_re]
    ring
  rw [h,abs_neg,abs_of_nonneg (potential_bounds x).1]
  ring

open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight)
open SU2WilsonAveragedFiniteEnergy (fixedLaw fixedWeight_pos)
open SU2WilsonAveragedRegionalResponse.Conjugation
  (gaugeAct_constant_one historyCost_conjugate rootedSection_conjugate)
open SU2WilsonCoordinates (quaternionHalfTurn)
open WilsonCycleResponse (axisGroup)

/-- Simultaneous conjugation preserves the entire rooted posterior at
identity retention. The numerator and the normalizing partition refer
to the same Wilson history. -/
private theorem integral_fixedLaw_identity_conjugate (n j : ℕ) (β α : ℝ) (g : SU2)
    (F : C(NoiseConfig n j,ℝ)) :
    (∫ w,F (fun i => g*w i*g⁻¹) ∂fixedLaw n j β α 1) =
      ∫ w,F w ∂fixedLaw n j β α 1 := by
  let T : C(NoiseConfig n j,NoiseConfig n j) := ⟨fun w i => g*w i*g⁻¹, by
    exact continuous_pi fun i => (continuous_const.mul (continuous_apply i)).mul continuous_const⟩
  let W := fixedWeight n j β α 1
  have hW (w : NoiseConfig n j) : W (T w) = W w := by
    change Real.exp (-fixedCost n j β α 1 (fun i => g*w i*g⁻¹)) =
      Real.exp (-fixedCost n j β α 1 w)
    have h := historyCost_conjugate n j β α g⁻¹ 1 w
    rw [gaugeAct_constant_one] at h
    simpa only [fixedCost,inv_inv,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using
      congrArg (fun t : ℝ => Real.exp (-t)) h
  change (∫ w,(F.comp T) w ∂WilsonBlockElimination.normalizedLaw volume W) =
    ∫ w,F w ∂WilsonBlockElimination.normalizedLaw volume W
  rw [WilsonBlockElimination.integral_normalizedLaw volume W (fixedWeight_pos n j β α 1),
    WilsonBlockElimination.integral_normalizedLaw volume W (fixedWeight_pos n j β α 1)]
  unfold WilsonBlockElimination.expectation
  have h := SU2WilsonAveragedHaarFrames.integral_conjugatePi
    (fun _ : NoiseIndex n j => g⁻¹) (fun w => W w*F w)
  have hw (w : NoiseConfig n j) : W (fun i => g*w i*g⁻¹) = W w := hW w
  simp only [inv_inv,hw] at h
  change (∫ w,W w*(F.comp T) w) = ∫ w,W w*F w at h
  rw [h]

private theorem quaternion_halfTurn_sum (q : ℍ) :
    q+(∑ i : Fin 3,quaternionHalfTurn i q)=(4:ℝ) • realPart q := by
  rw [Fin.sum_univ_three]
  apply Quaternion.ext <;>
    norm_num [realPart,Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
      Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      WilsonCycleResponse.quaternionHalfTurn_imI,WilsonCycleResponse.quaternionHalfTurn_imJ,
      WilsonCycleResponse.quaternionHalfTurn_imK,SU2WilsonCoordinates.axisSign,Fin.ext_iff]
  ring

private theorem integral_identity_pathRateLinear (n j : ℕ) (β α : ℝ)
    (f g : Link 4 (doubleIndex n)) (u : ℍ) (b c : Vector) :
    let μ := fixedLaw n j β α 1
    let X (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j 1 w)
    let d (k : Link 4 (doubleIndex n)) (w : NoiseConfig n j) := quaternion (X w k)-1
    (∫ w,⟪u,pathRateLinear b c (d f w,d g w)⟫_ℝ ∂μ) =
      ∫ w,⟪u,pathRateLinear b c (realPart (d f w),realPart (d g w))⟫_ℝ ∂μ := by
  intro μ X d
  let L := pathRateLinear b c
  let F (w : NoiseConfig n j) := ⟪u,L (d f w,d g w)⟫_ℝ
  let T (i : Fin 3) (w : NoiseConfig n j) := fun k => axisGroup i*w k*(axisGroup i)⁻¹
  let R (w : NoiseConfig n j) := ⟪u,L (realPart (d f w),realPart (d g w))⟫_ℝ
  have hX (w : NoiseConfig n j) : X w = rootedSection n 1 (fun i=>w (coarsestRoots n j i)) :=
    coarsest_fixedRoot_eq n j 1 w
  have hc : Continuous X := by
    rw [funext hX]
    exact (continuous_rootedSection n 1).comp (continuous_pi fun i => continuous_apply _)
  have hd (k : Link 4 (doubleIndex n)) : Continuous (d k) :=
    (SU2WilsonCoordinates.continuous_quaternion.comp ((continuous_apply k).comp hc)).sub continuous_const
  have hF : Continuous F := continuous_const.inner
    (L.continuous_of_finiteDimensional.comp ((hd f).prodMk (hd g)))
  have hT (i : Fin 3) : Continuous (T i) := by
    exact continuous_pi fun k => (continuous_const.mul (continuous_apply k)).mul continuous_const
  have hsym (i : Fin 3) : (∫ w,F (T i w) ∂μ) = ∫ w,F w ∂μ :=
    integral_fixedLaw_identity_conjugate n j β α (axisGroup i) ⟨F,hF⟩
  have hrot (i : Fin 3) (w : NoiseConfig n j) (k : Link 4 (doubleIndex n)) :
      d k (T i w) = quaternionHalfTurn i (d k w) := by
    let a := axisGroup i
    have h := congrFun (rootedSection_conjugate n a (fun p => a*w (coarsestRoots n j p)*a⁻¹)) k
    have he : (fun p : RootIndex n => a⁻¹*(a*w (coarsestRoots n j p)*a⁻¹)*a) =
        fun p => w (coarsestRoots n j p) := funext fun _ => by group
    change a*rootedSection n 1 (fun p => a⁻¹*(a*w (coarsestRoots n j p)*a⁻¹)*a) k*a⁻¹ =
      rootedSection n 1 (fun p => a*w (coarsestRoots n j p)*a⁻¹) k at h
    rw [he] at h
    have h' : X (T i w) k = a*X w k*a⁻¹ := by
      rw [hX,hX]
      exact h.symm
    dsimp only [d]
    rw [h',quaternion_mul,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
      show quaternion a = WilsonCycleResponse.axisQuaternion i from WilsonCycleResponse.quaternion_axisGroup i,
      WilsonCycleResponse.axisQuaternion_halfTurn,map_sub,map_one]
  have hav (w : NoiseConfig n j) : F w+(∑ i : Fin 3,F (T i w))=4*R w := by
    simp_rw [F,hrot]
    rw [←inner_sum,←inner_add_right,←map_sum,←map_add]
    have hp : (d f w,d g w)+(∑ i : Fin 3,(quaternionHalfTurn i (d f w),quaternionHalfTurn i (d g w))) =
        (4:ℝ) • (realPart (d f w),realPart (d g w)) := by
      apply Prod.ext
      · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,quaternion_halfTurn_sum]
      · simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,quaternion_halfTurn_sum]
    rw [hp,map_smul,real_inner_smul_right]
  have hi {v : NoiseConfig n j → ℝ} (hv : Continuous v) : Integrable v μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hv
  have hsum : Integrable (fun w => ∑ i : Fin 3,F (T i w)) μ :=
    hi (continuous_finsetSum univ fun i _ => hF.comp (hT i))
  have hh : (∫ w,F w+(∑ i : Fin 3,F (T i w)) ∂μ) = ∫ w,4*R w ∂μ := by simp_rw [hav]
  rw [integral_add (hi hF) hsum,
    integral_finsetSum univ (f := fun i w => F (T i w)) (fun i _ => hi (hF.comp (hT i))),
    integral_const_mul] at hh
  simp_rw [hsym] at hh
  norm_num at hh
  change (∫ w,F w ∂μ) = ∫ w,R w ∂μ
  linarith only [hh]

private theorem abs_integral_inner_pathRate_identity_le {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y : Ω → SU2) (hx : Continuous x) (hy : Continuous y)
    (u : ℍ) (b c : Vector) {M : ℝ}
    (hx₂ : (∫ w,‖quaternion (x w)-1‖^2 ∂μ) ≤ M)
    (hy₂ : (∫ w,‖quaternion (y w)-1‖^2 ∂μ) ≤ M)
    (hmean : (∫ w,⟪u,pathRateLinear b c (quaternion (x w)-1,quaternion (y w)-1)⟫_ℝ ∂μ) =
      ∫ w,⟪u,pathRateLinear b c (realPart (quaternion (x w)-1),
        realPart (quaternion (y w)-1))⟫_ℝ ∂μ) :
    |∫ w,⟪u,pathRate (x w) (y w) b c-pathRate 1 1 b c⟫_ℝ ∂μ| ≤ 2*M*‖u‖*(‖b‖+‖c‖) := by
  let d (w : Ω) := quaternion (x w)-1
  let e (w : Ω) := quaternion (y w)-1
  let F (w : Ω) := pathRate (x w) (y w) b c-pathRate 1 1 b c
  let L (w : Ω) := pathRateLinear b c (d w,e w)
  let R (w : Ω) := pathRateLinear b c (realPart (d w),realPart (e w))
  let B := ‖b‖+‖c‖
  have hF : Continuous F := by
    have h := (continuous_path_rate hx hy b c).sub (continuous_const (y := pathRate 1 1 b c))
    exact h
  have hd : Continuous d := by unfold d; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hL : Continuous L := (pathRateLinear b c).continuous_of_finiteDimensional.comp (hd.prodMk he)
  have hR : Continuous R := by
    apply (pathRateLinear b c).continuous_of_finiteDimensional.comp
    have h₁ : Continuous (fun w => realPart (d w)) :=
      (Quaternion.continuous_re.comp hd).smul continuous_const
    have h₂ : Continuous (fun w => realPart (e w)) :=
      (Quaternion.continuous_re.comp he).smul continuous_const
    exact h₁.prodMk h₂
  have hi {v : Ω → ℝ} (hv : Continuous v) : Integrable v μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hv
  have hI : (∫ w,⟪u,F w⟫_ℝ ∂μ) = ∫ w,⟪u,F w-L w+R w⟫_ℝ ∂μ := by
    change (∫ w,⟪u,L w⟫_ℝ ∂μ) = ∫ w,⟪u,R w⟫_ℝ ∂μ at hmean
    have hFL : Integrable (fun w => ⟪u,F w⟫_ℝ-⟪u,L w⟫_ℝ) μ :=
      hi ((continuous_const.inner hF).sub (continuous_const.inner hL))
    simp_rw [inner_add_right,inner_sub_right]
    rw [integral_add hFL (hi (continuous_const.inner hR)),
      integral_sub (hi (continuous_const.inner hF)) (hi (continuous_const.inner hL)),hmean,sub_add_cancel]
  have hpoint (w : Ω) : |⟪u,F w-L w+R w⟫_ℝ| ≤ (‖u‖*B)*(‖d w‖^2+‖e w‖^2) := by
    have hr := norm_pathRateLinear_le b c (realPart (d w)) (realPart (e w))
    rw [show ‖realPart (d w)‖ = ‖d w‖^2/2 from norm_realPart_chord (x w),
      show ‖realPart (e w)‖ = ‖e w‖^2/2 from norm_realPart_chord (y w)] at hr
    have hf := norm_pathRate_sub_linear_le (x w) (y w) b c
    have hb : ‖F w-L w+R w‖ ≤ B*(‖d w‖^2+‖e w‖^2) :=
      ((norm_add_le _ _).trans (add_le_add hf hr)).trans_eq (by unfold B; ring)
    rw [mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hdp : Continuous (fun w => ‖d w‖^2) := hd.norm.pow 2
  have hep : Continuous (fun w => ‖e w‖^2) := he.norm.pow 2
  change |∫ w,⟪u,F w⟫_ℝ ∂μ| ≤ _
  rw [hI]
  calc
    _ ≤ ∫ w,|⟪u,F w-L w+R w⟫_ℝ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w,(‖u‖*B)*(‖d w‖^2+‖e w‖^2) ∂μ := integral_mono
      (hi (continuous_const.inner ((hF.sub hL).add hR)).abs)
      (hi (continuous_const.mul (hdp.add hep))) hpoint
    _ = (‖u‖*B)*((∫ w,‖d w‖^2 ∂μ)+(∫ w,‖e w‖^2 ∂μ)) := by
      rw [integral_const_mul,integral_add (hi hdp) (hi hep)]
    _ ≤ (‖u‖*B)*(2*M) := mul_le_mul_of_nonneg_left (by linarith only [hx₂,hy₂]) (by positivity)
    _ = _ := by unfold B; ring

/-- At identity retention the exact joint Haar symmetry cancels the
imaginary linear chord. The remaining mixed pin contact error is
bounded in square sums independently of the coupling and volume at
each fixed depth. -/
theorem fixed_identity_pinForceContact_sub_le (n j : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector) :
    let s := α*β
    let τ := β*curvedNoiseSourceRate α j
    let H := max 0 (2*curvedShellBudget α j 0 0+1)
    let μ := fixedLaw n j β α 1
    let X (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j 1 w)
    |(∫ w,∑ l,pinForceContact s 1 (X w) a b l ∂μ)-∑ l,pinForceContact s 1 1 a b l| ≤
      (2*s*H/τ)*Real.sqrt (∑ l,‖a l‖^2)*Real.sqrt (∑ e,‖b e‖^2) := by
  intro s τ H μ X
  let e := coarsestRoots n j
  have hτ : 0 < τ := mul_pos hβ (curvedNoiseSourceRate_pos hα _)
  have hH : 0 ≤ H := le_max_left _ _
  have hsource (S : Finset (NoiseIndex n j)) :
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card) := by
    have hV (p) : β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (1:Field n) ≤ 0 := by
      change β*(SU2BoundaryResponse.plaquetteTrace p (fun _ => 1)+1) ≤ 0
      rw [SU2BoundaryResponse.plaquetteTrace_one]
      norm_num
    have h := pinned_curved_local_exponential_moment hα j hβ le_rfl le_rfl n 1 hV ∅ 1
      (fun _ hi => False.elim (notMem_empty _ hi)) S
    rw [WilsonHistoryCollarConcentration.pinnedLaw_empty] at h
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hX (w : NoiseConfig n j) : X w = rootedSection n 1 (fun i => w (e i)) :=
    coarsest_fixedRoot_eq n j 1 w
  have hc : Continuous X := by
    rw [funext hX]
    exact (continuous_rootedSection n 1).comp (continuous_pi fun i => continuous_apply (e i))
  have hmom (k : Link 4 (doubleIndex n)) : (∫ w,‖quaternion (X w k)-1‖^2 ∂μ) ≤ 2*H/τ := by
    simp_rw [hX]
    simpa only [WilsonBlockGauge.referenceLift_one,Pi.one_apply,SU2WilsonCoordinates.quaternion_one] using
      (rootedSection_chord_moments μ e 1 hτ hH hsource k).1
  have hp := integral_pinForceContact_sub_le_of_path μ (mul_nonneg hα.le hβ.le)
    (show 0 ≤ 2*(2*H/τ) by positivity) 1 1 X hc a b (fun l i => by
      have h := abs_integral_inner_pathRate_identity_le μ
        (fun w => X w (firstEdge l i)) (fun w => X w (secondEdge l i))
        ((continuous_apply _).comp hc) ((continuous_apply _).comp hc)
        (imaginary (a l)) (b (firstEdge l i)) (b (secondEdge l i)) (hmom _) (hmom _)
        (integral_identity_pathRateLinear n j β α _ _ _ _ _)
      simpa only [rowRate,Pi.one_apply,SU2WilsonCoordinates.quaternion_one,one_mul,norm_imaginary] using h)
  refine hp.trans_eq ?_
  rw [show s*(2*(2*H/τ))/2 = 2*s*H/τ by ring]

/-- The radial remainder force, written continuously in the rooted
field and the ordered mean velocity. -/
def rootedRadialForce {n : ℕ} (s : ℝ) (X : Field (doubleIndex n))
    (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  fderiv ℝ (remainder s) (mean X l) (SU2WilsonAveragedCurvature.average (rowRate X b l))

@[fun_prop] theorem continuous_rootedRadialForce {n : ℕ} (s : ℝ)
    (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    Continuous (fun X : Field (doubleIndex n) => rootedRadialForce s X b l) := by
  have h := (((WilsonFiniteKernelExtraction.contDiff_remainder s 1).continuous_fderiv (by norm_num)).comp
    (SU2WilsonAveragedPaths.continuous_mean l)).clm_apply (continuous_row_average b l)
  exact h

theorem rootedRadialForce_eq_deriv {n : ℕ} (s : ℝ) (X : Field (doubleIndex n))
    (hX : gaugeFix X = X) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    rootedRadialForce s X b l = deriv (fun t => remainder s (mean (translateField X b t) l)) 0 := by
  let m := fun t => mean (translateField X b t) l
  have hm : HasDerivAt m (SU2WilsonAveragedCurvature.average (rowRate X b l)) 0 :=
    hasDerivAt_rowMean X hX b hb l
  have hm0 : m 0=mean X l := by
    have h0 : translateField X b 0=X := by
      funext e
      simp only [translateField,zero_smul,expChart_zero,mul_one]
    simp only [m,h0]
  have h := ((WilsonFiniteKernelExtraction.contDiff_remainder s 1).differentiable (by norm_num)
    (m 0)).hasFDerivAt.comp_hasDerivAt 0 hm
  rw [hm0] at h
  exact h.deriv.symm

/-- Exact force split in the absolute tree section for right motions in
both fields. -/
theorem rowForce_translate_eq {n : ℕ} (s : ℝ) (V : Field n) (X : Field (doubleIndex n))
    (hX : gaugeFix X = X) (a : Link 4 n → Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e=0) (l : Link 4 n) :
    WilsonKernelForceRemainder.rowForce s (fun t => translateField V a t l)
      (fun t => mean (translateField X b t) l) 0 =
        rootedForceCore s V X a b l + rootedRadialForce s X b l := by
  let m := fun t => mean (translateField X b t) l
  let v := fun t => translateField V a t l
  have hm : HasDerivAt m (SU2WilsonAveragedCurvature.average (rowRate X b l)) 0 :=
    hasDerivAt_rowMean X hX b hb l
  have hv : HasDerivAt (fun t => quaternion (v t)) (quaternion (V l)*imaginary (a l)) 0 := by
    simpa only [v,translateField,quaternion_mul] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (a l)).const_mul (quaternion (V l))
  have hr : HasDerivAt (fun t => remainder s (m t)) (rootedRadialForce s X b l) 0 := by
    have hd := ((WilsonFiniteKernelExtraction.contDiff_remainder s 1).differentiable (by norm_num)
      (m 0)).hasFDerivAt.comp_hasDerivAt 0 hm
    rw [rootedRadialForce_eq_deriv s X hX b hb l]
    exact hd.differentiableAt.hasDerivAt
  have h := (hasDerivAt_rootedForceCore s V X hX a b hb l).fun_add hr
  have he (t : ℝ) : relativeKernelCost s (mean (translateField X b t) l) (translateField V a t l) -
      remainder s (mean (translateField X b t) l)+remainder s (m t) =
        relativeKernelCost s (m t) (v t) := sub_add_cancel _ _
  rw [funext he] at h
  exact (WilsonKernelForceRemainder.hasDerivAt_kernelScore s v m 0 hv.differentiableAt hm.differentiableAt).unique h

end Mettapedia.QuantumTheory.YangMills.WilsonMatchedKernelForce
