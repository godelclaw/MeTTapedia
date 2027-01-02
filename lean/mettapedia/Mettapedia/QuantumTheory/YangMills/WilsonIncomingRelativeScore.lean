/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mathlib.Analysis.Convex.Jensen

/-!
# A local polynomial for the incoming Wilson score

The relative score at an older site admits a continuous polynomial
replacement. The first and third moments of the loss of alignment
pay the replacement error. The leading directional covariance remains
under the actual normalized law. The forward Haar kernel pays the
angular part of the alignment loss with an explicit local Laplace bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology NNReal

namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeResponse

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedHessian (radialMean radialMean_le_one normalizer_coefficient_le)
open SU2WilsonAveragedNormalizer (radialMean_scale)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open WilsonKernelGaugeOrbit
  (cutLinks cutSize cutSize_singleton mem_cutLinks crosses boundaryCenterRow boundaryCenterRow_norm
    noBoth_singleton)
open WilsonKernelOutputResponse (Frame flow quaternion_flow generator generator_re)
open WilsonBlockElimination
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedCurvature (softGap)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

variable {n : ℕ}

lemma star_card (x : Site 4 n) : ((cutLinks {x}).card:ℝ)=8 := by
  rw [←cutSize_singleton x]
  simp only [cutLinks,cutSize,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma center_eq_sum_rows (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) :
    center x U X=∑l∈cutLinks {x},boundaryCenterRow {x} U (mean X) l := by
  unfold center cutLinks
  rw [sum_filter]
  apply sum_congr rfl
  intro l _
  by_cases h₁ : l.1∈({x}:Set (Site 4 n)) <;>
    by_cases h₂ : l.1+step l.2∈({x}:Set (Site 4 n)) <;>
    simp [crosses,boundaryCenterRow,h₁,h₂]

private lemma link_mem_star (x : Site 4 n) (μ : Fin 4) : (x,μ)∈cutLinks {x} := by
  rw [mem_cutLinks]
  have ht : (x,μ).1∈({x}:Set (Site 4 n)) := rfl
  have hh := noBoth_singleton x (x,μ) ht
  simp [crosses,ht,hh]

private lemma boundaryCenterRow_outward (x : Site 4 n) (μ : Fin 4)
    (U : Field n) (X : Field (doubleIndex n)) :
    boundaryCenterRow {x} U (mean X) (x,μ)=row x μ U X := by
  have ht : (x,μ).1∈({x}:Set (Site 4 n)) := rfl
  have hh := noBoth_singleton x (x,μ) ht
  simp only [boundaryCenterRow,ht,hh,ite_true,ite_false,row]

/-- The combined loss of row length and angular alignment at one site. -/
def starDeficit (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) : ℝ :=
  8-‖center x U X‖

@[fun_prop] lemma continuous_starDeficit (x : Site 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>starDeficit x p.1 p.2) := by
  unfold starDeficit
  fun_prop

lemma starDeficit_nonneg (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) :
    0≤starDeficit x U X := by
  apply sub_nonneg.mpr
  rw [center_eq_sum_rows]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑_l∈cutLinks {x},(1:ℝ) := sum_le_sum (fun l hl=>by
      have h := boundaryCenterRow_norm {x} U (mean X) l (norm_mean_le X l)
      simpa only [(mem_cutLinks {x} l).mp hl,ite_true] using h)
    _ = 8 := by simpa using star_card x

/-- The deficit of any one row projected onto the aligned direction is
bounded by the total loss of alignment. -/
lemma star_projection (x : Site 4 n) (μ : Fin 4) (U : Field n) (X : Field (doubleIndex n))
    (hQ : center x U X≠0) :
    1-starDeficit x U X≤⟪center x U X,row x μ U X⟫_ℝ/‖center x U X‖ := by
  let Q := center x U X
  let f (l : Link 4 n) := 1-⟪Q,boundaryCenterRow {x} U (mean X) l⟫_ℝ/‖Q‖
  have hQ' : 0<‖Q‖ := norm_pos_iff.mpr hQ
  have hf (l : Link 4 n) (hl : l∈cutLinks {x}) : 0≤f l := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hQ').mpr
    rw [one_mul]
    have h := boundaryCenterRow_norm {x} U (mean X) l (norm_mean_le X l)
    simp only [(mem_cutLinks {x} l).mp hl,ite_true] at h
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) h))
  have h := single_le_sum hf (link_mem_star x μ)
  have he : (∑l∈cutLinks {x},f l)=starDeficit x U X := by
    simp only [f,starDeficit,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,star_card x,
      ←sum_div,←inner_sum,←center_eq_sum_rows]
    change 8-⟪Q,Q⟫_ℝ/‖Q‖=8-‖Q‖
    rw [real_inner_self_eq_norm_sq, pow_two, mul_div_cancel_right₀ _ hQ'.ne']
  rw [he,show f (x,μ)=1-⟪Q,row x μ U X⟫_ℝ/‖Q‖ from by
    simp only [f,boundaryCenterRow_outward]] at h
  linarith only [h]

private lemma row_norm_le (x : Site 4 n) (μ : Fin 4) (U : Field n) (X : Field (doubleIndex n)) :
    ‖row x μ U X‖≤1 := by
  have h := boundaryCenterRow_norm {x} U (mean X) (x,μ) (norm_mean_le X (x,μ))
  simpa only [boundaryCenterRow_outward,(mem_cutLinks {x} (x,μ)).mp (link_mem_star x μ),
    ite_true] using h

private lemma velocity_norm_le (x : Site 4 n) (μ : Fin 4) (a : Frame) (U : Field n)
    (X : Field (doubleIndex n)) : ‖turnVelocity x μ a U X‖≤1 := by
  change ‖-(row x μ U X*generator a)‖≤1
  rw [norm_neg,norm_mul,show ‖generator a‖=1 from norm_quaternion a.1,mul_one]
  exact row_norm_le x μ U X

private lemma frame_star (a : Frame) : star (generator a)= -generator a := by
  apply Quaternion.ext <;> simp [Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star,generator_re]

lemma re_mul_swap (u v : ℍ) : (u*v).re=(v*u).re := by
  simp only [Quaternion.re_mul]
  ring

private lemma inner_row_velocity (r : ℍ) (a : Frame) : ⟪r,-(r*generator a)⟫_ℝ=0 := by
  rw [Quaternion.inner_def,star_neg,star_mul,frame_star,neg_mul,neg_neg,re_mul_swap,
    mul_assoc,Quaternion.star_mul_self,re_mul_swap,Quaternion.coe_mul_eq_smul,
    Quaternion.re_smul,generator_re]
  simp

/-- The remaining leading score is a polynomial in the oriented incoming
rows. It has no division by the norm of the center. -/
def relativeScore (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ) (U : Field n)
    (X : Field (doubleIndex n)) : ℝ :=
  (s/8)*⟪center x U X,turnVelocity x μ a U X⟫_ℝ

/-- The polynomial pairs a relative quaternion product with the physical
rotation direction. The sum in its first argument contains all eight rows. -/
theorem relativeScore_eq_pair (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ)
    (U : Field n) (X : Field (doubleIndex n)) :
    relativeScore x μ a s U X=(s/8)*⟪star (center x U X)*row x μ U X,generator a⟫_ℝ := by
  unfold relativeScore
  refine congrArg (fun y : ℝ => (s/8) * y) ?_
  change ⟪center x U X,-(row x μ U X*generator a)⟫_ℝ=_
  rw [real_inner_comm (-(row x μ U X*generator a)) (center x U X),
    Quaternion.inner_def,Quaternion.inner_def,
    neg_mul,Quaternion.re_neg,frame_star,mul_neg,Quaternion.re_neg,mul_assoc,
    re_mul_swap (row x μ U X),mul_assoc (generator a),re_mul_swap (generator a)]

/-- The physical score polynomial is the exact first response of the
local sum of pair products of oriented path means. -/
theorem relativeScore_eq_deriv_pair_action (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ)
    (U : Field n) (X : Field (doubleIndex n)) :
    let Q := center x U X
    let r := row x μ U X
    let b := turnVelocity x μ a U X
    relativeScore x μ a s U X=deriv (fun t=>(s/16)*‖curve Q r b t‖^2) 0 := by
  let Q := center x U X
  let r := row x μ U X
  let b := turnVelocity x μ a U X
  let f := curve Q r b
  have hf (t : ℝ) : HasDerivAt f ((-Real.sin t) • r+Real.cos t • b) t :=
    (((Real.hasDerivAt_cos t).sub_const 1).smul_const r).const_add Q |>.add
      ((Real.hasDerivAt_sin t).smul_const b)
  have h : HasDerivAt f b 0 := by simpa using hf 0
  have h₀ : f 0=Q := by simp [f]
  have h₂ := ((h.inner ℝ h).const_mul (s/16)).deriv
  simp only [real_inner_self_eq_norm_sq,h₀,real_inner_comm Q b] at h₂
  change s/8*⟪Q,b⟫_ℝ=deriv (fun t=>s/16*‖f t‖^2) 0
  rw [h₂]
  ring

private lemma projection_sq_le {Q r b : ℍ} (hQ : Q≠0) (hr : ‖r‖≤1) (hb : ‖b‖≤1)
    (horth : ⟪r,b⟫_ℝ=0) (halign : 1-(8-‖Q‖)≤⟪Q,r⟫_ℝ/‖Q‖) :
    (⟪Q,b⟫_ℝ/‖Q‖)^2≤2*(8-‖Q‖) := by
  let w : ℍ := ‖Q‖⁻¹ • Q
  have hm : 0<‖Q‖ := norm_pos_iff.mpr hQ
  have hw : ‖w‖=1 := by
    dsimp only [w]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),inv_mul_cancel₀ hm.ne']
  have hlinear (y : ℍ) : ⟪w,y⟫_ℝ=⟪Q,y⟫_ℝ/‖Q‖ := by
    dsimp only [w]
    rw [real_inner_smul_left,div_eq_mul_inv,mul_comm]
  have hr₂ : ‖r‖^2≤1 := by nlinarith [norm_nonneg r, mul_nonneg (norm_nonneg r) (sub_nonneg.mpr hr)]
  have hb₂ : ‖b‖^2≤1 := by nlinarith [norm_nonneg b, mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hb)]
  have hbudget : ‖w-r‖^2≤2*(8-‖Q‖) := by
    rw [norm_sub_sq_real,hw,hlinear]
    nlinarith only [hr₂,halign]
  have hbound := abs_real_inner_le_norm (w-r) b
  rw [inner_sub_left,horth,sub_zero,hlinear] at hbound
  have hsq := sq_le_sq.mpr (show |⟪Q,b⟫_ℝ/‖Q‖|≤|‖w-r‖*‖b‖| by
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg (w-r)) (norm_nonneg b))])
  rw [mul_pow] at hsq
  exact hsq.trans ((mul_le_of_le_one_right (sq_nonneg _) hb₂).trans hbudget)

private lemma radial_coefficient_error {s m : ℝ} (hs : 0≤s) (hm : 0<m) (hm₈ : m≤8) :
    |s*radialMean s m-s*m/8|≤2+s*(8-m)/4 := by
  have ha := radialMean_nonneg hs hm.le
  have hb := radialMean_le_one s m
  have he : s*(1-radialMean s m)*m≤8 := by
    have h := normalizer_coefficient_le (mul_nonneg hs hm.le)
    rw [←radialMean_scale s m] at h
    convert h using 1
    ring
  have h₁ : 0≤s-s*radialMean s m := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hb)]
  have h₂ : 0≤s-s*m/8 := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hm₈)]
  by_cases hm₄ : 4≤m
  · have h₃ : s*(1-radialMean s m)≤2 := by
      have h := mul_le_mul_of_nonneg_left hm₄ (mul_nonneg hs (sub_nonneg.mpr hb))
      nlinarith only [h,he]
    have h : |s*radialMean s m-s*m/8|≤(s-s*radialMean s m)+(s-s*m/8) := by
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂]
    exact h.trans (by nlinarith only [h₃,h₂])
  · have h : |s*radialMean s m-s*m/8|≤s := by
      apply abs_le.mpr
      constructor <;> nlinarith only [h₁,h₂,mul_nonneg hs ha,mul_nonneg hs hm.le]
    exact h.trans (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr (le_of_not_ge hm₄))])

/-- Uniform pointwise quadratic and cubic error bounds for replacing the
actual incoming score by its local directional polynomial. -/
theorem relativeScore_budget (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ}
    (hs : 0≤s) (U : Field n) (X : Field (doubleIndex n)) :
    let δ := starDeficit x U X
    let S := orbitScore s (center x U X) (turnVelocity x μ a U X)
    let P := relativeScore x μ a s U X
    S^2≤2*s^2*δ ∧ P^2≤2*s^2*δ ∧ (S-P)^2≤16*δ+(s^2/4)*δ^3 := by
  dsimp only
  let Q := center x U X
  let r := row x μ U X
  let b := turnVelocity x μ a U X
  let δ := starDeficit x U X
  let S := orbitScore s Q b
  let P := relativeScore x μ a s U X
  change S^2≤2*s^2*δ ∧ P^2≤2*s^2*δ ∧ (S-P)^2≤16*δ+(s^2/4)*δ^3
  have hr : ‖r‖≤1 := row_norm_le x μ U X
  have hb : ‖b‖≤1 := velocity_norm_le x μ a U X
  have hδ : 0≤δ := starDeficit_nonneg x U X
  by_cases hQ : Q=0
  · have hP : P=0 := by
      change (s/8)*⟪Q,b⟫_ℝ=0
      rw [hQ,inner_zero_left,mul_zero]
    have hS : S^2≤s^2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hs]
      exact (orbit_bounds hs Q r b hr hb).1)
    have he : δ=8 := by change 8-‖Q‖=8; simp [hQ]
    rw [hP,he,zero_pow (by decide),sub_zero]
    exact ⟨hS.trans (by nlinarith [sq_nonneg s]),by positivity,
      hS.trans (by nlinarith [sq_nonneg s])⟩
  · let m := ‖Q‖
    let d := ⟪Q,b⟫_ℝ/m
    have hm : 0<m := norm_pos_iff.mpr hQ
    have hm₈ : m≤8 := sub_nonneg.mp hδ
    have hd : d^2≤2*δ := projection_sq_le hQ hr hb
      (inner_row_velocity r a) (star_projection x μ U X hQ)
    have heS : S=s*radialMean s m*d := orbitScore_radial s Q b hQ
    have heP : P=(s*m/8)*d := by
      change s/8*⟪Q,b⟫_ℝ=s*m/8*(⟪Q,b⟫_ℝ/m)
      field_simp [hm.ne']
    have hnorm (c : ℝ) (hc : 0≤c) (hc₁ : c≤s) : (c*d)^2≤2*s^2*δ := by
      rw [mul_pow]
      have hc₂ : c^2≤s^2 := (sq_le_sq₀ hc hs).mpr hc₁
      exact (mul_le_mul hc₂ hd (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    refine ⟨heS ▸ hnorm _ (mul_nonneg hs (radialMean_nonneg hs hm.le))
        (mul_le_of_le_one_right hs (radialMean_le_one s m)),
      heP ▸ hnorm _ (by positivity) (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hm₈)]),?_⟩
    have hcoef := radial_coefficient_error hs hm hm₈
    have hcoef₂ : (s*radialMean s m-s*m/8)^2≤(2+s*δ/4)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (show 0≤2+s*δ/4 by positivity)]
      exact hcoef
    have h := mul_le_mul hcoef₂ hd (sq_nonneg _) (sq_nonneg (2+s*δ/4))
    have hpoly : (2+s*δ/4)^2≤8+s^2*δ^2/8 := by nlinarith [sq_nonneg (2-s*δ/4)]
    rw [heS,heP,←sub_mul,mul_pow]
    exact h.trans ((mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq (by ring))

/-- The same loss pays the near-alignment error and the exceptional
contact at all centers, including centers of length zero. -/
theorem contactDebit_le_deficit (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ}
    (hs : 0≤s) (U : Field n) (X : Field (doubleIndex n)) :
    let δ := starDeficit x U X
    contactDebit x μ a s U X≤2*s*δ+(2*s+s^2)*δ^3 := by
  let δ := starDeficit x U X
  have hδ : 0≤δ := starDeficit_nonneg x U X
  change _≤2*s*δ+(2*s+s^2)*δ^3
  by_cases h₁ : δ≤1
  · have hm : 8-δ≤‖center x U X‖ := by unfold δ starDeficit; linarith
    have hQ : center x U X≠0 := by
      intro h
      rw [h,norm_zero] at hm
      linarith only [hm,h₁]
    exact (contactDebit_le_of_near_aligned x μ a hs hδ h₁ U X hm
      (star_projection x μ U X hQ)).trans (le_add_of_nonneg_right (by positivity))
  · have hp : 1≤δ^3 := one_le_pow₀ (le_of_not_ge h₁)
    exact (contactDebit_le x μ a hs U X).trans (by
      calc
        _ ≤ (2*s+s^2)*δ^3 := le_mul_of_one_le_right (by positivity) hp
        _ ≤ _ := le_add_of_nonneg_left (by positivity))


/-- The length deficit precedes sampling the current field. -/
def starRadiusDeficit (x : Site 4 n) (X : Field (doubleIndex n)) : ℝ :=
  ∑l∈cutLinks {x},(1-‖mean X l‖)

@[fun_prop] lemma continuous_starRadiusDeficit (x : Site 4 n) :
    Continuous (starRadiusDeficit x) := by
  unfold starRadiusDeficit
  fun_prop

lemma pairing_one_eq_re (q : ℍ) : pairing (1:SU2) q=q.re := by
  simp only [pairing_eq_re,quaternion_one,one_mul,Quaternion.re_star]

private lemma row_norm_and_re (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n))
    (l : Link 4 n) (hl : l∈cutLinks {x}) :
    let q := boundaryCenterRow {x} U (mean X) l
    ‖q‖=‖mean X l‖ ∧ q.re=pairing (U l) (mean X l) := by
  have hx := (mem_cutLinks {x} l).mp hl
  by_cases h₁ : l.1∈({x}:Set (Site 4 n))
  · have h₂ := noBoth_singleton x l h₁
    simp only [boundaryCenterRow,h₁,h₂,ite_true,ite_false,norm_mul,norm_quaternion,mul_one]
    refine ⟨True.intro,?_⟩
    rw [quaternion_inv_star,pairing_eq_re]
    have h := Quaternion.re_star (mean X l*star (quaternion (U l)))
    simpa only [star_mul,star_star] using h.symm
  · have h₂ : l.1+step l.2∈({x}:Set (Site 4 n)) := by
      by_contra h₂
      exact hx ⟨fun h=>False.elim (h₁ h),fun h=>False.elim (h₂ h)⟩
    simp only [boundaryCenterRow,h₁,h₂,ite_true,ite_false,norm_star,norm_mul,norm_quaternion,one_mul]
    refine ⟨True.intro,?_⟩
    rw [quaternion_inv_star,star_mul,star_star,pairing_eq_re,re_mul_swap]

/-- The real projection of an oriented star is the sum of the same link
pairings that occur in the normalized kernel. -/
lemma pairing_center_eq_sum (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) :
    pairing 1 (center x U X)=∑l∈cutLinks {x},pairing (U l) (mean X l) := by
  rw [center_eq_sum_rows]
  calc
    _ = ∑l∈cutLinks {x},pairing (1:SU2) (boundaryCenterRow {x} U (mean X) l) := by
      simp only [pairing,inner_sum]
    _ = _ := sum_congr rfl (fun l hl=>by rw [pairing_one_eq_re];exact (row_norm_and_re x U X l hl).2)

/-- The angular excess of the oriented sum is bounded by the actual
single-link soft gaps. The length deficit is kept separately. -/
theorem starDeficit_split (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) :
    starRadiusDeficit x X≤starDeficit x U X ∧
      starDeficit x U X≤starRadiusDeficit x X+∑l∈cutLinks {x},softGap U X l := by
  have hnorm : ‖center x U X‖≤∑l∈cutLinks {x},‖mean X l‖ := by
    rw [center_eq_sum_rows]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl (fun l hl=>(row_norm_and_re x U X l hl).1))
  have hre : (center x U X).re=∑l∈cutLinks {x},pairing (U l) (mean X l) := by
    rw [←pairing_one_eq_re,pairing_center_eq_sum]
  have hReNorm : (center x U X).re≤‖center x U X‖ := by
    rw [←pairing_one_eq_re]
    exact (le_abs_self _).trans (abs_pairing_le 1 _)
  unfold starDeficit starRadiusDeficit softGap
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,star_card x,←hre]
  constructor <;> linarith only [hnorm,hReNorm]

/-- The exact forward law pays the angular part of the alignment deficit
uniformly under any positive older density. The prior length source
remains in the exact fine law on the right. -/
theorem jointLaw_starDeficit_laplace_le (x : Site 4 n) {s t : ℝ} (hs : 0≤s)
    (ht : 0≤t) (ht' : t≤1/2) (W : C(Field (doubleIndex n),ℝ)) (hW : ∀X,0<W X) :
    (∫p, Real.exp (t*s*starDeficit x p.1 p.2) ∂jointLaw n s W) ≤
      Real.exp (128*t)*(∫X, Real.exp (t*s*starRadiusDeficit x X) ∂fineLaw n W) := by
  let J := jointLaw n s W
  let : IsProbabilityMeasure J := jointLaw_probability n s W hW
  let A (l : Link 4 n) := if l∈cutLinks {x} then t else 0
  let G : C(Field (doubleIndex n),ℝ) := ⟨fun X=>Real.exp (t*s*starRadiusDeficit x X),by fun_prop⟩
  have hA : ∀l,0≤A l := fun l=>by simp only [A];split_ifs <;> first | exact ht | rfl
  have hA' : ∀l,A l≤1/2 := fun l=>by simp only [A];split_ifs <;> first | exact ht' | norm_num
  have hG (X : Field (doubleIndex n)) : 0≤G X := (Real.exp_pos _).le
  have h := SU2WilsonAveragedFiniteEnergy.jointLaw_weighted_mismatch_source_le n hs W hW G hG
    A hA hA'
  have hsum : (∑l,A l)=8*t := by
    simp only [A,sum_ite_mem_eq,sum_const,nsmul_eq_mul,star_card x]
  rw [hsum,show (16:ℝ)*(8*t)=128*t by ring] at h
  refine le_trans (b:=∫p, Real.exp (s*∑l,A l*softGap p.1 p.2 l)*G p.2 ∂J) ?_ h
  have hi (f : Field n × Field (doubleIndex n)→ℝ) (hf : Continuous f) : Integrable f J :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  apply integral_mono (hi _ (by fun_prop))
    (hi _ (by unfold softGap;fun_prop))
  intro p
  change Real.exp (t*s*starDeficit x p.1 p.2)≤
    Real.exp (s*∑l,A l*softGap p.1 p.2 l)*Real.exp (t*s*starRadiusDeficit x p.2)
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hf : (∑l,A l*softGap p.1 p.2 l)=t*(∑l∈cutLinks {x},softGap p.1 p.2 l) := by
    simp only [A,ite_mul,zero_mul,sum_ite_mem_eq,mul_sum]
  rw [hf]
  nlinarith only [mul_le_mul_of_nonneg_left (starDeficit_split x p.1 p.2).2 (mul_nonneg ht hs)]



private lemma norm_quaternion_flow_sub_le (a : Frame) (t u : ℝ) :
    ‖quaternion (flow a t)-quaternion (flow a u)‖≤|t-u| := by
  have hd (v : ℝ) : HasDerivAt (fun w=>quaternion (flow a w))
      (-(Real.sin v) • (1:ℍ)+Real.cos v • generator a) v := by
    simp_rw [quaternion_flow]
    exact (((Real.hasDerivAt_cos v).smul_const (1:ℍ)).add
      ((Real.hasDerivAt_sin v).smul_const (generator a)))
  have hn (v : ℝ) : ‖deriv (fun w=>quaternion (flow a w)) v‖≤1 := by
    rw [(hd v).deriv,←show quaternion (flow a (v+Real.pi/2))=
        -(Real.sin v) • (1:ℍ)+Real.cos v • generator a by
      rw [quaternion_flow,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two],
      norm_quaternion]
  simpa only [one_mul,Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun v _=>(hd v).differentiableAt)
      (fun v _=>hn v) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ u) (Set.mem_univ t)

open SU2WilsonAveragedFiniteEnergy (fieldChordDistance fieldChord fieldChordDistance_self
  log_density_difference_le)

/-- The literal outgoing log-kernel score of one current link is bounded
uniformly, with every input-dependent Haar normalizer differentiated. -/
theorem outgoing_turn_score_le (k : ℕ) (x : Site 4 (doubleIndex k)) (μ : Fin 4) (a : Frame)
    {s : ℝ} (hs : 0≤s) (V : Field k) (U : Field (doubleIndex k)) :
    |deriv (fun t=>Real.log (density k s (V,turn x μ a U t))) 0|≤(65/4)*s := by
  let c : ℝ≥0 := ⟨(65/4)*s,by positivity⟩
  have h : LipschitzWith c (fun t=>Real.log (density k s (V,turn x μ a U t))) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,Real.dist_eq]
    have hD : fieldChordDistance (turn x μ a U t) (turn x μ a U u)≤|t-u| := by
      let e : Link 4 (doubleIndex k) := (x,μ)
      have hout (l : Link 4 (doubleIndex k)) (_ : l∈(univ : Finset (Link 4 (doubleIndex k)))) (hl : l≠e) :
          fieldChord (turn x μ a U t) (turn x μ a U u) l=0 := by
        change ‖quaternion (Function.update U e (flow a t*U e) l)-
          quaternion (Function.update U e (flow a u*U e) l)‖=0
        simp only [Function.update_of_ne hl,sub_self,norm_zero]
      unfold fieldChordDistance
      rw [sum_eq_single e hout (fun h=>False.elim (h (mem_univ e)))]
      change ‖quaternion (Function.update U e (flow a t*U e) e)-
        quaternion (Function.update U e (flow a u*U e) e)‖≤_
      simp only [Function.update_self,quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]
      exact norm_quaternion_flow_sub_le a t u
    have hg := log_density_difference_le hs V V (turn x μ a U t) (turn x μ a U u)
    rw [fieldChordDistance_self,mul_zero,add_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  exact norm_deriv_le_of_lipschitz (x₀:=0) h

lemma relativeScore_abs_le (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ}
    (hs : 0≤s) (U : Field n) (X : Field (doubleIndex n)) :
    |relativeScore x μ a s U X|≤s := by
  have hc : ‖center x U X‖≤8 := sub_nonneg.mp (starDeficit_nonneg x U X)
  have hb := velocity_norm_le x μ a U X
  rw [relativeScore,abs_mul,abs_of_nonneg (by positivity)]
  have h := (abs_real_inner_le_norm (center x U X) (turnVelocity x μ a U X)).trans
    (mul_le_mul hc hb (norm_nonneg _) (by norm_num))
  simpa only [mul_one,div_mul_cancel₀ _ (by norm_num : (8:ℝ)≠0)] using
    mul_le_mul_of_nonneg_left h (show 0≤s/8 by positivity)


@[fun_prop] private lemma continuous_joint_velocity (x : Site 4 n) (μ : Fin 4) (a : Frame) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>turnVelocity x μ a p.1 p.2) := by
  change Continuous (fun p : Field n × Field (doubleIndex n)=>-(row x μ p.1 p.2*generator a))
  have h := ((continuous_row x μ).mul_const (generator a)).neg
  exact h

def starDeficitMark (x : Site 4 n) : C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun p=>starDeficit x p.1 p.2,continuous_starDeficit x⟩

def relativeScoreMark (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ) :
    C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun p=>relativeScore x μ a s p.1 p.2,by unfold relativeScore;fun_prop⟩

def incomingScoreMark (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ) :
    C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun p=>orbitScore s (center x p.1 p.2) (turnVelocity x μ a p.1 p.2),by fun_prop⟩

def starContactDebitMark (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ) :
    C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun p=>contactDebit x μ a s p.1 p.2,by
    change Continuous (fun p : Field n × Field (doubleIndex n)=>
      max (7*s/8-4-orbitContact s (center x p.1 p.2) (row x μ p.1 p.2)
        (turnVelocity x μ a p.1 p.2)) 0)
    fun_prop⟩

section Integrated

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The first and third local deficit moments pay the contact error and the
replacement of a directional score. The other score may be the actual
outgoing score on the same sampled configurations. It remains inside the
covariance, including its cross term with the incoming score. -/
theorem relativeScore_moment_budget (ν : Measure Y) [IsProbabilityMeasure ν]
    (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ} (hs : 0≤s)
    (p : C(Y,Field n × Field (doubleIndex n))) (W : C(Y,ℝ)) (hW : ∀z,0<W z)
    (T : C(Y,ℝ)) :
    let δ := (starDeficitMark x).comp p
    let S := (incomingScoreMark x μ a s).comp p
    let P := (relativeScoreMark x μ a s).comp p
    let D := (starContactDebitMark x μ a s).comp p
    let M₁ := expectation ν W δ
    let M₃ := expectation ν W (δ^3)
    let K := (S+T)+(P+T)
    expectation ν W D ≤ 2*s*M₁+(2*s+s^2)*M₃ ∧
      |covariance ν W (S+T) (S+T)-covariance ν W (P+T) (P+T)| ≤
        Real.sqrt (16*M₁+(s^2/4)*M₃)*Real.sqrt (covariance ν W K K) := by
  let δ := (starDeficitMark x).comp p
  let S := (incomingScoreMark x μ a s).comp p
  let P := (relativeScoreMark x μ a s).comp p
  let D := (starContactDebitMark x μ a s).comp p
  let M₁ := expectation ν W δ
  let M₃ := expectation ν W (δ^3)
  let K := (S+T)+(P+T)
  change expectation ν W D≤2*s*M₁+(2*s+s^2)*M₃ ∧
    |covariance ν W (S+T) (S+T)-covariance ν W (P+T) (P+T)|≤
      Real.sqrt (16*M₁+(s^2/4)*M₃)*Real.sqrt (covariance ν W K K)
  have hδ (z : Y) : 0≤δ z := starDeficit_nonneg x (p z).1 (p z).2
  have h₁ : 0≤M₁ := expectation_nonneg ν W δ hW hδ
  have h₃ : 0≤M₃ := expectation_nonneg ν W (δ^3) hW (fun z=>by
    rw [ContinuousMap.pow_apply]
    exact pow_nonneg (hδ z) _)
  have hK : 0≤covariance ν W K K := covariance_self_nonneg ν W K hW
  have hlin (c d : ℝ) :
      expectation ν W (ContinuousMap.const Y c*δ+ContinuousMap.const Y d*δ^3)=c*M₁+d*M₃ := by
    rw [expectation_add,expectation_const_mul,expectation_const_mul]
  have hD := expectation_mono ν W D
    (ContinuousMap.const Y (2*s)*δ+ContinuousMap.const Y (2*s+s^2)*δ^3) hW
    (fun z=>contactDebit_le_deficit x μ a hs (p z).1 (p z).2)
  rw [hlin] at hD
  refine ⟨hD,?_⟩
  have hM := expectation_mono ν W ((S-P)*(S-P))
    (ContinuousMap.const Y 16*δ+ContinuousMap.const Y (s^2/4)*δ^3) hW (fun z=>by
      have h := (relativeScore_budget x μ a hs (p z).1 (p z).2).2.2
      change (S z-P z)*(S z-P z)≤16*δ z+(s^2/4)*(δ z)^3
      rw [←pow_two]
      exact h)
  rw [hlin] at hM
  have he :
      covariance ν W (S+T) (S+T)-covariance ν W (P+T) (P+T)=covariance ν W (S-P) K := by
    simp only [K,covariance,add_mul,mul_add,sub_mul,expectation_add,expectation_sub,mul_comm T S,
      mul_comm T P,mul_comm P S]
    ring
  rw [he]
  have hvar : covariance ν W (S-P) (S-P)≤16*M₁+(s^2/4)*M₃ := by
    unfold covariance
    linarith only [hM, mul_self_nonneg (expectation ν W (S-P))]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hK]
  exact (covariance_sq_le ν W (S-P) K hW).trans (mul_le_mul_of_nonneg_right hvar hK)


/-- For an unmarked selected turn the covariance substitution costs at
most the geometric moment error times the uniform outgoing score scale.
All covariances use the same specified normalized law. -/
theorem relativeScore_turn_moment_budget (ν : Measure Y) [IsProbabilityMeasure ν]
    (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ} (hs : 0≤s)
    (p : C(Y,Field n × Field (doubleIndex n))) (W : C(Y,ℝ)) (hW : ∀z,0<W z)
    (T : C(Y,ℝ)) (hT : ∀z,|T z|≤(65/4)*s) :
    let δ := (starDeficitMark x).comp p
    let S := (incomingScoreMark x μ a s).comp p
    let P := (relativeScoreMark x μ a s).comp p
    let D := (starContactDebitMark x μ a s).comp p
    let M₁ := expectation ν W δ
    let M₃ := expectation ν W (δ^3)
    expectation ν W D ≤ 2*s*M₁+(2*s+s^2)*M₃ ∧
      |covariance ν W (S+T) (S+T)-covariance ν W (P+T) (P+T)| ≤
        (69/2)*s*Real.sqrt (16*M₁+(s^2/4)*M₃) := by
  let δ := (starDeficitMark x).comp p
  let S := (incomingScoreMark x μ a s).comp p
  let P := (relativeScoreMark x μ a s).comp p
  let K := (S+T)+(P+T)
  let R := Real.sqrt (16*expectation ν W δ+(s^2/4)*expectation ν W (δ^3))
  have h := relativeScore_moment_budget ν x μ a hs p W hW T
  refine ⟨h.1,h.2.trans ?_⟩
  have hbound (z : Y) : |K z|≤(69/2)*s := by
    have h₁ : |S z|≤s := (orbit_bounds hs _ (row x μ (p z).1 (p z).2) _
      (row_norm_le x μ (p z).1 (p z).2) (velocity_norm_le x μ a (p z).1 (p z).2)).1
    have h₂ : |P z|≤s := relativeScore_abs_le x μ a hs (p z).1 (p z).2
    change |(S z+T z)+(P z+T z)|≤_
    calc
      _ ≤ |S z+T z|+|P z+T z| := abs_add_le _ _
      _ ≤ (|S z|+|T z|)+(|P z|+|T z|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ _ := by linarith only [h₁,h₂,hT z]
  have hvar := covariance_self_le_sq ν W K hW (by positivity) hbound
  have hscale := Real.sqrt_le_sqrt hvar
  rw [Real.sqrt_sq (by positivity)] at hscale
  change R*Real.sqrt (covariance ν W K K)≤(69/2)*s*R
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_right hscale (show 0≤R from Real.sqrt_nonneg _)

end Integrated

open SU2WilsonAveragedFiniteEnergy (coherenceSourceScale coherenceSourceScale_pos
  wilson_meanDefect_exp_moment_le)
open SU2WilsonAveragedClassical (meanDefect meanDefect_nonneg)
open SU2WilsonAveragedNormalizer (norm_defect_le_meanDefect)

/-- Local alignment source rate at the original Wilson step. -/
def starSourceRate : ℝ := min (1/2) (coherenceSourceScale/32)

lemma starSourceRate_pos : 0<starSourceRate :=
  lt_min (by norm_num) (div_pos coherenceSourceScale_pos (by norm_num))

/-- The original full Wilson law pays both parts of the local alignment
deficit. The current field is integrated with the actual generated law. -/
theorem wilson_starDeficit_laplace_le (x : Site 4 n) {β : ℝ} (hβ : 0<β) :
    (∫p,Real.exp (starSourceRate*(4*β)*starDeficit x p.1 p.2)
      ∂jointLaw n (4*β) (wilsonDensity n β)) ≤
      Real.exp (128*starSourceRate+256*SU2WilsonAssembly.Periodic.partitionCost) := by
  let ν:=fineLaw n (wilsonDensity n β)
  let : IsProbabilityMeasure ν:=isProbabilityMeasure_normalizedLaw volume _ (wilsonDensity_pos n β)
  let A := cutLinks {x}
  have hr := jointLaw_starDeficit_laplace_le x (show 0≤4*β by positivity) starSourceRate_pos.le
    (min_le_left _ _) (wilsonDensity n β) (wilsonDensity_pos n β)
  rw [Real.exp_add]
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let f (X : Field (doubleIndex n)) (l : Link 4 n) :=
    coherenceSourceScale*β*meanDefect X l
  have hsum : (∑_l∈A,(1/8:ℝ))=1 := by
    simp only [A,sum_const,nsmul_eq_mul,star_card x]
    norm_num
  have hp (X : Field (doubleIndex n)) :
      Real.exp (starSourceRate*(4*β)*starRadiusDeficit x X)≤
        ∑l∈A,(1/8:ℝ)*Real.exp (f X l) := by
    have h :=
      convexOn_exp.map_sum_le (t:=A) (w:=fun _=>(1/8:ℝ)) (p:=f X)
        (fun _ _=>by norm_num) hsum (fun _ _=>Set.mem_univ _)
    simp only [smul_eq_mul] at h
    apply (Real.exp_le_exp.mpr ?_).trans h
    have hrate : starSourceRate*(4*β)≤(1/8)*coherenceSourceScale*β := by
      calc
        _ ≤ (coherenceSourceScale/32)*(4*β) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by ring
    unfold starRadiusDeficit
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    calc
      _ ≤ (1/8)*coherenceSourceScale*β*(1-‖mean X l‖) := by
        exact mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr (norm_mean_le X l))
      _ ≤ (1/8)*f X l := by
        rw [show (1/8:ℝ)*f X l=(1/8)*coherenceSourceScale*β*meanDefect X l by unfold f;ring]
        exact mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect X l)
          (mul_nonneg (mul_nonneg (by norm_num) coherenceSourceScale_pos.le) hβ.le)
  have hi (g : Field (doubleIndex n)→ℝ) (hg : Continuous g) : Integrable g ν :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hg
  have hf (l : Link 4 n) : Continuous (fun X=>Real.exp (f X l)) := by
    unfold f meanDefect WilsonDyadicGeometry.blockField
    fun_prop
  refine (integral_mono (hi _ (by fun_prop)) (hi _ (by
    apply continuous_finsetSum
    exact fun l _=>continuous_const.mul (hf l))) hp).trans ?_
  rw [integral_finsetSum A (f:=fun l X=>(1/8:ℝ)*Real.exp (f X l))
    (fun l _=>hi _ (continuous_const.mul (hf l)))]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑_l∈A,(1/8:ℝ)*Real.exp (256*SU2WilsonAssembly.Periodic.partitionCost) :=
      sum_le_sum (fun l _=>mul_le_mul_of_nonneg_left (wilson_meanDefect_exp_moment_le n hβ l) (by norm_num))
    _ = _ := by rw [←sum_mul,hsum,one_mul]

/-- The unrestricted original joint law has every local alignment moment
in thermal units. Later fixed-retained laws need additional estimates. -/
theorem wilson_starDeficit_moment_le (x : Site 4 n) {β : ℝ} (hβ : 0<β) (k : ℕ) :
    (∫p,((4*β)*starDeficit x p.1 p.2)^k ∂jointLaw n (4*β) (wilsonDensity n β)) ≤
      (k.factorial:ℝ)*Real.exp (128*starSourceRate+256*SU2WilsonAssembly.Periodic.partitionCost)/
        starSourceRate^k := by
  let ν := (volume : Measure (Field n)).prod (volume : Measure (Field (doubleIndex n)))
  let W := WilsonKernelTransport.joint volume (kernel n (4*β)) (wilsonDensity n β)
  have hW := WilsonKernelTransport.joint_pos volume (kernel n (4*β)) _ (wilsonDensity_pos n β)
  let D : C(Field n × Field (doubleIndex n),ℝ) :=
    ⟨fun p=>4*β*starDeficit x p.1 p.2,by fun_prop⟩
  have he (G : C(Field n × Field (doubleIndex n),ℝ)) : expectation ν W G=
      ∫p,G p ∂jointLaw n (4*β) (wilsonDensity n β) :=
    (integral_normalizedLaw _ _ hW G).symm
  have hsource : expectation ν W ⟨fun p=>Real.exp (starSourceRate*D p),by fun_prop⟩≤
      Real.exp (128*starSourceRate+256*SU2WilsonAssembly.Periodic.partitionCost) := by
    rw [he]
    simpa only [D,ContinuousMap.coe_mk,mul_assoc] using wilson_starDeficit_laplace_le x hβ
  have h := expectation_pow_le_of_exp ν W D hW (fun p=>
    mul_nonneg (by positivity) (starDeficit_nonneg x p.1 p.2))
    starSourceRate_pos hsource k
  rw [he] at h
  exact h

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeResponse
