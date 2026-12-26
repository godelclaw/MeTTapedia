import Mettapedia.QuantumTheory.YangMills.CenteredStarTilt

/-!
# Entrance cost of a star in the Wilson measure

Changing the eight links and testing the resulting signed face
chords use the same local energy. Any antipodal pattern has total
reference energy 24. The upper bound allows the pattern to depend
on the configuration. The fractional likelihood estimate uses all
configurations without a chord cutoff.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open StrongCouplingCrossing (Plane)
open SU2RectangularTrace (Square energy)


variable {n : Axis → ℕ}
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential_bounds)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open CenteredTileBound (left right gap triangle front)
open CenteredTileBound.Exchange (continuous_front face_square)
open SU2RectangularTrace (Z subset_moment_full)

def localEnergy (U : Config n) := ∑ p ∈ incident n, energy U p

@[fun_prop] theorem continuous_localEnergy :
    Continuous (localEnergy (n := n)) := by
  apply continuous_finsetSum
  intro p _
  have he : (fun U : Config n => energy U p) =
      fun U => (front U p.1 p.2.1.1 p.2.1.2)^2 / 2 := by
    funext U
    rw [face_square,energy]
    ring
  rw [he]
  fun_prop

theorem gap_energy (x y : SU2) : gap x y ^ 2 = 2 * potential (y⁻¹*x) := by
  rw [← left y⁻¹,inv_mul_cancel,gap,quaternion_one,norm_quaternion_sub_one_sq]

theorem reference_gap (q : Letter → SU2) (c : Corner) :
    gap (q (fstDir c)) (q (sndDir c)) ^ 2 = 2 * price q c :=
  gap_energy _ _

theorem observed_gap (U : Config n) (c : Corner) :
    gap (around U c) 1 ^ 2 = 2 * potential (around U c) := by
  rw [gap_energy,inv_one,one_mul]

/-- Every sign of each incident plane is tested. -/
def matchesStar (q : Letter → SU2) (δ : ℝ) (U : Config n) : Prop :=
  ∀ c : Corner, |gap (around U c) 1 - gap (q (fstDir c)) (q (sndDir c))| ≤ δ

theorem observed_energy (hn : ∀ i, 2 ≤ n i) {δ : ℝ} {a : Pattern} {U : Config n}
    (hm : matchesStar (pair a) δ U) : 24 - 48*δ ≤ localEnergy U := by
  have he (c : Corner) : price (pair a) c - 2*δ ≤ potential (around U c) := by
    let x := gap (around U c) 1
    let y := gap (pair a (fstDir c)) (pair a (sndDir c))
    have hh : |x - y| ≤ δ := hm c
    have hu : y ≤ 2 := by
      unfold y gap
      exact (norm_sub_le _ _).trans (by rw [norm_quaternion,norm_quaternion]; norm_num)
    have ht : 0 ≤ δ := (abs_nonneg _).trans hh
    have hx : x^2 = 2 * potential (around U c) := observed_gap ..
    have hy : y^2 = 2 * price (pair a) c := reference_gap ..
    have hxy : 0 ≤ y := norm_nonneg _
    nlinarith [sq_nonneg (y-x), mul_le_mul_of_nonneg_right (abs_le.mp hh).1 hxy]
  have hs := sum_le_sum (s := univ) (fun c _ => he c)
  rw [sum_sub_distrib,total_price,sum_const,card_univ,corner_count,nsmul_eq_mul] at hs
  rw [localEnergy,sum_corners hn]
  unfold around at hs
  push_cast at hs
  linarith


variable [∀ i, NeZero (n i)] {B : ℝ}

theorem incidence_moment (hn : ∀ i, 2 ≤ n i) (hv : ∀ i, Even (n i))
    (hb : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    {f : Config n → ℝ} (hf : Measurable f) (h₀ : ∀ U, 0 ≤ f U)
    {d : ℝ} (hd : ∀ U, f U ≤ Real.exp (d + t*B*localEnergy U)) :
    (∫ U, wilson (unit n) B U * f U) ≤ Z B n * Real.exp (d - 36*Real.log (1-t)) := by
  let H (U : Config n) := wilson (unit n) B U * Real.exp (t*B*localEnergy U)
  have hc : Continuous H :=
    (wilson (unit n) B).continuous.mul (continuous_const.mul continuous_localEnergy).rexp
  have hh (U : Config n) : wilson (unit n) B U * f U ≤ Real.exp d * H U := by
    unfold H
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hd U) (Real.exp_pos _).le
  have hi : Integrable (fun U => Real.exp d * H U) volume :=
    integrable_continuous_fun volume (continuous_const.mul hc :
    Continuous (fun U => Real.exp d * H U))
  have hi' : Integrable (fun U => wilson (unit n) B U * f U) volume :=
    hi.mono' (((wilson (unit n) B).continuous.measurable.mul hf).aestronglyMeasurable)
      (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ wilson (unit n) B U from (Real.exp_pos _).le) (h₀ U))]
        exact hh U)
  refine (integral_mono hi' hi hh).trans ?_
  rw [integral_const_mul,sub_eq_add_neg,Real.exp_add,mul_left_comm]
  have he := subset_moment_full hv hb ht ht' (incident n)
  rw [incident_card hn] at he
  norm_num at he
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

/-- This covers the union over patterns. In applications the test can
be the conditional probability of an entire history of signed readings. -/
theorem incidence_upper (hn : ∀ i, 2 ≤ n i) (hv : ∀ i, Even (n i))
    (hb : 1 < B) {δ : ℝ} {f : Config n → ℝ}
    (hf : Measurable f) (h₀ : ∀ U, 0 ≤ f U) (h₁ : ∀ U, f U ≤ 1)
    (ht : ∀ U, 0 < f U → ∃ a : Pattern, matchesStar (pair a) δ U) :
    (∫ U, wilson (unit n) B U * f U) ≤
      Z B n * (B^36 * Real.exp (-(B-1)*(24-48*δ))) := by
  have hp : 0 < B := by linarith
  have hs : 0 < B⁻¹ := by positivity
  have ha : 0 ≤ 1 - B⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb.le)
  have he (U : Config n) :
      f U ≤ Real.exp (-(B-1)*(24-48*δ) + (1-B⁻¹)*B*localEnergy U) := by
    rcases le_or_gt (f U) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    obtain ⟨a,hm⟩ := ht U h
    refine (h₁ U).trans (Real.one_le_exp_iff.mpr ?_)
    rw [sub_mul 1,one_mul,inv_mul_cancel₀ hp.ne']
    linarith [mul_le_mul_of_nonneg_left (observed_energy hn hm) (sub_nonneg.mpr hb.le)]
  refine (incidence_moment hn hv hp.le ha (by linarith) hf h₀ he).trans_eq ?_
  rw [sub_sub_cancel,Real.log_inv,mul_neg,sub_neg_eq_add,Real.exp_add,mul_comm (Real.exp _)]
  rw [show (36:ℝ) = (36:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]


theorem price_frame (q : Letter → SU2) (h : SU2) (c : Corner) :
    price (frame h q) c = price q c := by
  unfold price frame
  rw [← WilsonBianchi.potential_conjugate h ((q (sndDir c))⁻¹ * q (fstDir c))]
  congr 1
  group

/-- Complete the square in the two chords before summing over corners. -/
theorem two_costs {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (l m x : SU2) :
    t*(1-t)*potential (m⁻¹*l) ≤
      (1-t)*potential x + t*potential (l*x*m⁻¹) := by
  let u := gap x 1
  let v := gap (l*x*m⁻¹) 1
  have he : gap l m ≤ u+v := by
    refine (triangle l (l*x) m).trans_eq ?_
    have ha : gap l (l*x) = u := by
      simpa only [u,mul_one] using (left l 1 x).trans (CenteredTileBound.symm 1 x)
    have hb : gap (l*x) m = v := by
      unfold v
      rw [← right _ 1 m,one_mul,inv_mul_cancel_right]
    rw [ha,hb]
  have hx : u^2 = 2*potential x := by unfold u; rw [gap_energy,inv_one,one_mul]
  have hy : v^2 = 2*potential (l*x*m⁻¹) := by
    unfold v
    rw [gap_energy,inv_one,one_mul]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ gap l m from norm_nonneg _)
    he 2) (mul_nonneg ht (sub_nonneg.mpr ht'))
  rw [gap_energy] at hh
  rw [show potential x = u^2/2 by linarith,show potential (l*x*m⁻¹) = v^2/2 by linarith]
  nlinarith only [hh,sq_nonneg ((1-t)*u-t*v)]

theorem work_energy (hn : ∀ i, 2 ≤ n i) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (q : Letter → SU2) (U : Config n) (h : SU2) :
    t*(1-t)*(∑ c, price q c) ≤ localEnergy U + t*work q U h := by
  rw [localEnergy,sum_corners hn,work,action_diff hn,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have he := two_costs ht ht' (frame h q (fstDir c)) (frame h q (sndDir c)) (around U c)
  rw [← price_frame q h c]
  unfold price
  unfold around at *
  linarith only [he]

theorem tilt_energy (hn : ∀ i, 2 ≤ n i) (hb : 0 ≤ B)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (q : Letter → SU2) (U : Config n) :
    tilt B q U ≤ Real.exp (B*(localEnergy U / t - (1-t)*∑ c, price q c)) := by
  have hc : Continuous (fun h => -B * work q⁻¹ U h) :=
    continuous_const.mul ((continuous_work (n := n) q⁻¹).comp (f := fun h : SU2 => (U,h))
      (continuous_const.prodMk continuous_id))
  refine le_trans (integral_mono (integrable_continuous_fun _ hc.rexp)
    (integrable_const (Real.exp (B*(localEnergy U / t - (1-t)*∑ c, price q c)))) ?_) (by simp)
  intro h
  have hh := work_energy hn ht.le ht' q⁻¹ U h
  simp_rw [price_inv] at hh
  apply Real.exp_le_exp.mpr
  rw [neg_mul,← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ hb
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  linarith


/-- The order can approach zero and the auxiliary fraction can
approach the order. The prefactor is independent of the volume. -/
theorem fractional (hn : ∀ i, 2 ≤ n i) (hv : ∀ i, Even (n i)) (hb : 0 ≤ B)
    {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) (ht' : t ≤ 1) (q : Letter → SU2) :
    (∫ U : Config n, wilson (unit n) B U * (tilt B q U)^r) ≤
      Z B n * Real.exp (-r*(1-t)*B*(∑ c, price q c) - 36*Real.log (1-r/t)) := by
  have hp := hr.trans_lt ht
  refine incidence_moment hn hv hb (div_nonneg hr hp.le) ((div_lt_one hp).mpr ht)
    ((tilt (n := n) B q).continuous.measurable.pow_const r)
    (fun U => Real.rpow_nonneg (tilt_pos _ _ U).le _) ?_
  intro U
  refine (Real.rpow_le_rpow (tilt_pos _ _ U).le (tilt_energy hn hb hp ht' q U) hr).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  field_simp
  ring

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
