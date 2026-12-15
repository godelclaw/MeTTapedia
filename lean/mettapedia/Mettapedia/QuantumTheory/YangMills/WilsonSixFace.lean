import Mettapedia.QuantumTheory.YangMills.WilsonCubeCompetition

/-!
# Boundary estimates for the six plaquettes through a link

The energetic ceiling comes from comparing at the same interpolation
parameter. On a flat exterior the three perpendicular corners constrain
the imaginary parts of the parallel crossings. The last two connector
directions have different costs. In the penultimate direction one more
step survives on each side of the translated path.

The local geometry identifying the contributing squares and the finite
word and interval certificates are separate from these inequalities.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Real
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonSixFace

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel WilsonAntipodalEnergy WilsonExterior

section Comparison

/-- Two lifts with opposite turns have the same angle at the antipode.
The odd parts of their kernel costs cancel in the average. -/
theorem cheaper_turn (x y : ℝ) (cost : Fin 4 → ℝ)
    (hc : ∀ i, cost i ≤ 1) (δ : ℝ)
    (ht : x+y = 8 * (1-cos (δ/4)) * ∑ i, cost i) :
    min x y ≤ δ^2/2 := by
  have he := sum_le_sum (s:=univ) (fun i _ => hc i)
  norm_num at he
  have hh : 0 ≤ 8 * (1-cos (δ/4)) := by linarith [cos_le_one (δ/4)]
  linarith only [mul_le_mul_of_nonneg_left he hh, ht, min_le_left x y,
    min_le_right x y, (show 1-(δ/4)^2/2 ≤ cos (δ/4) from one_sub_sq_div_two_le_cos)]

/-- Bound the excess of a one-face change over its value at angle π.
Here δ is the remaining angle to the antipode. -/
theorem antipodal_excess {A Y δ : ℝ} (ha : 117719/100000 ≤ A)
    (hδ : 0 ≤ δ) (ht : Y-A ≤ 8/5*δ^2)
    (hy : Y ≤ 845/1000 ∨ Y+201/100*δ ≤ 12895/10000) :
    Y-A < 51/10000 := by
  by_cases hs : δ ≤ 56/1000
  · nlinarith only [ht,pow_le_pow_left₀ hδ hs 2]
  rcases hy with h | h <;> linarith

/-- Every competitor tying the vacuum obeys the same ceiling as the
six-face trial, up to six one-face errors. -/
theorem ceiling {z E : ℝ} (Y A : Fin 6 → ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hE : E = z * ∑ i, Y i) (hA : z * ∑ i, A i ≤ 6982/1000)
    (h : ∀ i, Y i-A i ≤ 51/10000) : E < 702/100 := by
  have hc := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib] at hc
  norm_num at hc
  linarith only [mul_le_mul_of_nonneg_left hc hz.1,hE,hA,hz.2]

/-- Endpoints of the half-space estimate for a single edge. The first
two ranges use the split-word certificates. -/
theorem half_space {S r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (low : r ≤ 215/1000 → 432/100 ≤ S+8*r)
    (mid : r ≤ 4/10 → 261/100 ≤ S)
    (high : 1-r^2 ≤ 58/100*S) : 432/100 ≤ S+8*r := by
  by_cases h : r ≤ 215/1000
  · exact low h
  by_cases hh : r ≤ 4/10
  · linarith only [mid hh,h]
  nlinarith only [high,hr.2,hh,
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (sub_nonneg.mpr hr.2)]

/-- The two incoming edges perpendicular to the central direction
cannot both be exceptional. The common endpoint needs a joint bound. -/
theorem incoming_pair {S r t : ℝ}
    (er : 518/100 < S+8*r) (et : 518/100 < S+8*t)
    (cut : 432/100 + 432/100 ≤ S+8*r+8*t ∨
      (r ≤ 3/10 → t ≤ 3/10 → 703/100 ≤ S+8*r+8*t)) :
    702/100 < S+8*r+8*t := by
  rcases cut with h | joint
  · linarith only [h]
  by_cases a : r ≤ 3/10
  · by_cases b : t ≤ 3/10
    · linarith only [joint a b]
    linarith only [b,er]
  linarith only [a,et]

end Comparison

section Corners

/-- The three plane equations, expressed in the common exterior frame. -/
theorem three_corners (h k l : ℍ) (a : h+k = 0) (b : k+l = 0) (c : h+l = 0) :
    h = 0 ∧ k = 0 ∧ l = 0 := by
  have eh : (2:ℝ) • h = 0 := by
    calc
      _ = h+k+(h+l)-(k+l) := by module
      _ = 0 := by rw [a,b,c]; simp
  have hz := (smul_eq_zero.mp eh).resolve_left (by norm_num)
  simp [hz] at a c
  exact ⟨hz,a,c⟩

/-- The two-strip bound. The square over a central crossing is used
twice. Half its action goes to each strip. -/
theorem strip {u w T : ℝ}
    (h : u^2 + w^2/3 + (u-w)^2/3 ≤ T) :
    21/40*(u^2+w^2) ≤ T := by
  linarith only [h, sq_nonneg (12*u-5*w), sq_nonneg u, sq_nonneg w]

/-- Four pairs of length-two words at a tip perpendicular to the
penultimate connector direction. x is the real part of the mean. -/
theorem four_strips (u w T : Fin 4 → ℝ) {x S : ℝ}
    (hx : ∑ i, (u i^2+w i^2) = 16*(1-x))
    (h : ∀ i, u i^2 + w i^2/3 + (u i-w i)^2/3 ≤ T i)
    (hs : ∑ i, T i ≤ S) : 84/10*(1-x) ≤ S := by
  have hh := sum_le_sum (s:=univ) (fun i _ => strip (h i))
  rw [← mul_sum,hx] at hh
  linarith only [hs,hh]

end Corners


section Alignment

/-- At least half the words on the exposed plane are identity. -/
theorem effective_range (B : SU2) {r : ℝ} (hr : 0 < r)
    (hu : ‖(2*r) • quaternion B - (1:ℍ)‖ ≤ 1) : r ≤ (quaternion B).re := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_sq_real, norm_smul, norm_one, norm_quaternion,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*r), real_inner_smul_left] at hn
  simp only [Quaternion.inner_def, star_one, mul_one] at hn
  apply le_of_mul_le_mul_left _ hr
  linarith only [hn]

lemma reflected_tip {a r : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) :
    7028/1000 ≤ 84/10*(1-r*a)+8*r*a^2 := by
  by_cases h : 0 ≤ 8*a^2-84/10*a
  · linarith only [mul_nonneg hr h]
  linarith only [mul_le_mul_of_nonpos_right ha (le_of_not_ge h),
    mul_nonneg (sq_nonneg (a-7/10)) (show 0 ≤ 8*a+28/10 by linarith)]

/-- The noncommuting estimate at the last two parallel tips. The
first two hypotheses on r allow the singular case r = 0. -/
theorem tip_alignment (B V : SU2) {r S : ℝ} (hr : 0 ≤ r)
    (hu : ‖(2*r) • quaternion B - (1:ℍ)‖ ≤ 1)
    (hc : 0 < r → (quaternion B).im - (quaternion V).im = 0)
    (hs : 84/10*(1-r*(quaternion B).re) ≤ S)
    (he : S+4*r*(1-pairing V (quaternion B)) < 702/100) :
    0 < r ∧ V = B := by
  have hp : 0 < r := by
    rcases hr.eq_or_lt with h | h
    · rw [← h] at hs he
      linarith
    exact h
  refine ⟨hp, ?_⟩
  by_contra h
  rw [ridge_reflection B V (sub_eq_zero.mp (hc hp)).symm h] at he
  linarith only [he,hs,reflected_tip hr (effective_range B hp hu)]

/-- Changing only the real sign of a crossing cannot decrease the
estimate for a doubled word. The factor X is the actual ordered product. -/
lemma doubled_term (X B C : SU2)
    (hc : (quaternion C).im = (quaternion B).im) (ha : 0 ≤ (quaternion B).re) :
    (quaternion C).re + pairing X (quaternion C) ≤
      (quaternion B).re + pairing X (quaternion B) := by
  have hci := congrArg QuaternionAlgebra.imI hc
  have hcj := congrArg QuaternionAlgebra.imJ hc
  have hck := congrArg QuaternionAlgebra.imK hc
  simp only [Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at hci hcj hck
  have hb := normSq_quaternion B
  have hC := normSq_quaternion C
  have hX := normSq_quaternion X
  simp only [Quaternion.normSq_def', hci,hcj,hck] at hb hC hX
  have hre : (quaternion C).re ≤ (quaternion B).re := by nlinarith only [hb,hC,ha]
  have h1 : -1 ≤ (quaternion X).re := by
    nlinarith only [hX,sq_nonneg (quaternion X).imI,sq_nonneg (quaternion X).imJ,
      sq_nonneg (quaternion X).imK]
  simp only [pairing,Quaternion.inner_def,Quaternion.re_mul,Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,hci,hcj,hck]
  linarith only [mul_nonneg (sub_nonneg.mpr hre) (sub_nonneg.mpr h1)]

/-- The last direction is tangential when the penultimate plane is
flat. Its two translations in that direction are identical. Here C
lists crossings and X lists products of the two links on the first layer. -/
theorem doubled_cost (X C : Fin 4 → SU2) (B : SU2) {r : ℝ}
    (hr : 0 ≤ r) (ha : r ≤ (quaternion B).re)
    (hc : ∀ i, (quaternion (C i)).im = (quaternion B).im)
    (hm : ∑ i, quaternion (X i) = (4:ℝ) • ((2*r) • quaternion B - (1:ℍ))) :
    8 ≤ (∑ i, (2 - (quaternion (C i)).re - pairing (X i) (quaternion (C i)))) + 8*r := by
  have hh := sum_le_sum (s:=univ) (fun i _ =>
    doubled_term (X i) B (C i) (hc i) (hr.trans ha))
  have hmean := congrArg (fun q : ℍ => ⟪q,quaternion B⟫_ℝ) hm
  rw [sum_inner,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_quaternion] at hmean
  have h₁ : ⟪(1:ℍ),quaternion B⟫_ℝ = (quaternion B).re := by
    rw [real_inner_comm]
    simp [Quaternion.inner_def]
  rw [h₁] at hmean
  simp only [pairing,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh ⊢
  push_cast at hh ⊢
  linarith only [hh,hmean]

end Alignment



section Mixed

private lemma variance (X : Fin 8 → SU2) (M : ℍ)
    (hx : ∑ i, quaternion (X i) = (8:ℝ) • M) :
    ∑ i, ‖quaternion (X i) - M‖^2 = 8*(1-‖M‖^2) := by
  simp only [norm_sub_sq_real, norm_quaternion, sum_add_distrib, sum_sub_distrib,
    sum_const, ← mul_sum, ← sum_inner, hx, real_inner_smul_left,
    real_inner_self_eq_norm_sq, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Estimate of the common color term with both empirical means
retained. In the application C repeats each crossing twice. -/
theorem crossing_covariance (X C : Fin 8 → SU2) (M N : ℍ)
    (hx : ∑ i, quaternion (X i) = (8:ℝ) • M)
    (hc : ∑ i, quaternion (C i) = (8:ℝ) • N) :
    ((∑ i, pairing (X i) (quaternion (C i))) - 8*⟪M,N⟫_ℝ)^2 ≤
      64*(1-‖M‖^2)*(1-‖N‖^2) := by
  let u := fun i => quaternion (X i)-M
  let v := fun i => quaternion (C i)-N
  have he : (∑ i, ⟪u i,v i⟫_ℝ) =
      (∑ i, pairing (X i) (quaternion (C i))) - 8*⟪M,N⟫_ℝ := by
    simp only [u,v,pairing,inner_sub_left,inner_sub_right,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [← sum_inner, ← inner_sum,hx,hc,real_inner_smul_left,real_inner_smul_right]
    push_cast
    ring
  have hi : |∑ i, ⟪u i,v i⟫_ℝ| ≤ ∑ i, ‖u i‖ * ‖v i‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  have hcauchy := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hh := (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans hcauchy
  rw [sq_abs,he,show ∑ i, ‖u i‖^2 = _ from variance X M hx,
    show ∑ i, ‖v i‖^2 = _ from variance C N hc] at hh
  linarith only [hh]

/-- Minimize the mixed-sign word estimate over the length r. The
discriminant test is independent of r. -/
theorem mixed_reserve {L u a r q t : ℝ} (hl : 0 < L)
    (hr : 0 < r) (ha : r ≤ a) (hq : 0 ≤ q)
    (hd : L*(L+4*a*u) ≥ 64*a^2*q)
    (ht : t^2 ≤ 256*r*(a-r)*q) : t ≤ L+4*r*u := by
  have hp := hr.trans_le ha
  have h₁ : 0 ≤ L+4*a*u := nonneg_of_mul_nonneg_right
    (le_trans (by positivity) hd) hl
  have h₂ : 0 ≤ a-r := sub_nonneg.mpr ha
  have h₃ : 0 ≤ a*(L+4*r*u) := by
    linarith only [mul_nonneg h₂ hl.le,mul_nonneg hr.le h₁]
  have h₄ : (a*t)^2 ≤ (a*(L+4*r*u))^2 := by
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg a),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*r*(a-r) by positivity),
      sq_nonneg ((a-r)*L-r*(L+4*a*u))]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h₄, h₃]

/-- Full cost estimate with a possibly mixed real sign at a tangential
edge. M is the mean of the eight nonconstant products. N is the mean
of the eight crossings. The last hypothesis is the scalar interval test. -/
theorem mixed_price (X C : Fin 8 → SU2) (M N : ℍ)
    (hx : ∑ i, quaternion (X i) = (8:ℝ) • M)
    (hc : ∑ i, quaternion (C i) = (8:ℝ) • N)
    {r a q B u K : ℝ}
    (hr : 0 < r) (ha : r ≤ a) (hq : 0 ≤ q)
    (hm : 1-‖M‖^2 = 4*r*(a-r)) (hn : 1-‖N‖^2 = q)
    (hB : K < B)
    (hd : (B-K)*(B-K+4*a*u) ≥ 64*a^2*q) :
    K ≤ B + 4*r*u + 8*⟪M,N⟫_ℝ - ∑ i, pairing (X i) (quaternion (C i)) := by
  have ht := crossing_covariance X C M N hx hc
  rw [hm,hn] at ht
  have hh := mixed_reserve (sub_pos.mpr hB) hr ha hq hd
    (t:=(∑ i, pairing (X i) (quaternion (C i))) - 8*⟪M,N⟫_ℝ)
    (by linarith only [ht])
  linarith only [hh]

end Mixed



section Angles

/-- Lower cost of a tangential edge on the exposed plane, below
the six-face ceiling. -/
def facePrice (v : ℝ) : ℝ := (1-cos v)*(87/20+7/20*cos v)

lemma price_mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (h : x ≤ y) :
    facePrice x ≤ facePrice y := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hx hy h
  have hp : 0 ≤ 4+7/20*(cos x+cos y) := by
    linarith only [neg_one_le_cos x,neg_one_le_cos y]
  unfold facePrice
  linarith only [mul_nonneg hp (sub_nonneg.mpr hc)]

lemma pair_formula (p b : ℝ) :
    facePrice (p+b) + facePrice (p-b) =
      8+7/20 - 8*cos p*cos b - 7/20*cos (2*p)*cos (2*b) := by
  have he (v : ℝ) : facePrice v = 4+7/40-4*cos v-7/40*cos (2*v) := by
    rw [facePrice,cos_two_mul]
    ring
  have h (x y : ℝ) : cos (x+y)+cos (x-y) = 2*cos x*cos y := by
    rw [cos_add, cos_sub]
    ring
  rw [he,he,mul_add,mul_sub]
  linarith only [h p b,h (2*p) (2*b)]

lemma balance {p b d : ℝ} (hp : 0 ≤ p) (hu : p ≤ (π+12/5)/4)
    (hb : |b| ≤ π) (hd : |d| ≤ |b|) :
    facePrice (p+d) + facePrice (p-d) ≤ facePrice (p+b) + facePrice (p-b) := by
  have h₀ : 7/40 ≤ cos p := by
    have he : sin (18/100) ≤ sin (π/2-p) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith only [hp]) (by linarith only [hu,pi_gt_d2])
    rw [sin_pi_div_two_sub] at he
    linarith only [he,sin_ge_sub_cube (show (0:ℝ) ≤ 18/100 by norm_num)]
  have he := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb hd
  rw [cos_abs,cos_abs] at he
  have hx : -2 ≤ cos (2*p)*(cos d+cos b) := by
    have ht := abs_cos_le_one (2*p)
    have hh := abs_add_le (cos d) (cos b)
    have h' := mul_le_mul ht
      (show |cos d+cos b| ≤ 2 by linarith [abs_cos_le_one d,abs_cos_le_one b])
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h'
    linarith only [(abs_le.mp h').1]
  have hw : 0 ≤ 8*cos p+7/10*cos (2*p)*(cos d+cos b) := by
    linarith only [hx,h₀]
  rw [pair_formula, pair_formula,cos_two_mul d,cos_two_mul b]
  linarith only [mul_nonneg hw (sub_nonneg.mpr he)]

/-- Balance the two extremes first so that one is exactly the
triple mean. Then balance the other two. -/
theorem equal_triple {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 12/5) (hs : x+y+z ≤ π) :
    3*facePrice ((x+y+z)/3) ≤ facePrice x + facePrice y + facePrice z := by
  let v := (x+y+z)/3
  have hv : x ≤ v ∧ v ≤ z := by unfold v; constructor <;> linarith
  have h₁ := balance (p:=(x+z)/2) (b:=(z-x)/2) (d:=v-(x+z)/2)
    (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith [pi_pos])
    (by rw [abs_of_nonneg (show 0 ≤ (z-x)/2 by linarith), abs_le]
        constructor <;> linarith [hv.1,hv.2])
  have h₂ := balance (p:=v) (b:=v-y) (d:=0) (by linarith [hv.1])
    (by unfold v; linarith [pi_lt_d2]) (by rw [abs_le]; constructor <;> linarith [pi_gt_d2,hv.1,hv.2])
    (by rw [abs_zero]; exact abs_nonneg _)
  rw [show (x+z)/2+(v-(x+z)/2) = v by ring,
      show (x+z)/2-(v-(x+z)/2) = v+(v-y) by unfold v; ring,
      show (x+z)/2+(z-x)/2 = z by ring, show (x+z)/2-(z-x)/2 = x by ring] at h₁
  rw [add_zero,sub_zero,show v-(v-y)=y by ring] at h₂
  linarith only [h₁,h₂]

end Angles



section Tangential

/-- Cost of the private edges of a face. Their angles are listed in
increasing order. Rescaling here is only a comparison of real numbers. -/
theorem private_cost {x y z s v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 12/5) (hs : s ≤ π) (hv : 0 ≤ v) (loop : s ≤ v+x+y+z) :
    3*facePrice (max (s-v) 0/3) ≤ facePrice x + facePrice y + facePrice z := by
  let t := max (s-v) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hu : t ≤ x+y+z := max_le (by linarith) (by linarith)
  have htπ : t ≤ π := max_le (by linarith) pi_pos.le
  obtain ⟨k,hk,h⟩ : ∃ k ∈ Set.Icc (0:ℝ) 1, k*(x+y+z) = t := by
    by_cases h : x+y+z = 0
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    have hp : 0 < x+y+z := lt_of_le_of_ne (ht.trans hu) (Ne.symm h)
    exact ⟨_,⟨div_nonneg ht hp.le,(div_le_one hp).mpr hu⟩,div_mul_cancel₀ _ h⟩
  have h₀ (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 12/5) : facePrice (k*a) ≤ facePrice a :=
    price_mono (mul_nonneg hk.1 ha) (by linarith [pi_gt_d2]) (mul_le_of_le_one_left ha hk.2)
  rw [mul_add,mul_add] at h
  have he := equal_triple (mul_nonneg hk.1 hx) (mul_le_mul_of_nonneg_left hxy hk.1)
    (mul_le_mul_of_nonneg_left hyz hk.1)
    ((mul_le_of_le_one_left (by linarith : 0 ≤ z) hk.2).trans hz) (h.le.trans htπ)
  rw [h] at he
  exact he.trans (add_le_add (add_le_add (h₀ x hx (by linarith))
    (h₀ y (by linarith) (by linarith))) (h₀ z (by linarith) hz))

/-- The two normal marks leave at least 1.29 of the change in
the four tangential marks. Here A, B are the two pair sums. -/
theorem normal_reserve {E A B C D : ℝ} (h : E ≤ A+B+C+D)
    (hc : 2*C ≤ E-129/100) (hd : 2*D ≤ E-129/100) :
    129/100 ≤ A+B := by linarith

/-- Last step on a flat terminal plane. The certificate is evaluated
at the larger angle in each pair of opposite signs. The two chosen
faces have no collinear adjacent private edges. -/
theorem plane_exclusion {E A B C D P Q s t v : ℝ}
    (xs ys zs xt yt zt : ℝ)
    (hs : s ≤ π) (ht : t ≤ π) (hv : 0 ≤ v)
    (hxs : 0 ≤ xs) (hxys : xs ≤ ys) (hyzs : ys ≤ zs) (hzs : zs ≤ 12/5)
    (hxt : 0 ≤ xt) (hxyt : xt ≤ yt) (hyzt : yt ≤ zt) (hzt : zt ≤ 12/5)
    (ls : s ≤ v+xs+ys+zs) (lt : t ≤ v+xt+yt+zt)
    (cost : facePrice v + (facePrice xs + facePrice ys + facePrice zs)
      + (facePrice xt + facePrice yt + facePrice zt) ≤ E)
    (a : A ≤ 2*P) (b : B ≤ 2*Q) (c : C ≤ 12895/10000) (d : D ≤ 12895/10000)
    (grid : 2579/1000+2*P+2*Q < facePrice v+3*facePrice (max (s-v) 0/3)
      +3*facePrice (max (t-v) 0/3)) : A+B+C+D < E := by
  have ps := private_cost hxs hxys hyzs hzs hs hv ls
  have pt := private_cost hxt hxyt hyzt hzt ht hv lt
  linarith only [cost,ps,pt,grid,a,b,c,d]

end Tangential



section Profile

open WilsonCollectiveResponse.ScoreProfile

/-- The ceiling argument applies to every subset of the six marks,
even if the change is a nonlinear joint function of their scores.
The same tilt is used in the trial and in the competing configuration. -/
theorem profile_ceiling {ι : Type*} [Fintype ι] (hc : Fintype.card ι ≤ 6)
    (f : (ι → ℝ) → ℝ) (hf : Controlled f) (Y A : ι → ℝ)
    {z E : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hE : E = z * f Y) (hA : z * f A ≤ 6982/1000)
    (h : ∀ i, Y i - A i ≤ 51/10000) : E < 702/100 := by
  have hn : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hc
  have hr : rise Y A ≤ 6 * (51/10000) := by
    have hu := sum_le_sum (s:=univ) (fun i _ =>
      max_le (h i) (by norm_num : (0:ℝ) ≤ 51/10000))
    rw [sum_const,card_univ,nsmul_eq_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hn (by norm_num))
  have hm := mul_le_mul_of_nonneg_left ((hf Y A).trans (add_le_add_right hr _)) hz.1
  linarith only [hm,hE,hA,hz.2]

/-- At the antipodal trial every profile paying the full stationary
cost must retain more than 0.081554 in units of the coupling. -/
theorem necessary_retention (A : Fin 6 → ℝ) (h : ∀ i, 117719/100000 < A i)
    (f : (Fin 6 → ℝ) → ℝ) (hf : f A ≤ 6981586/1000000) :
    81554/1000000 < (∑ i, A i) - f A := by
  have hu := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => h i)
  norm_num at hu
  linarith only [hu,hf]

/-- The projected comparison can use the whole interval up to unit
tilt. Even its weakest slope bound leaves enough space to rule out
the exceptional edge between the two angular cutoffs. -/
theorem separated_intermediate {E x : ℝ}
    (hx : x ∈ Set.Icc (1/10:ℝ) (212/1000))
    (hcut : 432/100 + 282/100 - 379/42*x^2 ≤ E)
    (hY : E ≤ 6*(12895/10000) - 5*(201/1000)) : False := by
  have hn : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/10).trans hx.1
  linarith only [pow_le_pow_left₀ hn hx.2 2,hcut,hY]

end Profile

end Mettapedia.QuantumTheory.YangMills.WilsonSixFace
