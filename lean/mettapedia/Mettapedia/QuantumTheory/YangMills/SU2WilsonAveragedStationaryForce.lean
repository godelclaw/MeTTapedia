import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPaths

/-!
# Stationary force estimates for averaged Wilson paths

In a connector derivative, its value on the mean path is the negative of
the retained gauge variation. After this term cancels, the connector
load is proportional to the deviation of the individual path from the
mean. The straight load retains the two-link incidence counts.
-/

set_option autoImplicit false

noncomputable section

open Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStationaryForce

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths

/-- The real Euclidean pairing on quaternions. -/
def pair (a b : ℍ) : ℝ := (star a * b).re

/-- The connector differential evaluated at a path value. -/
def endpointVariation (p y z : ℍ) : ℍ := y * p - p * z

private lemma pair_endpoint_add (a p q y z : ℍ) :
    pair a (endpointVariation (p + q) y z) =
      pair a (endpointVariation p y z) + pair a (endpointVariation q y z) := by
  simp [pair, endpointVariation, mul_add, add_mul, mul_sub]
  ring

/-- Evaluating a connector differential on the actual mean gives the
opposite retained variation. The normal projection has zero pairing with
endpoint rotations of that mean. -/
theorem pair_mean_endpoint (m v y z : ℍ) (hy : y.re = 0) (hz : z.re = 0)
    (c : ℝ) :
    pair (c • m - v) (endpointVariation m y z) =
      pair m (endpointVariation v y z) := by
  simp only [pair, endpointVariation, Quaternion.re_mul, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul, hy, hz]
  ring

/-- The noncommutative connector correction involves the centered path,
with the mean retained in the exact cancellation. -/
theorem pair_path_endpoint (m v p y z : ℍ) (hy : y.re = 0) (hz : z.re = 0)
    (c : ℝ) :
    pair (c • m - v) (endpointVariation p y z) -
      pair m (endpointVariation v y z) =
    pair (c • m - v) (endpointVariation (p - m) y z) := by
  have h := pair_endpoint_add (c • m - v) (p - m) m y z
  rwa [sub_add_cancel, pair_mean_endpoint m v y z hy hz c, ← sub_eq_iff_eq_add] at h

private lemma re_le_norm (x : ℍ) : x.re ≤ ‖x‖ := by
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_)
  have h := Quaternion.normSq_eq_norm_mul_self x
  rw [Quaternion.normSq_def'] at h
  rw [sq_abs]
  nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [sum_insert hi, ih]

private lemma normalized_sub_one_le (m : ℍ) (hcap : (31/32 : ℝ) ≤ m.re)
    (hm : ‖m‖ ≤ 1) :
    ‖‖m‖⁻¹ • m - 1‖ ≤ (4/3 : ℝ) * ‖m.im‖ := by
  let q : ℍ := ‖m‖⁻¹ • m
  have hrad : (31/32 : ℝ) ≤ ‖m‖ := hcap.trans (re_le_norm m)
  have hpos : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num) hrad
  have hqnorm : ‖q‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hscale : ‖m‖ • q = m := by
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hqre : (31/32 : ℝ) ≤ q.re := by
    have hp : 0 ≤ q.re := by
      dsimp only [q, Quaternion.re_smul, smul_eq_mul]
      positivity
    have hs : ‖m‖ * q.re = m.re := by
      simpa only [Quaternion.re_smul, smul_eq_mul] using
        congrArg (fun x : ℍ => x.re) hscale
    have ht := mul_le_mul_of_nonneg_right hm hp
    linarith
  have huv : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def', hqnorm, mul_one] at h
    linarith
  have hchord : ‖q - 1‖ ^ 2 = 2 * (1 - q.re) := by
    have h := Quaternion.normSq_eq_norm_mul_self (q - 1)
    simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one, sub_zero] at h
    nlinarith only [h, huv]
  have him : ‖q.im‖ ^ 2 = ((1 + q.re) / 2) * ‖q - 1‖ ^ 2 := by
    have h := Quaternion.normSq_eq_norm_mul_self q.im
    simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
      Quaternion.imJ_im, Quaternion.imK_im] at h
    rw [hchord]
    nlinarith only [h, huv]
  have hmi : ‖m.im‖ ^ 2 = ‖m‖ ^ 2 * ‖q.im‖ ^ 2 := by
    rw [← congrArg Quaternion.im hscale, Quaternion.im_smul, norm_smul,
      Real.norm_of_nonneg hpos.le, mul_pow]
  have hcoeff : (9/16 : ℝ) ≤ ‖m‖ ^ 2 * ((1 + q.re) / 2) := by
    calc
      _ ≤ (31/32 : ℝ) ^ 2 * ((1 + (31/32 : ℝ)) / 2) := by norm_num
      _ ≤ _ := by gcongr
  have hs := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖q - 1‖)
  rw [him, ← mul_assoc] at hmi
  change ‖q - 1‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  nlinarith only [hs, hmi]

/-- The coarse force is the imaginary part of the actual path mean in
the retained frame. In an aligned cap it controls the full radial-unit
residual that occurs in the fine derivative. -/
theorem mean_residual_le_force {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (v : SU2) (l : Link 4 n)
    (hcap : ∀ ε, ‖quaternion (path U l ε) - quaternion v‖ ≤ (1/128 : ℝ)) :
    ‖‖mean U l‖⁻¹ • mean U l - quaternion v‖ ≤
      (4/3 : ℝ) * ‖(mean U l * star (quaternion v)).im‖ := by
  let w := quaternion v
  have hw : ‖w‖ = 1 := norm_quaternion v
  have hwstar : w * star w = 1 := by
    rw [Quaternion.self_mul_star, normSq_quaternion]
    norm_num
  have hpath (ε : MaxwellAveragedBlock.Cell 4) :
      (127/128 : ℝ) ≤ (quaternion (path U l ε) * star w).re := by
    have hn : ‖1 - quaternion (path U l ε) * star w‖ ≤ (1/128 : ℝ) := by
      rw [← hwstar, ← sub_mul, norm_mul, Quaternion.norm_star, hw, mul_one, norm_sub_rev]
      exact hcap ε
    have hr := (re_le_norm _).trans hn
    simp only [Quaternion.re_sub, Quaternion.re_one] at hr
    linarith
  have hmre : (31/32 : ℝ) ≤ (mean U l * star w).re := by
    have h := sum_le_sum (s := (univ : Finset (MaxwellAveragedBlock.Cell 4)))
      (fun ε _ => hpath ε)
    have hcard : Fintype.card (MaxwellAveragedBlock.Cell 4) = 16 := by
      norm_num [MaxwellAveragedBlock.Cell]
    rw [sum_const, card_univ, hcard] at h
    norm_num only [nsmul_eq_mul, Nat.cast_ofNat] at h
    simp only [mean, smul_mul_assoc, Finset.sum_mul, Quaternion.re_smul, re_sum,
      smul_eq_mul]
    linarith
  have hnorm : ‖mean U l * star w‖ = ‖mean U l‖ := by
    rw [norm_mul, Quaternion.norm_star, hw, mul_one]
  have h := normalized_sub_one_le _ hmre (hnorm.trans_le (norm_mean_le U l))
  rw [hnorm, ← hwstar, ← smul_mul_assoc, ← sub_mul, norm_mul, Quaternion.norm_star,
    hw, mul_one] at h
  exact h

open MaxwellAveragedBlock in
/-- The aligned cap bounds the exact centered path, including its two
ordered connectors. -/
theorem path_sub_mean_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (v : SU2) (l : Link 4 n)
    (hcap : ∀ ε, ‖quaternion (path U l ε) - quaternion v‖ ≤ (1/128 : ℝ))
    (ε : Cell 4) : ‖quaternion (path U l ε) - mean U l‖ ≤ (1/64 : ℝ) := by
  have hcard : Fintype.card (Cell 4) = 16 := by norm_num [Cell]
  have hsum : mean U l - quaternion v =
      (1/16 : ℝ) • ∑ a : Cell 4, (quaternion (path U l a) - quaternion v) := by
    rw [sum_sub_distrib, smul_sub, sum_const, card_univ, hcard,
      mean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hm : ‖mean U l - quaternion v‖ ≤ (1/128 : ℝ) := by
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16)]
    calc
      _ ≤ (1/16 : ℝ) * ∑ a : Cell 4, ‖quaternion (path U l a) - quaternion v‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1/16 : ℝ) * ∑ _a : Cell 4, (1/128 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hcap a) (by norm_num)
      _ = _ := by rw [sum_const, card_univ, hcard]; norm_num
  have h := norm_sub_le (quaternion (path U l ε) - quaternion v) (mean U l - quaternion v)
  rw [sub_sub_sub_cancel_right] at h
  linarith [hcap ε]

private lemma pair_sum_endpoints {ι : Type*} [Fintype ι] (m v : ℍ)
    (y z : ι → ℍ) :
    pair m (endpointVariation v (∑ i, y i) (∑ i, z i)) =
      ∑ i, pair m (endpointVariation v (y i) (z i)) := by
  simp only [pair, endpointVariation, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, re_sum]

open MaxwellAveragedBlock in
/-- The endpoint term in the actual ordered-path derivative is the
retained gauge derivative with the same summed site rotation in every
direction. Its cancellation holds for every radial coefficient. -/
theorem sum_connector_eq_centered_add_gauge {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (V : Link 4 n → SU2) (Y : Site 4 n → Cell 4 → ℍ) (c : Link 4 n → ℝ)
    (hY : ∀ x ε, (Y x ε).re = 0) :
    (∑ l, ∑ ε, pair (c l • mean U l - quaternion (V l))
      (endpointVariation (quaternion (path U l ε)) (Y l.1 ε) (Y (l.1 + step l.2) ε))) =
    (∑ l, ∑ ε, pair (c l • mean U l - quaternion (V l))
      (endpointVariation (quaternion (path U l ε) - mean U l) (Y l.1 ε)
        (Y (l.1 + step l.2) ε))) +
    ∑ l, pair (mean U l) (endpointVariation (quaternion (V l)) (∑ ε, Y l.1 ε)
      (∑ ε, Y (l.1 + step l.2) ε)) := by
  simp only [pair_sum_endpoints, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro ε _
  exact sub_eq_iff_eq_add.mp (pair_path_endpoint (mean U l) (quaternion (V l))
    (quaternion (path U l ε)) (Y l.1 ε) (Y (l.1 + step l.2) ε)
    (hY _ _) (hY _ _) (c l))

section FiniteBounds
variable {E L : Type*} [Fintype E] [Fintype L]

private lemma weightedMass_le (W : E → L → ℝ) (f : L → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hW : ∀ e l, 0 ≤ W e l)
    (hrow : ∀ e, ∑ l, W e l ≤ a) (hcol : ∀ l, ∑ e, W e l ≤ b) :
    ∑ e, (∑ l, W e l * f l) ^ 2 ≤ a * b * ∑ l, f l ^ 2 := by
  have h (e : E) : (∑ l, W e l * f l) ^ 2 ≤ a * ∑ l, W e l * f l ^ 2 := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun l _ => hW e l) (fun l _ => mul_nonneg (hW e l) (sq_nonneg _))
      (fun l _ => le_of_eq (by ring : (W e l * f l) ^ 2 = W e l * (W e l * f l ^ 2)))).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow e)
      (sum_nonneg fun l _ => mul_nonneg (hW e l) (sq_nonneg _))
  calc
    _ ≤ ∑ e, a * ∑ l, W e l * f l ^ 2 := sum_le_sum fun e _ => h e
    _ = a * ∑ l, (∑ e, W e l) * f l ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ a * ∑ l, b * f l ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hcol l) (sq_nonneg _)) ha
    _ = _ := by rw [← mul_sum, mul_assoc]

/-- Force contraction from the straight incidences and the centered
connector incidences, after the retained gauge derivative has canceled.
The conclusion uses counting measure on each link set. -/
theorem force_mass_contracts (straight connector : E → L → ℝ) (G : E → ℍ) (F : L → ℍ)
    (hs : ∀ e l, 0 ≤ straight e l) (hc : ∀ e l, 0 ≤ connector e l)
    (hsr : ∀ e, ∑ l, straight e l ≤ (1/8 : ℝ))
    (hsc : ∀ l, ∑ e, straight e l ≤ 2)
    (hcr : ∀ e, ∑ l, connector e l ≤ (1/8 : ℝ))
    (hcc : ∀ l, ∑ e, connector e l ≤ (1/8 : ℝ))
    (hforce : ∀ e, ‖G e‖ ≤ (4/3 : ℝ) *
      ((∑ l, straight e l * ‖F l‖) + ∑ l, connector e l * ‖F l‖)) :
    ∑ e, ‖G e‖ ^ 2 ≤ (25/36 : ℝ) * ∑ l, ‖F l‖ ^ 2 := by
  let a (e : E) := ∑ l, straight e l * ‖F l‖
  let b (e : E) := ∑ l, connector e l * ‖F l‖
  have ha := weightedMass_le straight (fun l => ‖F l‖) (by norm_num) hs hsr hsc
  have hb := weightedMass_le connector (fun l => ‖F l‖) (by norm_num) hc hcr hcc
  change ∑ e, a e ^ 2 ≤ _ at ha
  change ∑ e, b e ^ 2 ≤ _ at hb
  have he (e : E) : ‖G e‖ ^ 2 ≤ (16/9 : ℝ) * ((5/4 : ℝ) * a e ^ 2 + 5 * b e ^ 2) := by
    have h := (sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) (hforce e))).mpr (hforce e)
    change ‖G e‖ ^ 2 ≤ ((4/3 : ℝ) * (a e + b e)) ^ 2 at h
    nlinarith only [h, sq_nonneg (a e / 2 - 2 * b e)]
  have ht := sum_le_sum (fun e (_ : e ∈ (univ : Finset E)) => he e)
  simp only [← mul_sum, sum_add_distrib] at ht
  nlinarith only [ha, hb, ht]

omit [Fintype E] in
/-- The same two row bounds also contract the per-link force envelope. -/
theorem force_pointwise_contracts (straight connector : E → L → ℝ) (G : E → ℍ) (F : L → ℍ)
    (hs : ∀ e l, 0 ≤ straight e l) (hc : ∀ e l, 0 ≤ connector e l)
    (hsr : ∀ e, ∑ l, straight e l ≤ (1/8 : ℝ))
    (hcr : ∀ e, ∑ l, connector e l ≤ (1/8 : ℝ))
    (hforce : ∀ e, ‖G e‖ ≤ (4/3 : ℝ) *
      ((∑ l, straight e l * ‖F l‖) + ∑ l, connector e l * ‖F l‖))
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ l, ‖F l‖ ≤ M) (e : E) :
    ‖G e‖ ≤ M / 3 := by
  have oneRow (W : E → L → ℝ) (hW : ∀ l, 0 ≤ W e l)
      (hr : ∑ l, W e l ≤ (1/8 : ℝ)) : ∑ l, W e l * ‖F l‖ ≤ M / 8 := by
    calc
      _ ≤ ∑ l, W e l * M :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hF l) (hW l)
      _ ≤ _ := by
        rw [← sum_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hr) hM
  linarith only [hforce e, oneRow straight (hs e) (hsr e), oneRow connector (hc e) (hcr e)]

end FiniteBounds

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStationaryForce
