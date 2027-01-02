import Mettapedia.QuantumTheory.YangMills.WilsonThermalScore
import Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonVariation

/-!
# A simultaneous envelope for rotations of Wilson output fields

Reduce the concentration of the last normalized Haar kernel by
a prescribed fraction at each link. A single ratio of densities
then controls log increments in both directions for every movement
in the resulting ellipsoid. The incoming positive weight can itself
be generated. Its partition function cancels exactly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Real
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonThermalScore

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonForwardNoise (square square_nonneg)
open WilsonKernelTransport
open SU2CenteredBlock.Wall (log_pair)

private lemma chord_pair {q : ℍ} (hq : ‖q‖ ≤ 1) (v w : SU2) {a l : ℝ} (ha : 0 < a)
    (hu : a ≤ 1) (hl : 0 ≤ l) (hd : ‖quaternion w - quaternion v‖^2 ≤ (1-a)*l) :
    |pairing w q - pairing v q| ≤ (1-a)/2 * square q v + l := by
  let d := quaternion w - quaternion v
  let r := ‖q‖ • quaternion v - q
  have hr : ‖r‖^2 ≤ square q v := by
    rw [show ‖r‖^2 = _ from SU2WilsonForwardNoise.chord q v]
    exact mul_le_of_le_one_left (square_nonneg ..) hq
  have hu' := sub_nonneg.mpr hu
  have hy : 2 * |⟪d,r⟫| ≤ l + (1-a) * square q v := by
    have h : ‖d‖^2 * ‖r‖^2 ≤ (1-a)*l * square q v :=
      mul_le_mul hd hr (sq_nonneg _) (mul_nonneg hu' hl)
    have h' : (2 * (‖d‖ * ‖r‖))^2 ≤ (l + (1-a)*square q v)^2 := by
      nlinarith only [h, sq_nonneg (l - (1-a)*square q v)]
    have hp := square_nonneg q v
    have hb := (sq_le_sq₀ (by positivity) (by positivity)).mp h'
    linarith only [hb, abs_real_inner_le_norm d r]
  have hx : pairing w q - pairing v q = -⟪d,r⟫ - ‖d‖^2/2 * ‖q‖ := by
    unfold r d pairing
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_quaternion, norm_quaternion]
    ring
  have ht : ‖d‖^2 ≤ l := hd.trans (mul_le_of_le_one_left hl (by linarith))
  have hz : ‖d‖^2 * ‖q‖ ≤ l := (mul_le_of_le_one_right (sq_nonneg _) hq).trans ht
  rw [hx, abs_le]
  constructor <;> linarith [le_abs_self ⟪d,r⟫, neg_le_abs ⟪d,r⟫, mul_nonneg
    (sq_nonneg ‖d‖) (norm_nonneg q)]

/-- The factor on the right uses the same center, even at zero. -/
theorem link_envelope {s a l : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hu : a ≤ 1)
    {q : ℍ} (hq : ‖q‖ ≤ 1) (v w : SU2) (hl : 0 ≤ l)
    (hd : ‖quaternion w - quaternion v‖^2 ≤ (1-a)*l) :
    |log (rho s q w) - log (rho s q v)| ≤
      log (rho (a*s) q v) - log (rho s q v) + s*l - 3/2 * log a := by
  have he : log (rho s q w) - log (rho s q v) = s * (pairing w q - pairing v q) := by
    unfold rho
    rw [log_div (weight_pos ..).ne' (Z_pos ..).ne', log_div (weight_pos ..).ne' (Z_pos ..).ne']
    simp only [weight, ContinuousMap.coe_mk, log_exp]
    ring
  rw [he, abs_mul, abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left (chord_pair hq v w ha hu hl hd) hs).trans
  linarith only [SU2WilsonForwardNoise.one_link ha hu hs q v]

namespace Centers

variable {ι X : Type} [Fintype ι] [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)]
    {K : Kernel (X := X) (volume : Measure (ι → SU2))} {s : ℝ} (M : Centers K s)

omit [CompactSpace X] [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)] in
/-- Reduce the concentration separately at each output link. -/
def rescale (a : ι → ℝ) : Kernel (X := X) (volume : Measure (ι → SU2)) where
  density := ⟨fun p => ∏ i, rho (a i*s) (M.center p.2 i) (p.1 i), by
    apply continuous_finsetProd
    intro i _
    have hp : Continuous (fun p : (ι → SU2) × X => ((a i*s,M.center p.2 i),p.1 i)) :=
      (continuous_const.prodMk ((M.cont i).comp continuous_snd)).prodMk
        ((continuous_apply i).comp continuous_fst)
    have h := continuous_rho.comp hp
    exact h⟩
  positive _ := prod_pos fun _ _ => rho_pos ..
  normalized U := by
    change (∫ V : ι → SU2, ∏ i, rho (a i*s) (M.center U i) (V i)) = 1
    rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ : ι => (volume : Measure SU2))]
    simp only [integral_rho, prod_const_one]

omit [CompactSpace X] [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)] in
theorem density_envelope (hs : 0 ≤ s) (a l : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (hl : ∀ i, 0 ≤ l i) (V R : ι → SU2)
    (hd : ∀ i, ‖quaternion (R i) - quaternion (V i)‖^2 ≤ (1-a i)*l i) (U : X) :
    |log (K.density (R,U)) - log (K.density (V,U))| ≤
      log ((M.rescale a).density (V,U)) - log (K.density (V,U)) +
        s * (∑ i, l i) - 3/2 * ∑ i, log (a i) := by
  rw [M.formula, M.formula]
  simp only [rescale, ContinuousMap.coe_mk, log_prod fun _ _ => (rho_pos ..).ne',
    ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    link_envelope hs (ha i) (hu i) (M.bound U i) (V i) (R i) (hl i) (hd i))

variable (W : C(X,ℝ)) (hW : ∀ U, 0 < W U)

include hW in
/-- The right side is simultaneous in the displaced field. Its only
field dependence is the likelihood ratio at the original field. -/
theorem generated_envelope (hs : 0 ≤ s) (a l : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (hl : ∀ i, 0 ≤ l i) (V R : ι → SU2)
    (hd : ∀ i, ‖quaternion (R i) - quaternion (V i)‖^2 ≤ (1-a i)*l i) :
    |log (generated volume volume K W R) - log (generated volume volume K W V)| ≤
      log (generated volume volume (M.rescale a) W V) - log (generated volume volume K W V) +
        s * (∑ i, l i) - 3/2 * ∑ i, log (a i) := by
  let F := (joint volume K W).curry V
  let G := (joint volume K W).curry R
  let H := (joint volume (M.rescale a) W).curry V
  have hf : ∀ U, 0 < F U := fun U => joint_pos volume K W hW (V,U)
  have hg : ∀ U, 0 < G U := fun U => joint_pos volume K W hW (R,U)
  have hh : ∀ U, 0 < H U := fun U => joint_pos volume _ W hW (V,U)
  have aux (U : X) : |log (G U) - log (F U)| ≤ log (H U) - log (F U) +
      s * (∑ i, l i) - 3/2 * ∑ i, log (a i) := by
    change |log (W U * K.density (R,U)) - log (W U * K.density (V,U))| ≤
      log (W U * (M.rescale a).density (V,U)) - log (W U * K.density (V,U)) + _ - _
    simp only [log_mul (hW U).ne' (K.positive _).ne',
      log_mul (hW U).ne' ((M.rescale a).positive _).ne', add_sub_add_left_eq_sub]
    exact M.density_envelope hs a l ha hu hl V R hd U
  let c := s * (∑ i, l i) - 3/2 * ∑ i, log (a i)
  have left := log_pair F G H hf hg hh (c := c) fun U => by
    dsimp [c]
    linarith only [(abs_le.mp (aux U)).1]
  have right := log_pair G G H hg hg hh (c := c) fun U => by
    dsimp [c]
    linarith only [(abs_le.mp (aux U)).2]
  change |log (∫ U, G U) - log (∫ U, F U)| ≤ log (∫ U, H U) - log (∫ U, F U) + _ - _
  dsimp only [c] at left right
  rw [abs_le]
  constructor <;> linarith only [left, right]

/-- A common random allowance for all output movements. -/
def allowance (a : ι → ℝ) (V : ι → SU2) :=
  log (generated volume volume (M.rescale a) W V) - log (generated volume volume K W V)

include hW in
theorem integral_allowance (a : ι → ℝ) :
    (∫ V, generated volume volume K W V * Real.exp (M.allowance W a V)) = ∫ U, W U := by
  have he (V : ι → SU2) :
      generated volume volume K W V * Real.exp (M.allowance W a V) =
      generated volume volume (M.rescale a) W V := by
    rw [allowance, exp_sub, exp_log (generated_pos volume volume _ W hW V),
      exp_log (generated_pos volume volume _ W hW V),
      mul_div_cancel₀ _ (generated_pos volume volume _ W hW V).ne']
  simp_rw [he]
  exact partition_generated ..

/-- An arbitrary replacement on the links in the set costs only a
logarithmic loss per link. The precision elsewhere is prescribed. -/
def reduced (s : ℝ) (a : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  open Classical in if i ∈ I then a i / (1+s) else a i

omit [Fintype ι] in
lemma reduced_bounds (hs : 0 ≤ s) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (I : Finset ι) (i : ι) :
    0 < reduced s a I i ∧ reduced s a I i ≤ a i ∧
      (i ∈ I → reduced s a I i * s ≤ 1) := by
  unfold reduced
  split
  · have hb := ha i
    refine ⟨by positivity, div_le_self hb.le (by linarith), fun _ => ?_⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith : 0 < 1+s)).mpr
      (by linarith [mul_le_of_le_one_left hs (hu i)])
  · exact ⟨ha i, le_rfl, fun h => by contradiction⟩

private lemma arbitrary {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hu : b ≤ 1)
    (hbs : b*s ≤ 1) {q : ℍ} (hq : ‖q‖ ≤ 1) (v w : SU2) :
    log (rho s q w) ≤ log (rho (b*s) q v) + 2 - 3/2 * log b := by
  have h := SU2WilsonForwardNoise.one_link hb hu hs q w
  have hdiff : log (rho (b*s) q w) - log (rho (b*s) q v) =
      b*s * (pairing w q - pairing v q) := by
    unfold rho
    rw [log_div (weight_pos ..).ne' (Z_pos ..).ne', log_div (weight_pos ..).ne' (Z_pos ..).ne']
    simp only [weight, ContinuousMap.coe_mk, log_exp]
    ring
  have hi : pairing w q - pairing v q ≤ 2 := by
    linarith [(abs_le.mp (abs_pairing_le w q)).2, (abs_le.mp (abs_pairing_le v q)).1]
  linarith only [h, hdiff, hbs, mul_le_mul_of_nonneg_left hi (mul_nonneg hb.le hs),
    mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hs) (by norm_num : (0:ℝ) ≤ 2))
      (square_nonneg q w)]

private lemma reduced_log (hs : 0 ≤ s) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (I : Finset ι) :
    ∑ i, log (reduced s a I i) = (∑ i, log (a i)) - I.card * log (1+s) := by
  classical
  have he (i : ι) : log (reduced s a I i) = log (a i) -
      (if i ∈ I then log (1+s) else 0) := by
    by_cases h : i ∈ I
    · simp [reduced, h, log_div (ha i).ne' (show 1+s ≠ 0 by linarith)]
    · simp [reduced, h]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_filter, show univ.filter (fun i => i ∈ I) = I by ext; simp]
  simp

omit [CompactSpace X] [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)] in
private lemma replace_aux (hs : 0 ≤ s) (a l : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (hl : ∀ i, 0 ≤ l i) (I : Finset ι) (V S : ι → SU2)
    (hd : ∀ i ∉ I, ‖quaternion (S i) - quaternion (V i)‖^2 ≤ (1-a i)*l i) (U : X) :
    log (K.density (S,U)) - log ((M.rescale (reduced s a I)).density (V,U)) ≤
      s * (∑ i, l i) - 3/2 * ∑ i, log (reduced s a I i) + I.card * 2 := by
  classical
  have he : (I.card : ℝ) * 2 = ∑ i : ι, if i ∈ I then (2:ℝ) else 0 := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ I) = I by ext; simp]
    simp
  rw [M.formula, he]
  simp only [rescale, ContinuousMap.coe_mk, log_prod fun _ _ => (rho_pos ..).ne',
    ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨hb,hou,hbs⟩ := reduced_bounds hs a ha hu I i
  by_cases h : i ∈ I
  · simp only [h, ↓reduceIte]
    linarith only [mul_nonneg hs (hl i), arbitrary hs hb (hou.trans (hu i)) (hbs h)
      (M.bound U i) (V i) (S i)]
  · simp only [reduced, h, ↓reduceIte]
    linarith only [(abs_le.mp
      (link_envelope hs (ha i) (hu i) (M.bound U i) (V i) (S i) (hl i) (hd i h))).2]

include hW in
/-- Uniform in both displacements, even if selected from the observed
field. Outside the replacement set both fields must obey the same
quadratic budget. The denominator obeys it everywhere. The random term
has exponential integral given by the incoming partition function. -/
theorem replacement (hs : 0 ≤ s) (a l : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (hl : ∀ i, 0 ≤ l i) (I : Finset ι) (V R S : ι → SU2)
    (hr : ∀ i, ‖quaternion (R i) - quaternion (V i)‖^2 ≤ (1-a i)*l i)
    (ht : ∀ i ∉ I, ‖quaternion (S i) - quaternion (V i)‖^2 ≤ (1-a i)*l i) :
    log (generated volume volume K W S) - log (generated volume volume K W R) ≤
      2 * M.allowance W (reduced s a I) V +
      2 * s * (∑ i, l i) - 3 * (∑ i, log (a i)) + I.card * (2 + 3 * log (1+s)) := by
  let b := reduced s a I
  have hb (i : ι) := reduced_bounds hs a ha hu I i
  have h₁ := M.generated_envelope W hW hs b l (fun i => (hb i).1)
    (fun i => (hb i).2.1.trans (hu i)) hl V R (fun i =>
      (hr i).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hb i).2.1 _) (hl i)))
  let G := (joint volume K W).curry S
  let H := (joint volume (M.rescale b) W).curry V
  have hg : ∀ U, 0 < G U := fun U => joint_pos volume K W hW (S,U)
  have hh : ∀ U, 0 < H U := fun U => joint_pos volume _ W hW (V,U)
  have h₂ := log_pair G G H hg hg hh
    (c := s * (∑ i, l i) - 3/2 * ∑ i, log (b i) + I.card * 2) fun U => by
      have ht' : log (G U) - log (H U) ≤ s * (∑ i, l i) - 3/2 * ∑ i, log (b i) +
          I.card * 2 := by
        change log (W U * K.density (S,U)) - log (W U * (M.rescale b).density (V,U)) ≤ _
        rw [log_mul (hW U).ne' (K.positive _).ne',
          log_mul (hW U).ne' ((M.rescale b).positive _).ne', add_sub_add_left_eq_sub]
        exact M.replace_aux hs a l ha hu hl I V S ht U
      linarith only [ht']
  change 2 * log (generated volume volume K W S) - log (generated volume volume K W S) -
    log (generated volume volume (M.rescale b) W V) ≤ _ at h₂
  unfold allowance
  have he : ∑ i, log (b i) = (∑ i, log (a i)) - I.card * log (1+s) :=
    reduced_log hs a ha I
  rw [he] at h₁ h₂
  change _ ≤ 2 * (log (generated volume volume (M.rescale b) W V) - _) + _ - _ + _
  linarith only [(abs_le.mp h₁).1, h₂]

end Centers
end Mettapedia.QuantumTheory.YangMills.WilsonThermalScore
