import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget

/-!
# Normalizer remainder under the first generated Wilson law

The actual finite-width kernel remainder has a whole-group quadratic bound
in the path-mean defect, including zero means. The full first Wilson marginal's
existing source estimate therefore prices its selected-link absolute mean by
`C / beta`, with constants before volume, link selection and source anchors.
No small-chart conditioning or Gaussian substitution is used.
The marked source is the existing short-path reference. Its index is not
the number of nonlinear integrations. The entropy price is quadratic rather
than exponential in the input source entropy.

This is a value estimate for an explicit interaction in the next normalized
kernel. It does not bound the collar/completed-reference partition ratio,
ordered derivatives, conditional score variance, or later generated laws.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedNormalizerMoments

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
  SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer
  SU2WilsonAveragedNormalizerExtraction SU2WilsonAveragedFiniteEnergy
  SU2WilsonAveragedPaths SU2WilsonAveragedHessian
  WilsonFiniteKernelExtraction WilsonKineticReference WilsonKineticResponse
  WilsonBlockElimination

private lemma correction_linear {s : ℝ} (hs : 0 ≤ s) :
    kernelCorrection s ≤ 18 + 16 * s := by
  have h := kernelCorrection_le_sqrt hs
  have hr : Real.sqrt s ≤ s + 1 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt s - 1), Real.sq_sqrt hs]
  linarith

/-- The quadratic defect bound holds on the whole group, including zero means. -/
theorem radial_global {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |radial s r| ≤ (64 * s + 1024) * (1 - r) ^ 2 := by
  by_cases hh : (1 / 2 : ℝ) ≤ r
  · exact (abs_radial_le hs hh hr1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hd : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hsq : 1 - r ≤ 2 * (1 - r) ^ 2 := by nlinarith only [hh]
  have hR0 := radialRemainder_nonneg hs hr1
  have hR := WilsonKernelGlobalBudget.radialRemainder_le_chord (s := s) hr hr1
  have hK := correction_linear hs
  have hc0 := coefficient_nonneg hs
  have hc8 := coefficient_le hs
  have hunit : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr, hr1]
  have hc : 0 ≤ coefficient s / 2 * (1 - r ^ 2) := mul_nonneg (by positivity) hunit
  have hcu : coefficient s / 2 * (1 - r ^ 2) ≤ 8 * (1 - r) := by
    have h := mul_le_mul_of_nonneg_right hc8 hunit
    nlinarith only [h, sq_nonneg (1-r)]
  have hru : radialRemainder s r ≤ (18 + 16 * s) * (1 - r) :=
    hR.trans (mul_le_mul_of_nonneg_right hK hd)
  have hq := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 26 + 16 * s by positivity)
  unfold radial
  apply abs_le.mpr
  constructor
  · nlinarith only [hR0, hc, hcu, hd, hsq, hq, mul_nonneg hs (sq_nonneg (1-r))]
  · nlinarith only [hru, hc, hd, hsq, hq, mul_nonneg hs (sq_nonneg (1-r))]

/-- No lower bound on the mean radius is needed. -/
theorem remainder_global {s : ℝ} (hs : 0 ≤ s) (q : ℍ) (hq : ‖q‖ ≤ 1) :
    |remainder s q| ≤ (64 * s + 1024) * (1 - ‖q‖) ^ 2 := by
  rw [remainder_eq]
  exact radial_global hs (norm_nonneg _) hq

/-- A fixed local physical curvature neighborhood pays the complete remainder. -/
theorem remainder_local {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    |remainder s (mean U l)| ≤
      (64 * s + 1024) * 65536 * (neighborhoodAction U l) ^ 2 := by
  have h := remainder_global hs (mean U l) (norm_mean_le U l)
  have hd := normDefect_local U l
  have hd0 : 0 ≤ 1 - ‖mean U l‖ := sub_nonneg.mpr (norm_mean_le U l)
  have ha := neighborhoodAction_nonneg U l
  have hsq : (1 - ‖mean U l‖) ^ 2 ≤ (256 * neighborhoodAction U l) ^ 2 := by
    gcongr
  exact h.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))

/-- The existing source slack available for one local physical curvature insertion. -/
def curvatureRate : ℝ := sourceRate * wilsonReserve

lemma curvatureRate_pos : 0 < curvatureRate := mul_pos sourceRate_pos wilsonReserve_pos

private lemma power_le_shifted_exp {x h : ℝ} (hx : 0≤x) (hh : 0≤h) (k : ℕ) :
    x^k≤(2*h)^k+(2^k*(k.factorial:ℝ))*Real.exp (x-h) :=by
  by_cases hsmall : x≤2*h
  · exact (pow_le_pow_left₀ hx hsmall k).trans (le_add_of_nonneg_right (by positivity))
  have hp:=Real.pow_div_factorial_le_exp (x/2) (by positivity) k
  have he : Real.exp (x/2)≤Real.exp (x-h):=Real.exp_le_exp.mpr (by linarith only [hsmall])
  have hfact : (0:ℝ)<(k.factorial:ℝ):=by positivity
  calc
    x^k=2^k*(x/2)^k:=by rw [div_pow];field_simp
    _≤2^k*((k.factorial:ℝ)*Real.exp (x/2)):=
      mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using (div_le_iff₀ hfact).mp hp) (by positivity)
    _=(2^k*(k.factorial:ℝ))*Real.exp (x/2):=by ring
    _≤(2^k*(k.factorial:ℝ))*Real.exp (x-h):=
      mul_le_mul_of_nonneg_left he (by positivity)
    _≤(2*h)^k+(2^k*(k.factorial:ℝ))*Real.exp (x-h):=
      le_add_of_nonneg_left (by positivity)

/-- Every source-marked local curvature power under the actual first generated law.
The factorial and entropy prices are explicit and independent of volume. -/
theorem source_neighborhood_power (k n j : ℕ) {β s : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (l : Link 4 n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ k
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
      (((512 * WilsonGeneratedSourceEntry.entropy)^k+2^k*(k.factorial:ℝ)) / (curvatureRate * β) ^ k) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
  let μ := fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedLaw _ _ (WilsonGeneratedSourceEntry.density_pos n β s)
  let N := meanCurvatureNeighborhood l
  let a := curvatureRate * β
  let h := 256 * WilsonGeneratedSourceEntry.entropy
  have ha : 0 < a := mul_pos curvatureRate_pos hβ
  have hh : 0 ≤ h := by dsimp [h]; positivity [WilsonGeneratedSourceEntry.entropy_pos]
  have hN : Continuous (fun U : Field (doubleIndex n) => neighborhoodAction U l) := by
    unfold neighborhoodAction SU2WilsonBlockIntegration.potential holonomy
    fun_prop
  have hpoint (U : Field (doubleIndex n)) :
      a ^ k * (Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ k) ≤
        ((2*h)^k) * Real.exp (sourceRate * β * energy j T U) +
          ((2^k*(k.factorial:ℝ)) * Real.exp (-h)) * Real.exp ((2 * sourceRate) * β * energy j (N ∪ T) U) := by
    have hb := power_le_shifted_exp (mul_nonneg ha.le (neighborhoodAction_nonneg U l)) hh k
    simp only [mul_pow] at hb
    have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (sourceRate * β * energy j T U)).le
    have he := energy_lower j N U
    have hn : energy j N U ≤ energy j (N ∪ T) U :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => energyTerm_nonneg j U p)
    have ht : energy j T U ≤ energy j (N ∪ T) U :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun p _ _ => energyTerm_nonneg j U p)
    have hl : sourceRate * β * energy j T U + a * neighborhoodAction U l ≤
        (2 * sourceRate) * β * energy j (N ∪ T) U := by
      have hh := mul_le_mul_of_nonneg_left he (mul_pos sourceRate_pos hβ).le
      have hn' := mul_le_mul_of_nonneg_left hn (mul_pos sourceRate_pos hβ).le
      have ht' := mul_le_mul_of_nonneg_left ht (mul_pos sourceRate_pos hβ).le
      change sourceRate * β * (wilsonReserve * neighborhoodAction U l) ≤ _ at hh
      dsimp only [a, curvatureRate]
      nlinarith only [hh, hn', ht']
    have hexp : Real.exp (sourceRate * β * energy j T U) * Real.exp (a * neighborhoodAction U l-h) ≤
        Real.exp (-h) * Real.exp ((2 * sourceRate) * β * energy j (N ∪ T) U) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hl]
    have hscaled := mul_le_mul_of_nonneg_left hexp (by positivity : (0:ℝ)≤2^k*(k.factorial:ℝ))
    simp only [mul_pow]
    nlinarith only [hm,hscaled]
  have hI : Integrable (fun U => Real.exp (sourceRate * β * energy j T U) *
      (neighborhoodAction U l) ^ k) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hG : Integrable (fun U => Real.exp (sourceRate * β * energy j T U)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hE : Integrable (fun U => Real.exp ((2 * sourceRate) * β * energy j (N ∪ T) U)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hGT : Integrable (fun U => Real.exp ((2 * sourceRate) * β * energy j T U)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hsourceG : (∫ U, Real.exp (sourceRate * β * energy j T U) ∂μ) ≤
      Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
    apply (integral_mono hG hGT _).trans (WilsonGeneratedSourceEntry.short_source n j hβ hs T)
    intro U
    apply Real.exp_le_exp.mpr
    have he := mul_nonneg (mul_pos sourceRate_pos hβ).le (energy_nonneg j T U)
    linarith only [he]
  have hi := integral_mono (hI.const_mul (a ^ k))
    ((hG.const_mul ((2*h)^k)).add (hE.const_mul ((2^k*(k.factorial:ℝ)) * Real.exp (-h)))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hG.const_mul ((2*h)^k)) (hE.const_mul ((2^k*(k.factorial:ℝ)) * Real.exp (-h))),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  have hsource := WilsonGeneratedSourceEntry.short_source n j hβ hs (N ∪ T)
  have hcard : ((N ∪ T).card : ℝ) ≤ 256 + (T.card : ℝ) := by
    have hn : (N.card : ℝ) ≤ 256 := by exact_mod_cast card_meanCurvatureNeighborhood_le l
    have hu : ((N ∪ T).card : ℝ) ≤ N.card + T.card := by exact_mod_cast card_union_le N T
    linarith
  have hs' : Real.exp (WilsonGeneratedSourceEntry.entropy * ((N ∪ T).card : ℝ)) ≤
      Real.exp (WilsonGeneratedSourceEntry.entropy * (256 + (T.card : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard WilsonGeneratedSourceEntry.entropy_pos.le)
  have hfinal : a ^ k * (∫ U, Real.exp (sourceRate * β * energy j T U) *
      (neighborhoodAction U l) ^ k ∂μ) ≤
        ((2*h)^k+2^k*(k.factorial:ℝ)) * Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
    calc
      _ ≤ _ := hi
      _ ≤ ((2*h)^k) * Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) +
          ((2^k*(k.factorial:ℝ)) * Real.exp (-h)) * Real.exp (WilsonGeneratedSourceEntry.entropy * (256 + (T.card : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hsourceG (by positivity))
          (mul_le_mul_of_nonneg_left (hsource.trans hs') (by positivity))
      _ = _ := by
        rw [mul_assoc (2^k*(k.factorial:ℝ)), ← Real.exp_add]
        have he : -h + WilsonGeneratedSourceEntry.entropy * (256 + (T.card : ℝ)) =
            WilsonGeneratedSourceEntry.entropy * (T.card : ℝ) := by dsimp [h]; ring
        rw [he]
        ring
  have hres : (∫ U, Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ k ∂μ) ≤
      (((2*h)^k+2^k*(k.factorial:ℝ)) * Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ))) / a ^ k :=
    (le_div_iff₀ (pow_pos ha k)).mpr (by simpa only [mul_comm] using hfinal)
  convert hres using 1
  ring


private lemma neighborhood_square_source (n j : ℕ) {β s : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (l : Link 4 n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ 2
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
      ((4 * (256 * WilsonGeneratedSourceEntry.entropy) ^ 2 + 8) / (curvatureRate * β) ^ 2) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
  convert source_neighborhood_power 2 n j hβ hs l T using 1
  norm_num
  ring

/-- A reusable source-marked local curvature moment under the full first
generated law. The reference index is independent of integration depth. -/
theorem source_neighborhood_square (n j : ℕ) {β s : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (l : Link 4 n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ 2
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
      ((4 * (256 * WilsonGeneratedSourceEntry.entropy) ^ 2 + 8) / (curvatureRate * β) ^ 2) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) :=
  neighborhood_square_source n j hβ hs l T

/-- Explicit volume-independent price; the existing source calibration is unchanged. -/
def remainderPrice : ℝ :=
  1536 * 256 ^ 2 * (4 * (256 * WilsonGeneratedSourceEntry.entropy) ^ 2 + 8) / curvatureRate ^ 2

lemma remainderPrice_pos : 0 < remainderPrice := by
  unfold remainderPrice
  positivity [curvatureRate_pos]

/-- A source-marked, unconditioned estimate for the next kernel's local interaction. -/
theorem source_link_remainder {β s u : ℝ} (hβ : 1 ≤ β) (hs : 4 * β ≤ s)
    (hu : 0 ≤ u) (huβ : u ≤ 8 * β) (n j : ℕ) (l : Link 4 n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate * β * energy j T U) * |remainder u (mean U l)|
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
      (remainderPrice / β) * Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
  have hβp : 0 < β := by linarith only [hβ]
  let μ := fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedLaw _ _ (WilsonGeneratedSourceEntry.density_pos n β s)
  have hR : Continuous (fun U : Field (doubleIndex n) => |remainder u (mean U l)|) :=
    ((contDiff_remainder u 0).continuous.comp (continuous_mean l)).abs
  have hN : Continuous (fun U : Field (doubleIndex n) => neighborhoodAction U l) := by
    unfold neighborhoodAction SU2WilsonBlockIntegration.potential holonomy
    fun_prop
  have hI : Integrable (fun U => Real.exp (sourceRate * β * energy j T U) *
      |remainder u (mean U l)|) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hJ : Integrable (fun U => Real.exp (sourceRate * β * energy j T U) *
      (neighborhoodAction U l) ^ 2) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hpoint (U : Field (doubleIndex n)) :
      Real.exp (sourceRate * β * energy j T U) * |remainder u (mean U l)| ≤
        ((64 * u + 1024) * 65536) *
          (Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ 2) := by
    calc
      _ ≤ Real.exp (sourceRate * β * energy j T U) *
          ((64 * u + 1024) * 65536 * (neighborhoodAction U l) ^ 2) :=
        mul_le_mul_of_nonneg_left (remainder_local hu U l) (Real.exp_pos _).le
      _ = _ := by ring
  have hi := integral_mono hI (hJ.const_mul ((64 * u + 1024) * 65536)) hpoint
  rw [integral_const_mul] at hi
  have hm := neighborhood_square_source n j hβp hs l T
  have hc : 64 * u + 1024 ≤ 1536 * β := by linarith only [huβ, hβ]
  calc
    _ ≤ ((64 * u + 1024) * 65536) *
        (∫ U, Real.exp (sourceRate * β * energy j T U) * (neighborhoodAction U l) ^ 2 ∂μ) := hi
    _ ≤ ((64 * u + 1024) * 65536) * (((4 * (256 * WilsonGeneratedSourceEntry.entropy) ^ 2 + 8) / (curvatureRate * β) ^ 2) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ (1536 * β * 65536) * (((4 * (256 * WilsonGeneratedSourceEntry.entropy) ^ 2 + 8) / (curvatureRate * β) ^ 2) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ))) := by
      gcongr
    _ = _ := by
      unfold remainderPrice
      field_simp [ne_of_gt curvatureRate_pos, hβp.ne']
      ring

/-- Selected links keep their own interaction values; no independence is assumed. -/
def selectedRemainder {n : ℕ} (u : ℝ) (L : Finset (Link 4 n))
    (U : Field (doubleIndex n)) : ℝ := ∑ l ∈ L, |remainder u (mean U l)|

@[fun_prop] lemma continuous_selectedRemainder {n : ℕ} (u : ℝ) (L : Finset (Link 4 n)) :
    Continuous (selectedRemainder u L) :=
  continuous_finsetSum _ (fun l _ => ((contDiff_remainder u 0).continuous.comp (continuous_mean l)).abs)

/-- Constants precede volume, selected kernel links and all source anchors.
The reference index `j` does not count nonlinear integrations. -/
theorem source_selected_remainder {β s u : ℝ} (hβ : 1 ≤ β) (hs : 4 * β ≤ s)
    (hu : 0 ≤ u) (huβ : u ≤ 8 * β) (n j : ℕ) (L : Finset (Link 4 n))
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate * β * energy j T U) * selectedRemainder u L U
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
      (remainderPrice / β) * (L.card : ℝ) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
  let μ := fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedLaw _ _ (WilsonGeneratedSourceEntry.density_pos n β s)
  have hI (l : Link 4 n) : Integrable
      (fun U => Real.exp (sourceRate * β * energy j T U) * |remainder u (mean U l)|) μ := by
    have hR : Continuous (fun U : Field (doubleIndex n) => |remainder u (mean U l)|) :=
      ((contDiff_remainder u 0).continuous.comp (continuous_mean l)).abs
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  unfold selectedRemainder
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum L (fun l _ => hI l)]
  calc
    _ ≤ ∑ l ∈ L, (remainderPrice / β) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) :=
      sum_le_sum (fun l _ => source_link_remainder hβ hs hu huβ n j l T)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- The same bound under the actual next joint law, with both normalized
kernels retained. It averages retained backgrounds rather than taking a supremum. -/
theorem source_next_joint_remainder {β s u : ℝ} (hβ : 1 ≤ β) (hs : 4 * β ≤ s)
    (hu : 0 ≤ u) (huβ : u ≤ 8 * β) (n j : ℕ) (L : Finset (Link 4 n))
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ x, Real.exp (sourceRate * β * energy j T x.2) * selectedRemainder u L x.2
      ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s)) ≤
      (remainderPrice / β) * (L.card : ℝ) *
        Real.exp (WilsonGeneratedSourceEntry.entropy * (T.card : ℝ)) := by
  let F : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => Real.exp (sourceRate * β * energy j T U) * selectedRemainder u L U, by fun_prop⟩
  have he := integral_joint_fine n u (WilsonGeneratedSourceEntry.density n β s)
    (WilsonGeneratedSourceEntry.density_pos n β s) F
  change (∫ x, F x.2 ∂jointLaw n u (WilsonGeneratedSourceEntry.density n β s)) ≤ _
  rw [he]
  exact source_selected_remainder hβ hs hu huβ n j L T

/-- An unconditioned nonlinear mean cost, uniform in the spatial volume.
It concerns the first generated law, not an arbitrary nonlinear depth. -/
theorem mean_selected_remainder {β s u : ℝ} (hβ : 1 ≤ β) (hs : 4 * β ≤ s)
    (hu : 0 ≤ u) (huβ : u ≤ 8 * β) (n : ℕ) (L : Finset (Link 4 n)) :
    0 ≤ (∫ U, selectedRemainder u L U
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ∧
    (∫ U, selectedRemainder u L U
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) ≤
        (remainderPrice / β) * (L.card : ℝ) := by
  refine ⟨integral_nonneg (fun U => sum_nonneg (fun l _ => abs_nonneg _)), ?_⟩
  simpa only [energy, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul,
    Finset.card_empty, Nat.cast_zero, mul_one] using
    source_selected_remainder hβ hs hu huβ n 0 L ∅

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedNormalizerMoments
