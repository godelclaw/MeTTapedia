import Mettapedia.QuantumTheory.YangMills.WilsonSymmetricVariation
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonRegion

/-!
# Peak to mass comparison in a Wilson region

The bound depends on the number of integrated links and a single
precision. At entry use opposite Wilson variations. At every later
step the conditional density is a mixture of products of normalized
link densities. An interior comparison may use a different improving
field at every point.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal (laplace laplace_pos)
open SU2WilsonAveragedClassical
open SU2WilsonAveragedKernel
open WilsonPinnedIntegral (pin pinMap)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {s β : ℝ} {k : ℕ}

theorem peak_eq (s : ℝ) : Real.log (rho s (1:ℍ) 1) = kernelCorrection s := by
  rw [rho,Real.log_div (weight_pos ..).ne' (Z_pos ..).ne']
  simp [weight,pairing_one,kernelCorrection]

theorem peak_bound (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    rho s q v ≤ Real.exp (kernelCorrection s) := by
  have he := relativeKernelCost_ge hs hq v
  have hh := mul_nonneg hs (sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2)
  rw [relativeKernelCost,peak_eq] at he
  exact (Real.log_le_iff_le_exp (rho_pos s q v)).mp (by linarith)

/-- The coefficient of the logarithm is half the real dimension of
one link. The comparison also covers precisions below one. -/
theorem logarithmic (hs : 0 ≤ s) :
    kernelCorrection s ≤ 2 + 3/2 * Real.log (1+s) := by
  have hp : 0 < 1+s := by positivity
  have hr := SU2WilsonForwardNoise.one_link (s := s)
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+s)) hs (1:ℍ) 1
  have hz : SU2WilsonForwardNoise.square 1 1 = 0 := by
    simp [SU2WilsonForwardNoise.square,pairing_one]
  rw [hz,mul_zero,add_zero,Real.log_inv,peak_eq,peak_eq] at hr
  have ht := Real.log_le_log (Real.exp_pos _) (laplace_lower ((1+s)⁻¹*s) (by positivity))
  rw [Real.log_exp,← neg_le_neg_iff,← kernelCorrection_eq_neg_log_laplace] at ht
  have hu : (1+s)⁻¹*s ≤ 1 := by rw [inv_mul_le_iff₀ hp]; linarith
  linarith

theorem preserving_inv (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    MeasurePreserving Inv.inv (volume : Measure (Config n)) volume := by
  let h : V14HypercubicFDCensus.Hypercubic4 := ⟨Equiv.refl _,fun _ => true⟩
  have he : pull h (0 : Axis → Box n) id (E := SU2) = Inv.inv := by
    funext V l
    simp [pull,h,letter,CenteredWords.read]
  rw [← he]
  exact preserving_pull h 0 (Equiv.refl _)

theorem mass_translate (P : Set (Box n)) (W : C(Config n,ℝ)) (U : Config n) :
    (∫ X : Config n, W (pin (kept P) 1 X * U)) = mass P W U := by
  have he (X : Config n) : pin (kept P) 1 X * U = pin (kept P) U (X*U) := by
    funext l
    by_cases h : l ∈ kept P <;> simp [pin,-mem_kept,h]
  have hm : MeasurePreserving (fun X : Config n => X*U) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun l => measurePreserving_mul_right volume (U l))
  have hc : Continuous (pin (kept P) U : Config n → Config n) :=
    (pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  simp_rw [he]
  rw [mass_apply]
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Config n)))
    hm.measurable (W.continuous.comp hc).stronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

theorem laplace_links (P : Set (Box n)) (s : ℝ) :
    (∫ X : Config n, Real.exp (-s * ∑ l, potential (pin (kept P) 1 X l))) =
      Real.exp (-(#((kept P)ᶜ) * kernelCorrection s)) := by
  let f (l : Box n × Axis) (u : SU2) :=
    Real.exp (-s * potential (if l ∈ kept P then 1 else u))
  have hz : potential (1:SU2) = 0 := by
    have hh := SU2WilsonCoordinates.norm_quaternion_sub_one_sq (1:SU2)
    simp at hh
    linarith
  have he (l) : (∫ x, f l x) = if l ∈ (kept P)ᶜ then laplace s else 1 := by
    by_cases h : l ∈ kept P <;> simp [f,-mem_kept,h,hz,laplace]
  simp_rw [mul_sum,Real.exp_sum]
  change (∫ X : Config n, ∏ l, f l (X l)) = _
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
  simp_rw [he]
  rw [← prod_filter, show univ.filter (fun l => l ∈ (kept P)ᶜ) = (kept P)ᶜ by ext; simp,
    prod_const, kernelCorrection_eq_neg_log_laplace, mul_neg,neg_neg,
    Real.exp_nat_mul, Real.exp_log (laplace_pos s)]

theorem wilson_peak (hβ : 0 ≤ β) (P : Set (Box n)) (U : Config n) :
    wilson (unit n) β U ≤ Real.exp (#((kept P)ᶜ) * kernelCorrection (24*β)) *
      mass P (wilson (unit n) β) U := by
  let W := wilson (unit n) β
  let V : Config n → Config n := pin (kept P) 1
  let f (X : Config n) := W (V X * U)
  have hc : Continuous V :=
    (pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f := W.continuous.comp (hc.mul continuous_const)
  have hi : Continuous (fun X => f X⁻¹) := hf.comp continuous_inv
  have he : (∫ X : Config n, f X⁻¹) = ∫ X, f X := by
    have hm := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Config n)))
      (preserving_inv n).measurable hf.stronglyMeasurable
    rw [(preserving_inv n).map_eq] at hm
    exact hm.symm
  have hp (X : Config n) : (V X)⁻¹ = V X⁻¹ := by
    funext l
    by_cases h : l ∈ kept P <;> simp [V,pin,-mem_kept,h]
  let g (X : Config n) := 2 * (W U * Real.exp (-(24*β) * ∑ l, potential (V X l)))
  have hg : Continuous g := by unfold g; fun_prop
  have h : (∫ X, g X) ≤ ∫ X, f X + f X⁻¹ := by
    refine integral_mono (integrable_continuous_fun _ hg)
      (integrable_continuous_fun _ (hf.add hi)) (fun X => ?_)
    have hh := opposite_wilson (unit n) hβ (V X) U
    rw [hp] at hh
    exact hh
  rw [integral_add (integrable_continuous_fun _ hf)
    (integrable_continuous_fun _ hi), he, show (∫ X, f X) = mass P W U from
      mass_translate P W U] at h
  unfold g V at h
  rw [integral_const_mul, integral_const_mul, laplace_links,
    Real.exp_neg, ← div_eq_mul_inv] at h
  rw [mul_comm, ← div_le_iff₀ (Real.exp_pos _)]
  change W U / _ ≤ mass P W U
  linarith only [h]

theorem output_peak (k : ℕ) (hs : 0 ≤ s) (P : Set (Box n))
    {W : C(Config (dilate k n), ℝ)} (hw : ∀ U, 0 ≤ W U) (v : Config n) :
    (rectangle k n).output s W v ≤ Real.exp (#((kept P)ᶜ) * kernelCorrection s) *
      mass P ((rectangle k n).output s W) v := by
  let f (U : Config (dilate k n)) (l : Box n × Axis) :=
    rho s ((rectangle k n).center U l) (v l)
  have he (U) : ∏ l, f U l ≤ Real.exp (#((kept P)ᶜ) * kernelCorrection s) *
      ∏ l ∈ kept P, f U l := by
    rw [← prod_mul_prod_compl (kept P),mul_comm (Real.exp _),Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (rho_pos ..).le)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => (rho_pos ..).le)
      (fun _ _ => peak_bound hs (norm_mean_le ..) _)
  rw [← update_one,mass_update _ W (O := ∅) (fun _ _ _ _ _ _ => rfl),update_apply,
    ← integral_const_mul]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro U
  simp only [ContinuousMap.one_apply,mul_one]
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (he U) (hw U)

def precision (β : ℝ) : Schedule → ℝ
  | [] => 24*β
  | (_,s) :: _ => s

theorem evolved_peak (r : Schedule) (h : 0 ≤ precision β r) (P : Set (Box n)) (v : Config n) :
    evolve β n r v ≤ Real.exp (#((kept P)ᶜ) * kernelCorrection (precision β r)) *
      mass P (evolve β n r) v := by
  cases r with
  | nil => exact wilson_peak (by change 0 ≤ 24*β at h; linarith) _ _
  | cons a r =>
    rcases a with ⟨k,s⟩
    exact output_peak k h _ (fun U => (evolve_pos β (dilate k n) r U).le) v

def best (P : Set (Box n)) (W : C(Config n,ℝ)) : C(Config n,ℝ) :=
  ⟨fun v => ‖(W.comp (pinMap (kept P))).curry v‖,
    (W.comp (pinMap (kept P))).curry.continuous.norm⟩

theorem best_lower (P : Set (Box n)) (W : C(Config n,ℝ)) {v U : Config n}
    (hu : Agree P U v) : W U ≤ best P W v := by
  have he : pin (kept P) v U = U := by
    funext l
    by_cases h : touches P l
    · simp [pin,h]
    · simp [pin,h,hu _ h]
  refine le_trans (le_abs_self _) ?_
  have hi := ((W.comp (pinMap (kept P))).curry v).norm_coe_le_norm U
  change ‖W (pin (kept P) v U)‖ ≤ _ at hi
  rwa [he, Real.norm_eq_abs] at hi

theorem best_le (P : Set (Box n)) {W : C(Config n,ℝ)} (hw : ∀ U, 0 ≤ W U)
    (v : Config n) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ U, Agree P U v → W U ≤ c) :
    best P W v ≤ c := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro U
  change ‖W (pin (kept P) v U)‖ ≤ c
  rw [Real.norm_eq_abs,abs_of_nonneg (hw _)]
  exact hu _ (pin_agree _ _ _)

theorem mass_local (P : Set (Box n)) (W : C(Config n,ℝ)) {v U : Config n}
    (hu : Agree P U v) : mass P W U = mass P W v :=
  WilsonPinnedIntegral.average_local volume (kept P) W _ _ (fun _ hl => hu _ (mem_kept.mp hl))

theorem best_local (P : Set (Box n)) (W : C(Config n,ℝ)) {v U : Config n}
    (hu : Agree P U v) : best P W U = best P W v := by
  have he : (W.comp (pinMap (kept P))).curry U = (W.comp (pinMap (kept P))).curry v := by
    ext1 x
    apply congrArg W
    change pin (kept P) U x = pin (kept P) v x
    funext i
    by_cases h : touches P i
    · simp [pin,h]
    · simp [pin,h,hu _ h]
  exact congrArg norm he

theorem mass_best (P : Set (Box n)) (W : C(Config n,ℝ)) (v : Config n) :
    mass P (best P W) v = best P W v := by
  rw [mass_apply]
  simp_rw [fun V => best_local P W (pin_agree P v V)]
  simp

def price (R : ℕ) (s : ℝ) := size R * (2 + 3/2 * Real.log (1+s))

theorem region_peak (r : Schedule) (h : 0 ≤ precision β r) (R : ℕ) (z : Box n)
    (U : Config n) :
    best (region R z) (evolve β n r) U ≤ Real.exp (price R (precision β r)) *
      mass (region R z) (evolve β n r) U := by
  have hp := mass_pos (evolve_pos β n r) (region R z) U
  apply best_le _ (fun V => (evolve_pos β n r V).le) _ (mul_pos (Real.exp_pos _) hp).le
  intro V hv
  refine (evolved_peak r h (region R z) V).trans ?_
  rw [mass_local _ _ hv]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hp.le
  exact mul_le_mul (by exact_mod_cast internal_size R z)
    (logarithmic h) (kernelCorrection_nonneg h) (by positivity)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
