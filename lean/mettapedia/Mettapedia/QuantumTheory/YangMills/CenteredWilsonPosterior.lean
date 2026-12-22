import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak

/-!
# Posterior control of regional density ratios

The reciprocal of the conditional density of the internal links is
an observable of mean one at each prescribed exterior. Sum these
observables on the successive projected cubes. Under the actual
posterior the sum has mean exactly the window length on each terminal
exterior. Even with the whole output fixed one pays the terminal
density ratio and just one peak factor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonKernelTransport (projectLinear)
open WilsonPinnedIntegral (pin pinMap)
open SU2WilsonAveragedClassical (kernelCorrection_nonneg)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

theorem mass_add (P : Set (Box n)) (W Y : C(Config n,ℝ)) (v : Config n) :
    mass P (W+Y) v = mass P W v + mass P Y v := by
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [mass_apply,ContinuousMap.add_apply]
  exact integral_add (integrable_continuous_fun _ (W.continuous.comp hc))
    (integrable_continuous_fun _ (Y.continuous.comp hc))

theorem mass_mass (P : Set (Box n)) (W : C(Config n,ℝ)) (v : Config n) :
    mass P (mass P W) v = mass P W v := by
  rw [mass_apply]
  simp_rw [fun V => mass_local P W (pin_agree P v V)]
  simp

theorem mass_output {O : Set (Box (dilate k n))} {P : Set (Box n)}
    (hp : Set.MapsTo (parent k n) O P) {s c : ℝ}
    {W G : C(Config (dilate k n), ℝ)} (h : ∀ U, mass O G U = c * mass O W U)
    (v : Config n) :
    mass P ((rectangle k n).output s G) v = c * mass P ((rectangle k n).output s W) v := by
  have ha : Local O P (1 : C(Pair k n, ℝ)) := fun _ _ _ _ _ _ => rfl
  have he : ∀ U, mass O G U = mass O (c • W) U :=
    fun U => by rw [mass_smul,h]
  rw [← update_one,← update_one,← mass_smul,← update_smul]
  exact le_antisymm (compare hp (fun _ _ => rfl) (fun u => (he u).le) ha
    (fun _ => zero_le_one) v) (compare hp (fun _ _ => rfl) (fun u => (he u).ge)
      ha (fun _ => zero_le_one) v)

theorem weighted_project (s : ℝ) (W G : C(Config (dilate k n),ℝ)) (hw : ∀ U, 0 < W U) :
    let B := rectangle k n
    B.output s W * projectLinear volume volume (B.kernel s) W hw G = B.output s (W*G) := by
  let B := rectangle k n
  ext1 v
  change B.output s W v * ((∫ U, W U * B.density s (v,U) * G U) / B.output s W v) =
    ∫ U, (W U * G U) * B.density s (v,U)
  rw [mul_div_cancel₀ _ (B.output_pos s W hw v).ne']
  exact integral_congr_ae (ae_of_all _ fun U => mul_right_comm _ _ _)

def tip : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : Schedule) →
    Box (periods n r) → Box n
  | _, _, [], z => z
  | n, _, (k,_)::r, z => parent k n (tip (dilate k n) r z)

def reciprocal (P : Set (Box n)) (W : C(Config n,ℝ)) (hw : ∀ U, 0 < W U) :
    C(Config n,ℝ) :=
  ⟨fun U => mass P W U / W U, (mass P W).continuous.div W.continuous (fun U => (hw U).ne')⟩

theorem weighted_reciprocal (P : Set (Box n)) (W : C(Config n,ℝ)) (hw : ∀ U, 0 < W U) :
    W * reciprocal P W hw = mass P W := by
  ext1 U
  exact mul_div_cancel₀ _ (hw U).ne'

/-- The head is the last integration. At each step add the reciprocal
at the input of that step and project with the actual posterior. -/
def response (β : ℝ) (r₀ : Schedule) (R : ℕ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : Schedule) →
    Box (periods n r) → C(Config n,ℝ)
  | _, _, [], _ => 0
  | n, _, (k,s)::r, z =>
    let W := evolve β (dilate k n) (r ++ r₀)
    let hw := evolve_pos β (dilate k n) (r ++ r₀)
    let P := region R (tip (dilate k n) r z)
    projectLinear volume volume ((rectangle k n).kernel s) W hw
      (response β r₀ R (dilate k n) r z + reciprocal P W hw)

variable (β : ℝ) (r₀ : Schedule) (R : ℕ)

theorem weighted_response (s : ℝ) (r : Schedule) (z : Box (periods (dilate k n) r)) :
    let W := evolve β (dilate k n) (r ++ r₀)
    let G := response β r₀ R (dilate k n) r z
    let P := region R (tip (dilate k n) r z)
    evolve β n (((k,s)::r) ++ r₀) * response β r₀ R n ((k,s)::r) z =
      (rectangle k n).output s (W * G + mass P W) := by
  dsimp only
  rw [List.cons_append,evolve]
  have hh := weighted_project (k := k) (n := n) s (evolve β (dilate k n) (r ++ r₀))
    (response β r₀ R (dilate k n) r z +
      reciprocal (region R (tip (dilate k n) r z)) _ (evolve_pos β (dilate k n) (r ++ r₀)))
    (evolve_pos β (dilate k n) (r ++ r₀))
  dsimp only at hh
  rw [mul_add,weighted_reciprocal] at hh
  exact hh

theorem response_mass (r : Schedule) (z : Box (periods n r)) (v : Config n) :
    let P := region R (tip n r z)
    let W := evolve β n (r ++ r₀)
    mass P (W * response β r₀ R n r z) v = r.length * mass P W v := by
  induction r generalizing n with
  | nil =>
    change mass _ (_ * (0 : C(Config n,ℝ))) v = ((0:ℕ) : ℝ) * _
    rw [mul_zero,mass_apply]
    simp
  | cons h r ih =>
    rcases h with ⟨k,s⟩
    dsimp only
    rw [weighted_response β r₀ R (n := n) (k := k) s r z,List.cons_append,evolve]
    refine mass_output (region_map k R (tip (dilate k n) r z)) (fun U => ?_) _
    rw [mass_add,mass_mass,ih z U,List.length_cons,Nat.cast_succ,add_mul,one_mul]

theorem response_nn (r : Schedule) (z : Box (periods n r)) (v : Config n) :
    0 ≤ response β r₀ R n r z v := by
  induction r generalizing n with
  | nil => exact le_rfl
  | cons h r ih =>
    rcases h with ⟨k,s⟩
    apply nonneg_of_mul_nonneg_right _ (evolve_pos β n (((k,s)::r) ++ r₀) v)
    change 0 ≤ (evolve β n (((k,s)::r) ++ r₀) * response β r₀ R n ((k,s)::r) z) v
    rw [weighted_response β r₀ R (n := n) (k := k) s r z, ← update_one]
    exact update_nn _ (fun _ => zero_le_one) (fun U =>
      add_nonneg (mul_nonneg (evolve_pos _ _ _ _).le (ih z _)) (mass_pos (evolve_pos β (dilate k n) (r ++ r₀)) _ _).le) v

/-- Only the last precision is constrained. All preceding schedules
and window lengths are permitted. -/
theorem conditional_sum {s : ℝ} (hs : 0 ≤ s) (r : Schedule)
    (z : Box (periods n ((k,s)::r))) (v : Config n) :
    let P := region R (tip n ((k,s)::r) z)
    let W := evolve β n (((k,s)::r) ++ r₀)
    response β r₀ R n ((k,s)::r) z v ≤
      ((k,s)::r).length * Real.exp (price R s) * (mass P W v / W v) := by
  let W := evolve β n (((k,s)::r) ++ r₀)
  let P := region R (tip n ((k,s)::r) z)
  let Q := region R (tip (dilate k n) r z)
  let Y := evolve β (dilate k n) (r ++ r₀)
  let G := response β r₀ R (dilate k n) r z
  let T := Y * G + mass Q Y
  have hw : 0 < W v := evolve_pos ..
  have ht (U) : 0 ≤ T U :=
    add_nonneg (mul_nonneg (evolve_pos β _ _ U).le (response_nn β r₀ R r z U))
      (mass_pos (evolve_pos β _ _) _ _).le
  have he : W * response β r₀ R n ((k,s)::r) z = (rectangle k n).output s T :=
    weighted_response β r₀ R s r z
  dsimp only
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hw).mpr
  rw [mul_comm _ (W v),mul_comm _ (Real.exp _), mul_assoc (Real.exp _)]
  change (W * response β r₀ R n ((k,s)::r) z) v ≤ _
  rw [← response_mass β r₀ R ((k,s)::r) z v,he]
  refine (output_peak k hs P ht v).trans ?_
  have hp := mass_pos (evolve_pos β n (((k,s)::r) ++ r₀)) P v
  have hn : 0 ≤ mass P ((rectangle k n).output s T) v := by
    rw [← he]
    unfold P W
    rw [response_mass]
    exact mul_nonneg (by positivity) hp.le
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul (by exact_mod_cast internal_size R (tip n ((k,s)::r) z))
      (logarithmic hs) (kernelCorrection_nonneg hs) (by positivity))) hn

/-- The expected sum under the terminal exterior law is exactly
the number of steps. No positivity condition on the precisions
is needed for this identity. -/
theorem exterior_mean (r : Schedule) (z : Box (periods n r)) (v : Config n) :
    let P := region R (tip n r z)
    let W := evolve β n (r ++ r₀)
    mass P (W * response β r₀ R n r z) v / mass P W v = r.length := by
  dsimp only
  rw [response_mass, mul_div_cancel_right₀ _ (mass_pos (evolve_pos β _ _) _ _).ne']

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
