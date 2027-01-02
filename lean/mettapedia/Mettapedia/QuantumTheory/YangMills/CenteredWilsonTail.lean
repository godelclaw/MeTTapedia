import Mettapedia.ProbabilityTheory.QuadraticBootstrap
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonMoments

/-!
# Simultaneously selected large plaquettes under centered integration

Select sites using the generated field itself. Above the extensive
threshold one retains half the source strength with a price of at
most two per site, independently of depth. Extra margins lower this
price. A second estimate isolates the comparison needed only on
the complementary set of small outputs.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β γ : ℝ} {k : ℕ}

omit [∀ i, NeZero (n i)] in
theorem faces_site (V : Field (Box n) SU2) (H : Finset (Box n)) :
    ∑ x ∈ H, faces V {x} 2 = faces V H 2 := by
  unfold faces
  simp only [sum_singleton]
  exact (reorder H (fun i j x => front V x i j ^ 2)).symm

variable (H : Finset (Box n)) (r : List ℝ)

/-- The margin at a site is measured in the exponent. -/
theorem generated_excess (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∀ i, Even (periods n (schedule k r) i))
    (w : Box n → ℝ) :
    (∫ V, Real.exp (∑ x ∈ H, max
      (rate k * γ * faces V {x} 2 - ancestry k r.length - w x) 0)
      ∂generatedLaw β k n r) ≤ ∏ x ∈ H, (Real.exp (-w x) + 1) := by
  refine (FiniteExponentialSources.excess_source (μ := generatedLaw β k n r)
    H (fun x V => rate k * γ * faces V {x} 2) (fun _ => ancestry k r.length) w
    (fun x _ => Continuous.measurable (by unfold faces; fun_prop))
    (fun S _ => integrable_continuous_fun _ (by unfold faces; fun_prop)) ?_).2
  intro S _
  simpa only [← mul_sum, faces_site, sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)] using
    generated_moment S r hk hγ hβ hs he

def largeFaces (u : Box n → ℝ) (V : Field (Box n) SU2) (x : Box n) : ℝ :=
  if u x ≤ faces V {x} 2 then faces V {x} 2 else 0

/-- This pays the full curvature at selected sites, including the
threshold itself. There is no conditioning of the remaining field. -/
theorem generated_large (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∀ i, Even (periods n (schedule k r) i))
    (u : Box n → ℝ) :
    (∫ V, Real.exp (rate k * γ / 2 * ∑ x ∈ H, largeFaces u V x)
      ∂generatedLaw β k n r) ≤
      ∏ x ∈ H, (Real.exp (ancestry k r.length - rate k * γ / 2 * u x) + 1) := by
  let w (x : Box n) := rate k * γ / 2 * u x - ancestry k r.length
  have hh := generated_excess H r hk hγ hβ hs he w
  simp only [w, neg_sub] at hh
  refine le_trans ?_ hh
  have hm : Measurable (fun V : Field (Box n) SU2 =>
      Real.exp (rate k * γ / 2 * ∑ x ∈ H, largeFaces u V x)) := by
    refine (Measurable.const_mul (Finset.measurable_sum _ fun x _ => ?_) _).exp
    have hc : Continuous (fun V : Field (Box n) SU2 => faces V {x} 2) := by
      unfold faces
      fun_prop
    exact hc.measurable.ite (measurableSet_le measurable_const hc.measurable) measurable_const
  let G (V : Field (Box n) SU2) := Real.exp (∑ x ∈ H, max
      (rate k * γ * faces V {x} 2 - ancestry k r.length - w x) 0)
  have hI : Integrable G (generatedLaw β k n r) :=
    integrable_continuous_fun _ (by unfold G faces; fun_prop)
  have ht (V : Field (Box n) SU2) :
      Real.exp (rate k * γ / 2 * ∑ x ∈ H, largeFaces u V x) ≤ G V := by
    unfold G w
    apply Real.exp_le_exp.mpr
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold largeFaces
    split_ifs with h
    · refine le_trans ?_ (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (rate_pos k).le hγ.le)]
    · rw [mul_zero]
      exact le_max_right _ _

  have hl := hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun V => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact ht V)
  exact integral_mono hl hI ht

/-- The factor on the right is independent of depth and of the choice of thresholds.
The lower bound required of the thresholds still costs the full ancestry. -/
theorem generated_large_le (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∀ i, Even (periods n (schedule k r) i))
    (u : Box n → ℝ) (hu : ∀ x ∈ H, 2 * ancestry k r.length ≤ rate k * γ * u x) :
    (∫ V, Real.exp (rate k * γ / 2 * ∑ x ∈ H, largeFaces u V x)
      ∂generatedLaw β k n r) ≤ 2 ^ H.card := by
  refine (generated_large H r hk hγ hβ hs he u).trans ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun x hx => ?_
  have h := Real.exp_le_one_iff.mpr (show ancestry k r.length - rate k * γ / 2 * u x ≤ 0 by
    linarith only [hu x hx])
  linarith only [h]

omit [∀ i, NeZero (n i)] in
private theorem front_sum_le (V : Field (Box n) SU2) (i j : Axis) :
    ∑ x ∈ H, (front V x i j)^2 ≤ faces V H 2 := by
  refine le_trans (single_le_sum (s := univ)
    (f := fun b => ∑ x ∈ H, (front V x i b)^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ j)) ?_
  exact single_le_sum (f := fun a => ∑ b, ∑ x ∈ H, (front V x a b)^2)
    (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))) (mem_univ i)

/-- The comparison variables may live on a history space or a further extension.
Only the marginal of the measured field is prescribed. Both exponential
moments on the right and the small-chord comparison remain inputs. -/
theorem generated_of_comparison (hk : 1 ≤ k) (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∀ i, Even (periods n (schedule k r) i))
    (i j : Axis) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Ω → Field (Box n) SU2} (hV : MeasurePreserving V μ (generatedLaw β k n r))
    (X Z : Box n → Ω → ℝ) {L t δ C ε : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (hδ : 6*L*δ^2 ≤ 1/4) (hC : 0 ≤ C) (hε : L*C*ε ≤ 1/16)
    (ha : 6*L*t^2 ≤ rate k * γ) (hp : 2*ancestry k r.length ≤ rate k * γ * ε^2)
    (he' : 0 ≤ ε)
    (hx : Integrable (fun w => Real.exp (∑ x ∈ H, (X x w)^2)) μ)
    (hz : Integrable (fun w => Real.exp (∑ x ∈ H, (Z x w)^2)) μ)
    (h : ∀ᵐ w ∂μ, ∀ x ∈ H, front (V w) x i j ≤ ε →
      t*front (V w) x i j ≤ δ*(2+X x w+Z x w) + C/t*(X x w)^2) :
    (∫ U, Real.exp (∑ x ∈ H, L*(t*front U x i j)^2) ∂generatedLaw β k n r) ≤
      Real.exp (12*L*δ^2*H.card) * (((∫ w, Real.exp (∑ x ∈ H, (X x w)^2) ∂μ) +
        (∫ w, Real.exp (∑ x ∈ H, (Z x w)^2) ∂μ) + 2^H.card)/3) := by
  have tr (f : Field (Box n) SU2 → ℝ) (hf : Continuous f) :
      (∫ U, f U ∂generatedLaw β k n r) = ∫ w, f (V w) ∂μ := by
    rw [← hV.map_eq]
    exact integral_map hV.measurable.aemeasurable hf.aestronglyMeasurable
  rw [tr (fun U => Real.exp (∑ x ∈ H, L*(t*front U x i j)^2)) (by fun_prop)]
  refine (QuadraticBootstrap.moment H (fun x w => front (V w) x i j) X Z
    hL ht hδ hC hε ha hp he' ?_ (fun _ _ _ => front_nn _ _ _ _) h hx hz ?_ ?_).2
  · intro x _
    exact (show Continuous (fun U : Field (Box n) SU2 => front U x i j) by
      fun_prop).measurable.comp hV.measurable
  · intro S _
    let f := fun U : Field (Box n) SU2 => Real.exp (∑ x ∈ S, rate k * γ * (front U x i j)^2)
    have hc : Continuous f := by unfold f; fun_prop
    exact (hV.integrable_comp hc.aestronglyMeasurable).mpr (integrable_continuous_fun _ hc)
  · intro S _
    rw [← tr (fun U => Real.exp (∑ x ∈ S, rate k * γ * (front U x i j)^2)) (by fun_prop)]
    refine le_trans ?_ (generated_moment S r hk hγ hβ hs he)
    refine integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by unfold faces; fun_prop)) fun U => ?_
    apply Real.exp_le_exp.mpr
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (front_sum_le S U i j) (mul_nonneg (rate_pos k).le hγ.le)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
