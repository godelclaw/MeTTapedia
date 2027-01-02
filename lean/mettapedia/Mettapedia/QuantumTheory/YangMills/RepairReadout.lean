import Mettapedia.QuantumTheory.YangMills.RepairEvolution
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonKinetic
import Mettapedia.ProbabilityTheory.RandomImage

/-!
# A signed contact formula for the measured kinetic coefficient

At a repaired step the final kernel is evaluated on the changed predictor.
The two-field probability space retains the original Haar field as its
first coordinate. It can put mass on a proper subspace of the second
coordinate, even when the generated density is everywhere positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Evolution

open CenteredConnectors CenteredWords SU2CenteredBlock WilsonKernelTransport
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory.RandomImage

variable (n : Axis → ℕ) [∀ i, NeZero (n i)]

abbrev Sample := Test.Draw n × (Box n → Bool)

def weight (T : Test) (u : Sample n) : C(Config n,ℝ) :=
  ⟨fun U => (Fintype.card (Test.Draw n) : ℝ)⁻¹ * T.prob U u.2,
    continuous_const.mul (T.prob_continuous _)⟩

private lemma weight_apply (T : Test) (u : Sample n) (U : Config n) :
    weight n T u U = (Fintype.card (Test.Draw n) : ℝ)⁻¹ * T.prob U u.2 := rfl

theorem weight_nonneg (T : Test) (u : Sample n) (U : Config n) : 0 ≤ weight n T u U :=
  mul_nonneg (by positivity) (T.prob_nonneg U _)

theorem weight_total (T : Test) (U : Config n) : ∑ u, weight n T u U = 1 := by
  have hc : (Fintype.card (Test.Draw n) : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [weight_apply,← Finset.mul_sum,T.total,mul_one,sum_const,
    card_univ,nsmul_eq_mul,mul_inv_cancel₀ hc]

def paired (T : Test) (m R : ℕ) (u : Sample n) : C(Config n,Config n × Config n) :=
  ⟨fun U => (U,LocalAxes.assemble m R (T.chosen (Test.priority u.1) u.2) u.1.2 U),
    continuous_id.prodMk (LocalAxes.assemble_continuous m R _ _)⟩

def pairLaw : Prediction → Measure (Config n × Config n)
  | .ordinary => (volume : Measure (Config n)).map (fun U => (U,U))
  | .repair T m R _ _ => law volume (weight n T) (paired n T m R)

instance (p : Prediction) : IsProbabilityMeasure (pairLaw n p) := by
  cases p with
  | ordinary =>
    unfold pairLaw
    infer_instance
  | repair T m R hi ha => exact probability volume _ _ (weight_nonneg n T) (weight_total n T)

theorem first_marginal (p : Prediction) (F : C(Config n,ℝ)) :
    ∫ z, F z.1 ∂pairLaw n p = ∫ U, F U := by
  let G : C(Config n × Config n,ℝ) := ⟨_,F.continuous.comp continuous_fst⟩
  change (∫ z, G z ∂pairLaw n p) = _
  cases p with
  | ordinary =>
    rw [pairLaw,integral_map_of_stronglyMeasurable
      (show Measurable (fun x : Config n => (x,x)) from measurable_id.prodMk measurable_id)
      G.continuous.stronglyMeasurable]
    rfl
  | repair T m R hi ha =>
    rw [pairLaw,test _ _ _ (weight_nonneg n T)]
    apply integral_congr_ae
    filter_upwards with U
    change (∑ u, weight n T u U * F U) = _
    rw [← sum_mul,weight_total,one_mul]

/-- The probability in the integral is independent of the retained field.
Only the final link likelihood changes when the probe angles change. -/
theorem transition_test (a : Layer) (W : C(Config (dilate a.k n),ℝ)) (V : Config n) :
    generated volume volume (transition n a) W V =
      ∫ z, W z.1 * (SU2CenteredBlock.rectangle a.k n).density a.s (V,z.2)
        ∂pairLaw (dilate a.k n) a.prediction := by
  rcases a with ⟨k,s,p⟩
  let G : C(Config (dilate k n) × Config (dilate k n),ℝ) :=
    ⟨fun z => W z.1 * (SU2CenteredBlock.rectangle k n).density s (V,z.2),
      (W.continuous.comp continuous_fst).mul
        (((SU2CenteredBlock.rectangle k n).density s).continuous.comp
          (continuous_const.prodMk continuous_snd))⟩
  change (∫ U, W U * (transition n ⟨k,s,p⟩).density (V,U)) =
    ∫ z, G z ∂pairLaw (dilate k n) p
  cases p with
  | ordinary =>
    rw [pairLaw,integral_map_of_stronglyMeasurable
      (show Measurable (fun x : Config (dilate k n) => (x,x)) from measurable_id.prodMk measurable_id)
      G.continuous.stronglyMeasurable]
    rfl
  | repair T m R hi ha =>
    rw [pairLaw,test _ _ _ (weight_nonneg _ T)]
    apply integral_congr_ae
    filter_upwards with U
    rw [Fintype.sum_prod_type]
    change W U * T.mixture m R (SU2CenteredBlock.rectangle k n) s (V,U) = _
    simp only [Test.mixture,Test.branch,ContinuousMap.coe_mk,weight_apply,G,paired,
      mul_comm (W U) _,mul_sum,sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun A _ => ?_
    ring

open CenteredWilsonKinetic (side Input mark first second factor)
open WilsonGeneratedKinetic (coefficient background gauge_neg_x gauge_neg_y
  unitI unitJ mixed_log)

/-- The original field determines the incoming density. The other
coordinate determines the final link likelihood and all four scores. -/
def pinned (β : ℝ) (N : ℕ) (a : Layer) (r : List Layer) :
    C(Input N a.k × Input N a.k,ℝ) :=
  ⟨fun z => density β (dilate a.k (side N)) r z.1 *
    (SU2CenteredBlock.rectangle a.k (side N)).density a.s (1,z.2),
    ((density β _ _).continuous.comp continuous_fst).mul
      (((SU2CenteredBlock.rectangle a.k (side N)).density a.s).continuous.comp
        (continuous_const.prodMk continuous_snd))⟩

theorem pinned_pos (β : ℝ) (N : ℕ) (a : Layer) (r : List Layer)
    (z : Input N a.k × Input N a.k) : 0 < pinned β N a r z :=
  mul_pos (positive _ β r _) ((SU2CenteredBlock.rectangle a.k (side N)).density_pos a.s _)

def secondField {N k : ℕ} (f : C(Input N k,ℝ)) : C(Input N k × Input N k,ℝ) :=
  ⟨fun z => f z.2,f.continuous.comp continuous_snd⟩

theorem contacts (β : ℝ) (N : ℕ) (a : Layer) (r : List Layer) :
    coefficient N (density β (side N) (a::r)) =
      -WilsonBlockElimination.covariance (pairLaw (dilate a.k (side N)) a.prediction)
        (pinned β N a r) (secondField (first N a.k a.s)) (secondField (second N a.k a.s)) /
        (8*(N+3:ℝ)^4) := by
  let Z (x y : ℝ) := density β (side N) (a::r) (background N x y)
  have hg (g : WilsonAffineReadout.Grid N → SU2) (V : Config (side N)) :
      density β (side N) (a::r) (WilsonDyadicGeometry.gaugeAct g V) =
        density β (side N) (a::r) V :=
    gauge_density _ β _ g V
  have hx (x y : ℝ) : Z (-x) y = Z x y := by
    unfold Z
    rw [← gauge_neg_x,hg]
  have hy (y : ℝ) : Z 0 (-y) = Z 0 y := by
    unfold Z
    rw [← gauge_neg_y,hg]
  refine congrArg (fun z : ℝ => -z/(8*(N+3:ℝ)^4))
    (mixed_log (pairLaw (dilate a.k (side N)) a.prediction) (pinned β N a r)
      (secondField (mark N a.k a.s 0 1)) (secondField (mark N a.k a.s 0 unitI))
      (secondField (mark N a.k a.s 1 1)) (secondField (mark N a.k a.s 1 unitJ))
      (pinned_pos β N a r) Z ?_ hx hy)
  intro x y
  unfold Z
  rw [density,transition_test]
  apply integral_congr_ae
  filter_upwards with z
  rw [factor]
  change _ = (_ * _) * CenteredWilsonKinetic.vertical N a.k a.s y z.2 *
    CenteredWilsonKinetic.horizontal N a.k a.s x z.2
  simp only [mul_assoc]

def measured (β : ℝ) : List Layer → ℕ → ℝ
  | [], _ => β
  | a::r, N =>
    -WilsonBlockElimination.covariance (pairLaw (dilate a.k (side N)) a.prediction)
      (pinned β N a r) (secondField (first N a.k a.s)) (secondField (second N a.k a.s)) /
      (8*(N+3:ℝ)^4)

theorem measured_eq (β : ℝ) (r : List Layer) (N : ℕ) :
    measured β r N = coefficient N (density β (side N) r) := by
  cases r with
  | nil => exact (CenteredWilsonKinetic.bare _ _).symm
  | cons a r => exact (contacts β N a r).symm

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Evolution
