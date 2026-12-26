import Mettapedia.QuantumTheory.YangMills.CenteredExteriorPatch
import Mettapedia.QuantumTheory.YangMills.CenteredReachability
import Mettapedia.ProbabilityTheory.BoundaryPropagation

/-!
# Interior draws with fixed exterior for the centered block

The retained links keep their prescribed values and every remaining link
is sampled from the normalized forward density. The sampling measure
does not contain any likelihood for the prescribed links. We check the
gauge action and the probability of simultaneous discrepancy control
with this convention.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedKernel (rho rho_pos rho_frame integral_rho)
open Mettapedia.ProbabilityTheory.BoundaryPropagation
open WilsonPinnedIntegral (pin pinMap)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

omit [∀ i, NeZero (n i)] in
theorem restrict_pos (s : Box n × Axis → ℝ) (L : Finset (Box n × Axis)) (p : Pair k n) :
    0 < restricted k n s L p :=
  prod_pos fun _ _ => rho_pos _ _ _

theorem pin_factor (s : Box n × Axis → ℝ) (L : Finset (Box n × Axis)) (v V : Config n)
    (U : Config (dilate k n)) :
    restricted k n s univ (pin L v V,U) =
      restricted k n s L (v,U) * restricted k n s Lᶜ (V,U) := by
  let f (l : Box n × Axis) := rho (s l) ((rectangle k n).center U l) (pin L v V l)
  change ∏ l, f l = _
  rw [← prod_mul_prod_compl L f]
  exact congrArg₂ (· * ·) (prod_congr rfl fun l hl => by simp [f,pin,hl])
    (prod_congr rfl fun l hl => by simp [f,pin,mem_compl.mp hl])

theorem restrict_one (s : Box n × Axis → ℝ) (L : Finset (Box n × Axis))
    (U : Config (dilate k n)) :
    (∫ V, restricted k n s Lᶜ (V,U)) = 1 := by
  have he := integrate_subset s L U 1
  simp_rw [pin_factor, integral_const_mul] at he
  exact mul_left_cancel₀ (restrict_pos s L (1,U)).ne' (he.trans (mul_one _).symm)

/-- Unused output variables are integrated with probability Haar. -/
def draw (k : ℕ) (s : Box n × Axis → ℝ) (P : Set (Box n)) (v : Config n) :
    Draw (Config (dilate k n)) (Config n) (volume : Measure (Config n)) where
  weight p := restricted k n s (kept P)ᶜ (p.2,p.1)
  out p := pin (kept P) v p.2
  density := ((restricted k n s _).continuous.comp
    (continuous_snd.prodMk continuous_fst)).measurable
  endpoint := ((pinMap _).continuous.comp (continuous_const.prodMk continuous_snd)).measurable
  nonneg _ := (restrict_pos _ _ _).le
  one _ := restrict_one _ _ _

attribute [local instance] instIsInvInvariantSubtypeMatrixFinOfNatNatComplexMemSubmonoidSU2Volume

theorem gauge_preserving (g : Box n → SU2) :
    MeasurePreserving (gauge (unit n) g) volume volume :=
  measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun _ => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))

theorem gauge_pin (P : Set (Box n)) (g : Box n → SU2) (v V : Config n) :
    pin (kept P) (gauge (unit n) g v) (gauge (unit n) g V) =
      gauge (unit n) g (pin (kept P) v V) := by
  funext l
  by_cases h : touches P l <;> simp [pin,h,CenteredWords.gauge]

theorem gauge_out {P : Set (Box n)} {g : Box n → SU2} (hg : ∀ x ∉ P, g x = 1)
    (v V : Config n) :
    pin (kept P) v (gauge (unit n) g V) = gauge (unit n) g (pin (kept P) v V) := by
  funext l
  by_cases h : touches P l
  · simp [pin,h,CenteredWords.gauge]
  simp [pin,h,CenteredWords.gauge,hg _ (not_or.mp h).1,hg _ (not_or.mp h).2]

omit [∀ i, NeZero (n i)] in
theorem gauge_restricted (s : Box n × Axis → ℝ) (L : Finset (Box n × Axis))
    (g : Box (dilate k n) → SU2) (v : Config n) (U : Config (dilate k n)) :
    restricted k n s L (gauge (unit n) (g ∘ anchor k n) v, gauge (unit _) g U) =
      restricted k n s L (v,U) := by
  refine prod_congr rfl fun l _ => ?_
  change rho (s l) ((rectangle k n).center (gauge (rectangle k n).fine g U) l) _ = _
  rw [(rectangle k n).center_gauge g U l]
  exact rho_frame _ _ _ (v l) ((rectangle k n).center U l)

def orbit (P : Set (Box n)) (U V : Config n) : Prop :=
  ∃ g : Box n → SU2, (∀ x ∉ P, g x = 1) ∧ gauge (unit n) g U = V

theorem draw_respects {O : Set (Box (dilate k n))} {P : Set (Box n)}
    (hp : Set.MapsTo (parent k n) O P) (s : Box n × Axis → ℝ) (v : Config n) :
    (draw k s P v).Respects (orbit O) (orbit P) := by
  apply Draw.respects_of_map
  rintro U _ ⟨g,hg,rfl⟩
  have ha (x : Box n) (hx : x ∉ P) : (g ∘ anchor k n) x = 1 := by
    refine hg _ fun h => hx ?_
    simpa only [Cube.parent_anchor] using hp h
  refine ⟨_,gauge_preserving (g ∘ anchor k n),fun V =>
    ⟨gauge_restricted s _ g V U,_,ha,(gauge_out ha v V).symm⟩⟩


open SU2WilsonForwardNoise (square)

variable {s t : ℝ} {P : Set (Box n)} {D : Finset (Box n × Axis)}

lemma draw_single (hs : 0 ≤ s) (U : Config (dilate k n)) (v V : Config n)
    (l : Box n × Axis) (hl : touches P l)
    (hb : t^2 < square ((rectangle k n).center U l) (pin (kept P) v V l)) :
    (draw k (fun _ => s) P v).weight (U,V) ≤ toll s t * (draw k (lower s l) P v).weight (U,V) := by
  have he : restricted k n (lower s l) (kept P) (v,U) =
      restricted k n (fun _ => s) (kept P) (v,U) := by
    refine prod_congr rfl fun i hi => ?_
    have hne : i ≠ l := fun e => mem_kept.mp hi (e.symm ▸ hl)
    simp [lower,hne]
  have h := single hs _ U l hb
  rw [pin_factor,pin_factor,he,mul_left_comm (toll s t)] at h
  exact le_of_mul_le_mul_left h (restrict_pos _ _ _)

/-- The probability loss applies on each exterior separately and is
independent of the size of the exterior and its prescribed field. -/
theorem draw_preserves (hs : 0 ≤ s) (t : ℝ) (hd : ∀ l ∈ D, touches P l)
    (v : Config n) {S : Set (Config (dilate k n))} {T : Set (Config n)}
    (hstep : ∀ U ∈ S, ∀ V, Agree P V v → safe k D t V U → V ∈ T) :
    (draw k (fun _ => s) P v).Preserves S T (1 - toll s t * D.card) := by
  intro U hu
  let w (a : Box n × Axis → ℝ) (V : Config n) := (draw k a P v).weight (U,V)
  let f := w (fun _ => s)
  let g (V) := toll s t * ∑ l ∈ D, w (lower s l) V
  have hm (a) : Measurable (w a) :=
    (draw k a P v).density.comp (measurable_const.prodMk measurable_id)
  have hi (a) : Integrable (w a) := (draw k a P v).integrable U
  have hw (a) : ∫ V, w a V = 1 := (draw k a P v).one U
  have hg : Integrable g := (integrable_finsetSum D (fun l _ => hi (lower s l))).const_mul _
  have hn : 0 ≤ toll s t := (Real.exp_pos _).le
  have hgm : Measurable g :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun l _ => hm (lower s l)))
  let E := {V | g V < f V}
  have he : MeasurableSet E := measurableSet_lt hgm (hm _)
  refine ⟨E,he,?_,?_⟩
  · have hb : ∫ V, g V = toll s t * D.card := by
      unfold g
      rw [integral_const_mul, integral_finsetSum D (fun l _ => hi (lower s l))]
      simp_rw [hw]
      simp
    have hu' : Integrable f := hi _
    rw [← hw (fun _ => s), ← hb, ← integral_sub hu' hg, ← integral_indicator he]
    apply integral_mono (hu'.sub hg) (hu'.indicator he)
    intro V
    by_cases h : V ∈ E
    · rw [Pi.sub_apply, Set.indicator_of_mem h]
      exact sub_le_self _ (mul_nonneg hn (sum_nonneg fun l _ => (draw k (lower s l) P v).nonneg _))
    rw [Pi.sub_apply, Set.indicator_of_notMem h]
    exact sub_nonpos.mpr (le_of_not_gt h)
  · intro V hV
    refine hstep U hu _ (pin_agree P v V) ?_
    intro l hl
    by_contra! h
    apply (show g V < f V from hV).not_ge
    refine (draw_single hs U v V l (hd l hl) h).trans (mul_le_mul_of_nonneg_left ?_ hn)
    exact single_le_sum (f := fun j => w (lower s j) V)
      (fun j _ => (draw k (lower s j) P v).nonneg _) hl


theorem pin_integral_gauge (P : Set (Box n)) (F : Config n → ℝ) (hf : Measurable F)
    (g : Box n → SU2) (hg : ∀ U, F (gauge (unit n) g U) = F U) (v : Config n) :
    (∫ U, F (pin (kept P) (gauge (unit n) g v) U)) = ∫ U, F (pin (kept P) v U) := by
  let T (U : Config n) := gauge (unit n) g U
  have ht := gauge_preserving g
  have hc : Continuous (pin (kept P) (T v) : Config n → Config n) :=
    (pinMap _).continuous.comp (continuous_const.prodMk continuous_id)
  have he := integral_map_of_stronglyMeasurable (μ := volume) ht.measurable
    (hf.comp hc.measurable).stronglyMeasurable
  rw [ht.map_eq] at he
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  change F (pin _ (gauge _ g v) (gauge _ g U)) = _
  rw [gauge_pin, hg]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
