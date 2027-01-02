import Mettapedia.QuantumTheory.YangMills.CenteredExteriorHaar

/-!
# Reverse exterior sampling and forward interior sampling

For each fixed exterior configuration the posterior of the previous
exterior in forest coordinates is a probability law. Conditioned on
this record, the incoming interior has its original conditional law
and the outgoing interior uses the forward kernel. The identity holds
on bounded gauge-invariant measurable tests, for every earlier schedule.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory
open BoundaryPropagation
open WilsonBlockElimination (normalizedLaw partition_pos isProbabilityMeasure_normalizedLaw)
open WilsonPinnedIntegral (pin pinMap)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k R : ℕ} {o : Box (dilate k n)}

private theorem integral_of_law {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)]
    {W : C(X,ℝ)} (hW : ∀ x, 0 < W x) (F : X → ℝ) :
    (∫ x, F x ∂normalizedLaw volume W) = (∫ x, W x * F x) / ∫ x, W x := by
  rw [normalizedLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (hW _).le (partition_pos volume W hW).le),
    smul_eq_mul,div_mul_eq_mul_div,integral_div]

def pinned (P : Set (Box n)) (v : Config n) : C(Config n, Config n) :=
  ⟨pin (kept P) v, (pinMap _).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Law on full configurations with the exterior equal to the specified one. -/
def interior (P : Set (Box n)) (W : C(Config n,ℝ)) (v : Config n) : Measure (Config n) :=
  (normalizedLaw volume (W.comp (pinned P v))).map (pinned P v)

theorem interior_prob (P : Set (Box n)) {W : C(Config n,ℝ)} (hw : ∀ U, 0 < W U) (v : Config n) :
    IsProbabilityMeasure (interior P W v) := by
  have := isProbabilityMeasure_normalizedLaw volume (W.comp (pinned P v))
    (fun U => hw (pinned P v U))
  exact (Measure.isProbabilityMeasure_map_iff (pinned P v).continuous.measurable.aemeasurable).mpr this

theorem interior_integral (P : Set (Box n)) {W : C(Config n,ℝ)} (hw : ∀ U, 0 < W U)
    (v : Config n) {F : Config n → ℝ} (hf : Measurable F) :
    (∫ V, F V ∂interior P W v) =
      (∫ V, W (pin (kept P) v V) * F (pin (kept P) v V)) / mass P W v := by
  rw [interior, integral_map_of_stronglyMeasurable
    (pinned P v).continuous.measurable hf.stronglyMeasurable]
  rw [integral_of_law (W := W.comp (pinned P v)) (fun U => hw _),mass_apply]
  rfl

namespace Cube.Attachment

open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable (A : Attachment k R o) (r : Box n → Rank)

theorem continuous_section : Continuous (A.sectionMap r) := by
  refine (continuous_extend o).comp ?_
  apply continuous_pi
  intro l
  unfold GaugeIntegration.Forest.fix
  cases (A.chart r).edge.symm l
  · exact continuous_const
  · exact continuous_apply _

def backwardWeight (s : ℝ) (W : C(Config (dilate k n),ℝ)) (v : Config n) :
    C((A.Free r → SU2),ℝ) :=
  ⟨fun y => Exterior.mass (region R o) W (A.sectionMap r y) *
      restricted k n (fun _ => s) (links R (parent k n o)) (v,A.sectionMap r y),
    ((Exterior.mass (region R o) W).continuous.comp (A.continuous_section r)).mul
      ((restricted k n _ _).continuous.comp (continuous_const.prodMk (A.continuous_section r)))⟩

theorem backward_pos (s : ℝ) {W : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < W U)
    (v : Config n) (y : A.Free r → SU2) : 0 < A.backwardWeight r s W v y :=
  mul_pos (mass_pos hw _ _) (restrict_pos _ _ _)

def backward (s : ℝ) (W : C(Config (dilate k n),ℝ)) (v : Config n) :=
  normalizedLaw volume (A.backwardWeight r s W v)

theorem backward_prob (s : ℝ) {W : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < W U)
    (v : Config n) : IsProbabilityMeasure (A.backward r s W v) :=
  isProbabilityMeasure_normalizedLaw _ _ (A.backward_pos r s hw v)


theorem transfer (s : ℝ) (W : C(Config (dilate k n),ℝ))
    (hw : ∀ g U, W (gauge (unit _) g U) = W U) (v : Config n)
    {f : Config n → ℝ} (hf : Test (orbit (region R (parent k n o))) f) :
    (∫ V, (rectangle k n).output s W (pin (links R (parent k n o)) v V) *
      f (pin (links R (parent k n o)) v V)) =
    ∫ y, restricted k n (fun _ => s) (links R (parent k n o)) (v,A.sectionMap r y) *
      ∫ X, let U := pin (links R o) (A.sectionMap r y) X
           W U * (draw k (fun _ => s) (region R (parent k n o)) v).pull f U := by
  let P := region R (parent k n o)
  let L := links R (parent k n o)
  let G (p : Pair k n) := W p.2 * f p.1
  let q (p : Pair k n) := (pin L v p.1,p.2)
  let K := restricted k n (fun _ => s) univ
  have hc : Continuous q :=
    ((pinMap _).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  have hm : Measurable G :=
    (W.continuous.measurable.comp measurable_snd).mul (hf.measurable.comp measurable_fst)
  have he : Integrable (fun p : Pair k n => K (q p) * G (q p)) (volume.prod volume) := by
    have hh : Continuous (fun p => K (q p) * W p.2) :=
      (K.continuous.comp hc).mul (W.continuous.comp continuous_snd)
    refine (integrable_continuous_fun _ hh).mono
      (((K.continuous.measurable.mul hm).comp hc.measurable).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    change |K (q p) * (W p.2 * f (q p).1)| ≤ |K (q p) * W p.2|
    rw [← mul_assoc, abs_mul, abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.le _)
  have hi (g : Box (dilate k n) → SU2)
      (hg : ∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) (V U) :
      G (gauge (unit n) (g ∘ anchor k n) V,gauge (unit _) g U) = G (V,U) :=
    congrArg₂ (· * ·) (hw g U) (hf.invariant V _ ⟨_,hg,rfl⟩).symm
  refine Eq.trans ?_ ((A.joint r (fun _ => s) v G hm hi he).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change (∫ U, W U * K (pin L v V,U)) * f (pin L v V) = _
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun U => ?_
    change W U * K (pin L v V,U) * f (pin L v V) =
      K (pin L v V,U) * (W U * f (pin L v V))
    ring
  · have hp (U) : (draw k (fun _ => s) P v).pull (fun V => G (V,U)) U =
        W U * (draw k (fun _ => s) P v).pull f U := by
      rw [Draw.pull, Draw.pull, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V => mul_left_comm _ _ _)
    exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
      congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun X => hp _)))


theorem disintegrate (s : ℝ) {W : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < W U)
    (hg : ∀ g U, W (gauge (unit _) g U) = W U) (v : Config n)
    {f : Config n → ℝ} (hf : Test (orbit (region R (parent k n o))) f) :
    (∫ V, f V ∂interior (region R (parent k n o)) ((rectangle k n).output s W) v) =
      ∫ y, ∫ U, (draw k (fun _ => s) (region R (parent k n o)) v).pull f U
        ∂interior (region R o) W (A.sectionMap r y) ∂A.backward r s W v := by
  let P := region R (parent k n o)
  let O := region R o
  let D := draw k (fun _ => s) P v
  have hm : Measurable (D.pull f) :=
    (D.density.mul (hf.measurable.comp D.endpoint)).stronglyMeasurable.integral_prod_right'.measurable
  have he := A.update_fixed r (fun _ => s) W hg 1 (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) v
  rw [update_one] at he
  simp only [ContinuousMap.one_apply,mul_one] at he
  rw [interior_integral _ ((rectangle k n).output_pos s W hw) _ hf.measurable, he,
      backward, integral_of_law (A.backward_pos r s hw v)]
  apply congrArg₂ (· / ·) _ rfl
  refine (A.transfer r s W hg v hf).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let Y := A.sectionMap r y
  let I := ∫ X, W (pin (Exterior.kept O) Y X) * D.pull f (pin (Exterior.kept O) Y X)
  let K := restricted k n (fun _ => s) (Exterior.kept P) (v,Y)
  change K * I = (Exterior.mass O W Y * K) * ∫ U, D.pull f U ∂interior O W Y
  rw [interior_integral _ hw _ hm]
  change K * I = (Exterior.mass O W Y * K) * (I / Exterior.mass O W Y)
  rw [mul_comm (Exterior.mass O W Y), mul_assoc,
    mul_div_cancel₀ _ (mass_pos hw O Y).ne']


/-- The probability of a failed internal draw is controlled by one
union bound, and the exterior normalization costs exactly one. -/
theorem posterior_step {s : ℝ} (hs : 0 ≤ s) (t : ℝ)
    {D : Finset (Box n × Axis)} (hd : ∀ l ∈ D, touches (region R (parent k n o)) l)
    (β : ℝ) (a : Schedule)
    (S : Config (dilate k n) → Set (Config (dilate k n))) (T : Config n → Set (Config n))
    (hstep : ∀ (v : Config n) (y : A.Free r → SU2), ∀ U ∈ S (A.sectionMap r y),
      ∀ V, Agree (region R (parent k n o)) V v → safe k D t V U → V ∈ T v) :
    BoundaryPropagation.Step
      (interior (region R o) (evolve β (dilate k n) a))
      (interior (region R (parent k n o)) (evolve β n ((k,s)::a)))
      (fun _ => orbit (region R o)) (fun _ => orbit (region R (parent k n o))) S T
      1 (1 - toll s t * D.card) (A.backward r s (evolve β (dilate k n) a))
      (fun _ => A.sectionMap r)
      (fun v _ => draw k (fun _ => s) (region R (parent k n o)) v) := by
  have hb (v) := A.backward_prob r s (evolve_pos β _ a) v
  constructor
  · intro v
    have := hb v
    infer_instance
  · intro v
    have := hb v
    simp
  · intro v y
    exact draw_respects (region_map k R o) _ _
  · intro v y
    exact draw_preserves hs t hd v (hstep v y)
  · intro v f hf
    rw [evolve]
    exact (A.disintegrate r s (evolve_pos β _ a) (evolve_gauge β _ a) v hf).le

end Cube.Attachment

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
