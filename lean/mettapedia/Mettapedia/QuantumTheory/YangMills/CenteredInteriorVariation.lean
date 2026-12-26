import Mettapedia.QuantumTheory.YangMills.CenteredInteriorPosterior

/-!
# Variation of signed insertions on punctured cells

The sign is retained through integration against the full Wilson kernel.
We bound the variation at a fixed exterior against invariant tests.
A pointwise majorant is needed only on the chosen forest section. Its
exterior factor includes the exterior kernel and can vanish. All the
internal link densities remain in the normalized forward draw.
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
open WilsonPinnedIntegral (pin pinMap)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k R : ℕ} {o : Box (dilate k n)}

def variation (P : Set (Box n)) (K : Config n → ℝ) (v : Config n) : Measure (Config n) :=
  (volume.withDensity (fun U => ENNReal.ofReal |K (pinned P v U)|)).map (pinned P v)

theorem variation_finite (P : Set (Box n)) {K : Config n → ℝ} {v : Config n}
    (hi : Integrable fun U => K (pinned P v U)) :
    IsFiniteMeasure (variation P K v) := by
  have := isFiniteMeasure_withDensity hi.abs.lintegral_lt_top.ne
  unfold variation
  infer_instance

theorem variation_eq (P : Set (Box n)) {K f : Config n → ℝ} (hk : Measurable K)
    (v : Config n) (hf : Measurable f) :
    (∫ U, f U ∂variation P K v) =
      ∫ X, |K (pinned P v X)| * f (pinned P v X) := by
  have hm : Measurable (fun U => |K (pinned P v U)|) :=
    continuous_abs.measurable.comp (hk.comp (pinned P v).continuous.measurable)
  rw [variation,integral_map_of_stronglyMeasurable (pinned P v).continuous.measurable
    hf.stronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

theorem variation_mass (P : Set (Box n)) {K : Config n → ℝ} (hk : Measurable K)
    (v : Config n) : (variation P K v).real Set.univ = ∫ X, |K (pinned P v X)| := by
  simpa using variation_eq P hk v (measurable_const (a := (1 : ℝ)))

/-- The input density and any normalization are included in the signed mark G. -/
def insertMark (s : Box n × Axis → ℝ) (G : Pair k n → ℝ) (V : Config n) :=
  ∫ U, restricted k n s univ (V,U) * G (V,U)

theorem insertMark_measurable (s : Box n × Axis → ℝ) {G : Pair k n → ℝ}
    (hg : Measurable G) : Measurable (insertMark s G) :=
  ((restricted k n s univ).continuous.measurable.mul hg).stronglyMeasurable.integral_prod_right'.measurable

def fiberCost (P : Set (Box n)) (s : Box n × Axis → ℝ) (G : Pair k n → ℝ)
    (v : Config n) (p : Pair k n) :=
  let q := (pinned P v p.1,p.2)
  restricted k n s univ q * G q

theorem insertMark_finite (P : Set (Box n)) {s : Box n × Axis → ℝ}
    {G : Pair k n → ℝ} {v : Config n}
    (hi : Integrable (fiberCost P s G v) (volume.prod volume)) :
    IsFiniteMeasure (variation P (insertMark s G) v) :=
  variation_finite P hi.integral_prod_left

namespace Cube.Attachment

open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable (A : Attachment k R o) (r : Box n → Rank)

theorem variation_joint {s : Box n × Axis → ℝ} {G : Pair k n → ℝ} {v : Config n}
    (hg : Measurable G)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ V U, G (gauge (unit n) (g ∘ anchor k n) V, gauge (unit _) g U) = G (V,U))
    (hG : Integrable (fiberCost (region R (parent k n o)) s G v) (volume.prod volume))
    {f : Config n → ℝ} (hf : Test (orbit (region R (parent k n o))) f) :
    (∫ V, f V ∂variation (region R (parent k n o)) (insertMark s G) v) ≤
      ∫ y, restricted k n s (links R (parent k n o)) (v,A.sectionMap r y) *
        ∫ X, let U := pinned (region R o) (A.sectionMap r y) X
             (draw k s (region R (parent k n o)) v).pull (fun V => |G (V,U)| * f V) U := by
  let P := region R (parent k n o)
  let H (p : Pair k n) := |G p| * f p.1
  have hm : Measurable H :=
    (continuous_abs.measurable.comp hg).mul (hf.measurable.comp measurable_fst)
  have he (g : Box (dilate k n) → SU2)
      (ha : ∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) (V U) :
      H (gauge (unit n) (g ∘ anchor k n) V, gauge (unit _) g U) = H (V,U) :=
    congrArg₂ (· * ·) (congrArg (|·|) (hi g ha V U)) (hf.invariant V _ ⟨_,ha,rfl⟩).symm
  have hcost (p : Pair k n) :
      fiberCost P s H v p = |fiberCost P s G v p| * f (pinned P v p.1) := by
    unfold fiberCost H
    dsimp only
    rw [abs_mul, abs_of_pos (restrict_pos _ _ _),mul_assoc]
  have hH : Integrable (fiberCost P s H v) (volume.prod volume) := by
    have hq : Measurable (fun p : Pair k n => (pinned P v p.1, p.2)) :=
      ((pinned P v).continuous.measurable.comp measurable_fst).prodMk measurable_snd
    refine hG.abs.mono' ((((restricted k n s univ).continuous.measurable.mul hm).comp
      hq).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [hcost, Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.le _)
  rw [variation_eq _ (insertMark_measurable s hg) _ hf.measurable]
  refine le_trans ?_ (A.joint r s v H hm he hH).le
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (hf.nonneg _))
    hH.integral_prod_left (ae_of_all _ fun V => ?_)
  change |∫ U, fiberCost P s G v (V,U)| * f (pinned P v V) ≤ ∫ U, fiberCost P s H v (V,U)
  simp_rw [hcost]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (hf.nonneg _)

omit A r in
private theorem pull_bound {s : Box n × Axis → ℝ} {G : Pair k n → ℝ} {v : Config n}
    {P : Set (Box n)} {f : Config n → ℝ} (hf : Test (orbit P) f)
    (U : Config (dilate k n)) {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ V, Agree P V v → c * |G (V,U)| ≤ b) :
    c * (draw k s P v).pull (fun V => |G (V,U)| * f V) U ≤
      b * (draw k s P v).pull f U := by
  let J := draw k s P v
  have ht : Integrable fun V => J.weight (U,V) * f (J.out (U,V)) := by
    refine (J.integrable U).mono'
      (((J.density.mul (hf.measurable.comp J.endpoint)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ fun V => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (J.nonneg _),abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (J.nonneg _) (hf.le _)
  rw [Draw.pull,Draw.pull, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun V => mul_nonneg hc (mul_nonneg (J.nonneg _)
    (mul_nonneg (abs_nonneg _) (hf.nonneg _)))) (ht.const_mul b) (ae_of_all _ fun V => ?_)
  have ha : Agree P (J.out (U,V)) v := pin_agree P v V
  change c * (J.weight (U,V) * (|G (J.out (U,V),U)| * f (J.out (U,V)))) ≤
    b * (J.weight (U,V) * f (J.out (U,V)))
  rw [mul_left_comm (J.weight (U,V)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ ha) (mul_nonneg (J.nonneg _) (hf.nonneg _))

omit A r in
theorem test_integrable {O : Set (Box n)} {K f : Config n → ℝ} (hk : Measurable K)
    {e : Config n} (hi : Integrable fun X => K (pinned O e X))
    (hf : Test (orbit O) f) :
    Integrable fun X => |K (pinned O e X)| * f (pinned O e X) := by
  have hm := (pinned O e).continuous.measurable
  refine hi.abs.mono' (((continuous_abs.measurable.comp
    (hk.comp hm)).mul (hf.measurable.comp hm)).aestronglyMeasurable) (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (hf.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf.le _)

omit A r in
private theorem record_integrable {Y : Type} [MeasureSpace Y]
    {O : Set (Box n)} {K f : Config n → ℝ} (hk : Measurable K)
    (hi : ∀ e, Integrable fun X => K (pinned O e X))
    {M : ℝ} (hm : ∀ e, (variation O K e).real Set.univ ≤ M)
    (hf : Test (orbit O) f) {e : Y → Config n} (he : Measurable e)
    {B : Y → ℝ} (hB : Integrable B) :
    Integrable fun y => B y * ∫ X, |K (pinned O (e y) X)| * f (pinned O (e y) X) := by
  let zp (p : Y × Config n) := pinned O (e p.1) p.2
  have hz : Measurable zp := (pinMap _).continuous.measurable.comp
    ((he.comp measurable_fst).prodMk measurable_snd)
  have hc : Measurable fun p : Y × Config n => |K (zp p)| * f (zp p) :=
    (continuous_abs.measurable.comp (hk.comp hz)).mul (hf.measurable.comp hz)
  refine (hB.abs.mul_const M).mono' (hB.aestronglyMeasurable.mul
    hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul, abs_of_nonneg (integral_nonneg (fun _ =>
    mul_nonneg (abs_nonneg _) (hf.nonneg _)))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hb := hm (e y)
  rw [variation_mass O hk] at hb
  exact (integral_mono (test_integrable hk (hi _) hf) (hi _).abs (fun _ =>
    mul_le_of_le_one_right (abs_nonneg _) (hf.le _))).trans hb

/-- Sufficient local estimate on exterior forest coordinates. The functions
K and G can already contain the incoming and outgoing compensators. -/
def Majorizes (s : Box n × Axis → ℝ) (G : Pair k n → ℝ)
    (K : Config (dilate k n) → ℝ) (v : Config n) (B : (A.Free r → SU2) → ℝ) : Prop :=
  ∀ y U V, Agree (region R o) U (A.sectionMap r y) →
    Agree (region R (parent k n o)) V v →
    restricted k n s (links R (parent k n o)) (v,A.sectionMap r y) * |G (V,U)| ≤ B y * |K U|

variable {G : Pair k n → ℝ} {K : Config (dilate k n) → ℝ} {s : Box n × Axis → ℝ}

theorem variation_compare {v : Config n} {B : (A.Free r → SU2) → ℝ}
    (hg : Measurable G)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ V U, G (gauge (unit n) (g ∘ anchor k n) V, gauge (unit _) g U) = G (V,U))
    (hG : Integrable (fiberCost (region R (parent k n o)) s G v) (volume.prod volume))
    (hk : Measurable K) (hiK : ∀ e, Integrable fun X => K (pinned (region R o) e X))
    {M : ℝ} (hm : ∀ e, (variation (region R o) K e).real Set.univ ≤ M)
    (hb : Measurable B) (hB : Integrable B) (hn : ∀ y, 0 ≤ B y)
    (h : A.Majorizes r s G K v B)
    {f : Config n → ℝ} (hf : Test (orbit (region R (parent k n o))) f) :
    (∫ V, f V ∂variation (region R (parent k n o)) (insertMark s G) v) ≤
      ∫ y, ∫ U, (draw k s (region R (parent k n o)) v).pull f U
        ∂variation (region R o) K (A.sectionMap r y)
        ∂volume.withDensity (fun y => ENNReal.ofReal (B y)) := by
  let O := region R o
  let P := region R (parent k n o)
  let J := draw k s P v
  have ht : Test (orbit O) (J.pull f) :=
    J.pull_test (draw_respects (region_map k R o) _ _) hf
  rw [integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  have he (y) := variation_eq O hk (A.sectionMap r y) ht.measurable
  change _ ≤ ∫ y, B y * ∫ U, J.pull f U ∂variation O K (A.sectionMap r y)
  simp_rw [he]
  refine (A.variation_joint r hg hi hG hf).trans ?_
  have hnon (U : Config (dilate k n)) :
      0 ≤ J.pull (fun V => |G (V,U)| * f V) U :=
    integral_nonneg fun _ => mul_nonneg (J.nonneg _) (mul_nonneg (abs_nonneg _) (hf.nonneg _))
  refine integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (restrict_pos _ _ _).le (integral_nonneg fun _ => hnon _))
    (record_integrable hk hiK hm ht (A.continuous_section r).measurable hB)
    (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  have hc := (restrict_pos s (links R (parent k n o)) (v,A.sectionMap r y)).le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg hc (hnon _))
    ((test_integrable hk (hiK _) ht).const_mul _) (ae_of_all _ fun X => ?_)
  dsimp only
  rw [← mul_assoc]
  exact pull_bound hf _ hc (fun V hv => h y _ V (pin_agree O _ _) hv)

/-- Exterior records of zero weight make no demands on reachability. -/
def records {Y : Type} [MeasureSpace Y] (B : Y → ℝ) : Measure ↥{y | 0 < B y} :=
  (volume.withDensity fun y => ENNReal.ofReal (B y)).comap Subtype.val

omit A r in
theorem records_finite {Y : Type} [MeasureSpace Y] {B : Y → ℝ}
    (hb : Measurable B) (hB : Integrable B) : IsFiniteMeasure (records B) := by
  let μ := volume.withDensity fun y => ENNReal.ofReal (B y)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity hB.lintegral_lt_top.ne
  have hs : MeasurableSet {y | 0 < B y} := measurableSet_lt measurable_const hb
  refine ⟨?_⟩
  rw [records, Measure.comap_apply _ Subtype.val_injective
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image' _ MeasurableSet.univ]
  exact measure_lt_top μ _

omit A r in
theorem records_integral {Y : Type} [MeasureSpace Y] {B : Y → ℝ}
    (hb : Measurable B) (f : Y → ℝ) :
    (∫ y, f y.val ∂records B) = ∫ y, f y ∂volume.withDensity (fun y => ENNReal.ofReal (B y)) := by
  have hs : MeasurableSet {y | 0 < B y} := measurableSet_lt measurable_const hb
  rw [records,integral_subtype_comap hs f, Measure.restrict_eq_self_of_ae_mem]
  rw [ae_withDensity_iff hb.ennreal_ofReal]
  exact ae_of_all _ fun _ h => lt_of_not_ge (fun hn => h (ENNReal.ofReal_eq_zero.mpr hn))

omit A r in
theorem records_mass {Y : Type} [MeasureSpace Y] {B : Y → ℝ}
    (hb : Measurable B) (hn : ∀ y, 0 ≤ B y) :
    (records B).real Set.univ = ∫ y, B y := by
  have he := records_integral hb (fun _ => 1)
  rw [integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [integral_const,smul_eq_mul,ENNReal.toReal_ofReal (hn _),mul_one] using he

/-- The probability loss comes only from the links in D. The exterior
cost is the integral of B, before any choice of input or output interiors. -/
theorem variation_step {s t L M : ℝ} (hs : 0 ≤ s)
    {D : Finset (Box n × Axis)} (hd : ∀ l ∈ D, touches (region R (parent k n o)) l)
    {B : Config n → (A.Free r → SU2) → ℝ}
    (hg : Measurable G)
    (hi : ∀ (g : Box (dilate k n) → SU2),
      (∀ u, u ∉ box R (parent k n o) → g (anchor k n u) = 1) →
      ∀ V U, G (gauge (unit n) (g ∘ anchor k n) V, gauge (unit _) g U) = G (V,U))
    (hG : ∀ v, Integrable (fiberCost (region R (parent k n o)) (fun _ => s) G v)
      (volume.prod volume))
    (hk : Measurable K) (hiK : ∀ e, Integrable fun X => K (pinned (region R o) e X))
    (hm : ∀ e, (variation (region R o) K e).real Set.univ ≤ M)
    (hb : ∀ v, Measurable (B v)) (hB : ∀ v, Integrable (B v))
    (hn : ∀ v y, 0 ≤ B v y) (hc : ∀ v, (∫ y, B v y) ≤ L)
    (h : ∀ v, A.Majorizes r (fun _ => s) G K v (B v))
    (S : Config (dilate k n) → Set (Config (dilate k n))) (T : Config n → Set (Config n))
    (hstep : ∀ v y, 0 < B v y → ∀ U ∈ S (A.sectionMap r y),
      ∀ V, Agree (region R (parent k n o)) V v → safe k D t V U → V ∈ T v) :
    BoundaryPropagation.Step
      (variation (region R o) K)
      (variation (region R (parent k n o)) (insertMark (fun _ => s) G))
      (fun _ => orbit (region R o)) (fun _ => orbit (region R (parent k n o))) S T
      L (1 - toll s t * D.card) (fun v => records (B v))
      (fun _ y => A.sectionMap r y.val)
      (fun v _ => draw k (fun _ => s) (region R (parent k n o)) v) := by
  constructor
  · exact fun v => records_finite (hb v) (hB v)
  · intro v
    rw [records_mass (hb v) (hn v)]
    exact hc v
  · exact fun _ _ => draw_respects (region_map k R o) _ _
  · exact fun v y => draw_preserves hs t hd v (hstep v y.val y.property)
  · intro v f hf
    refine (A.variation_compare r hg hi (hG v) hk hiK hm (hb v) (hB v) (hn v) (h v) hf).trans ?_
    exact (records_integral (hb v) (fun y =>
      ∫ U, (draw k (fun _ => s) (region R (parent k n o)) v).pull f U
        ∂variation (region R o) K (A.sectionMap r y))).symm.le

end Cube.Attachment

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
