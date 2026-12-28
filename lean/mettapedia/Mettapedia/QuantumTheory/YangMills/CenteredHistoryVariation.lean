import Mettapedia.QuantumTheory.YangMills.CenteredInteriorLayers

/-!
# Variation after a group of punctured integrations

The exterior comparison is made once on the joint forest. Its cost
can depend on the complete exterior record. The mark can couple
different layers. In particular no per-layer supremum is taken over
the internal histories.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical ENNReal

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube.Layers

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory.BoundaryPropagation
open WilsonPinnedIntegral (pin pinMap)

variable {n p : Axis → ℕ} [hn : ∀ i, NeZero (n i)] {R : ℕ}
    {z : Box n} {u : Box p}

variable [hp : ∀ i, NeZero (p i)] (a : Layers R u z)

/-- The signed projection integrates all the earlier fields. -/
def project (G : a.Path → ℝ) (V : Config n) :=
  ∫ t, a.likelihood (V,t) * G (V,t)

omit hp in
theorem measurable_project {G : a.Path → ℝ} (hg : Measurable G) :
    Measurable (a.project G) :=
  (a.measurable_likelihood.mul hg).stronglyMeasurable.integral_prod_right'.measurable

def cost (G : a.Path → ℝ) (f : Config n → ℝ) (x : a.Path) :=
  ENNReal.ofReal (a.likelihood x) * ENNReal.ofReal |G x| * ENNReal.ofReal (f x.1)

omit hp in
theorem measurable_cost {G : a.Path → ℝ} (hg : Measurable G)
    {f : Config n → ℝ} (hf : Measurable f) : Measurable (a.cost G f) :=
  (a.measurable_likelihood.ennreal_ofReal.mul
    (continuous_abs.measurable.comp hg).ennreal_ofReal).mul (hf.ennreal_ofReal.comp measurable_fst)

omit hn hp in
theorem invariant_cost {G : a.Path → ℝ}
    (hi : a.Invariant fun x => ENNReal.ofReal |G x|)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    a.Invariant (a.cost G f) := by
  intro g h x
  have hh : f (a.act g x).1 = f x.1 := (hf.invariant _ _ ⟨_,h,rfl⟩).symm
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg ENNReal.ofReal
    (a.likelihood_gauge g x)) (hi g h x)) (congrArg ENNReal.ofReal hh)

omit hp in
private theorem pinned_variation (z : Box n) (R : ℕ) {K f : Config n → ℝ}
    (hk : Measurable K) (hf : Measurable f) (v : Config n) :
    (∫⁻ V, ENNReal.ofReal (f V) ∂variation (region R z) K v) =
      ∫⁻ X, ENNReal.ofReal |K (pinned (region R z) v X)| *
        ENNReal.ofReal (f (pinned (region R z) v X)) := by
  have hm := (pinned (region R z) v).continuous.measurable
  rw [variation, lintegral_map hf.ennreal_ofReal hm]
  exact lintegral_withDensity_eq_lintegral_mul _
      (continuous_abs.measurable.comp (hk.comp hm)).ennreal_ofReal
      (hf.ennreal_ofReal.comp hm)

omit hp in
theorem compare_project {G : a.Path → ℝ} (hg : Measurable G)
    (hi : a.Invariant fun x => ENNReal.ofReal |G x|)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) (v : Config n) :
    (∫⁻ V, ENNReal.ofReal (f V) ∂variation (region R z) (a.project G) v) ≤
      ∫⁻ y : a.Record, ∫⁻ x : a.Path, a.cost G f (a.fix v y x) := by
  have hm := a.measurable_cost hg hf.measurable
  let J (x : a.Path) := a.cost G f (pinned (region R z) v x.1,x.2)
  have hj : Measurable J :=
    hm.comp (((pinned (region R z) v).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  rw [pinned_variation z R (a.measurable_project hg) hf.measurable v,
    ← a.simultaneous v _ hm (a.invariant_cost hi hf)]
  refine le_trans ?_ (lintegral_prod (μ := volume) (ν := volume) J hj.aemeasurable).symm.le
  refine lintegral_mono fun X => ?_
  let V := pinned (region R z) v X
  have h := enorm_integral_le_lintegral_enorm (μ := volume)
    (fun t => a.likelihood (V,t) * G (V,t))
  simp only [enorm_mul,Real.enorm_eq_ofReal (a.likelihood_pos _).le,Real.enorm_eq_ofReal_abs] at h
  refine (mul_le_mul_left h (ENNReal.ofReal (f V))).trans ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact le_rfl

/-- All normalization and compensation factors other than the original
link kernels can be included in G and K. The majorant B need only be
valid after simultaneous sectioning. -/
def Dominated (G : a.Path → ℝ) (v : Config n) (B : a.Record → ℝ≥0∞) (K : Config p → ℝ) :=
  ∀ y x, ENNReal.ofReal (a.outside v y) * ENNReal.ofReal |G (a.fix v y x)| ≤
    B y * ENNReal.ofReal |K (a.initial (a.fix v y x))|

theorem cost_bound {G : a.Path → ℝ}
    {K : Config p → ℝ} (hk : Measurable K) {v : Config n} {B : a.Record → ℝ≥0∞}
    (hb : a.Dominated G v B K)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    (∫⁻ y : a.Record, ∫⁻ x : a.Path, a.cost G f (a.fix v y x)) ≤
      ∫⁻ y, B y * ∫⁻ U, ENNReal.ofReal (a.pull v y f U)
        ∂Exterior.variation (region R u) K (a.boundary v y) := by
  refine lintegral_mono fun y => ?_
  let L (U : Config p) := ENNReal.ofReal |K U|
  have hl : Measurable L := (continuous_abs.measurable.comp hk).ennreal_ofReal
  have hm := ((hl.comp a.measurable_initial).comp
    ((a.measurable_fix v).comp (measurable_const (a := y) |>.prodMk measurable_id))).mul
    ((a.measurable_inside y).ennreal_ofReal.mul
      (hf.measurable.ennreal_ofReal.comp ((pinned (region R z) v).continuous.measurable.comp
        measurable_fst)))
  rw [pinned_variation u R hk (a.pull_test v y hf).measurable]
  refine le_trans ?_ (congrArg (fun q => B y * q) (a.forward v y hl hf)).le
  refine le_trans ?_ (lintegral_const_mul (B y) hm).le
  refine lintegral_mono fun x => ?_
  let j := ENNReal.ofReal (a.inside y x)
  let t := ENNReal.ofReal (f (pinned (region R z) v x.1))
  have h := mul_le_mul_left (hb y x) (j * t)
  unfold cost
  rw [a.split, ENNReal.ofReal_mul (a.outside_pos _ _).le]
  let d := ENNReal.ofReal (a.outside v y)
  let m := ENNReal.ofReal |G (a.fix v y x)|
  let w := ENNReal.ofReal |K (a.initial (a.fix v y x))|
  change d * j * m * t ≤ B y * (w * (j * t))
  rw [mul_right_comm d j m, mul_assoc (d * m), ← mul_assoc (B y)]
  exact h

theorem variation {G : a.Path → ℝ} (hg : Measurable G)
    (hi : a.Invariant fun x => ENNReal.ofReal |G x|)
    {K : Config p → ℝ} (hk : Measurable K) {v : Config n} {B : a.Record → ℝ≥0∞}
    (hb : a.Dominated G v B K)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    (∫⁻ V, ENNReal.ofReal (f V) ∂Exterior.variation (region R z) (a.project G) v) ≤
      ∫⁻ y, B y * ∫⁻ U, ENNReal.ofReal (a.pull v y f U)
        ∂Exterior.variation (region R u) K (a.boundary v y) :=
  (a.compare_project hg hi hf v).trans (a.cost_bound hk hb hf)
/-- Finiteness of the exterior comparison and a uniform incoming
interior mass ensure integrability before projection. -/
theorem integrable {G : a.Path → ℝ} (hg : Measurable G)
    (hi : a.Invariant fun x => ENNReal.ofReal |G x|)
    {K : Config p → ℝ} (hk : Measurable K) {v : Config n} {B : a.Record → ℝ≥0∞}
    (hb : a.Dominated G v B K) (hB : (∫⁻ y, B y) < ∞)
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hK : ∀ e, Exterior.variation (region R u) K e Set.univ ≤ M) :
    Integrable fun x : a.Path =>
      let q := (pinned (region R z) v x.1,x.2)
      a.likelihood q * G q := by
  let f : Config n → ℝ := fun _ => 1
  have ht : Test (orbit (region R z)) f :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ _ => rfl⟩
  have H := (a.simultaneous v _ (a.measurable_cost hg ht.measurable)
    (a.invariant_cost hi ht)).le.trans (a.cost_bound hk hb ht)
  have he : (∫⁻ y, B y * ∫⁻ U, ENNReal.ofReal (a.pull v y f U)
      ∂Exterior.variation (region R u) K (a.boundary v y)) < ∞ := by
    refine lt_of_le_of_lt (b := ∫⁻ y, B y * M) (lintegral_mono fun y => ?_) ?_
    · simp only [f,pull_one,ENNReal.ofReal_one,lintegral_const,one_mul]
      exact mul_le_mul_right (hK _) _
    rw [lintegral_mul_const' _ _ hM]
    exact ENNReal.mul_lt_top hB (lt_top_iff_ne_top.mpr hM)
  refine ⟨((a.measurable_likelihood.mul hg).comp
    (((pinned (region R z) v).continuous.measurable.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable, ?_⟩
  have h := H.trans_lt he
  unfold HasFiniteIntegral
  simp only [cost,f,ENNReal.ofReal_one,mul_one] at h
  simp only [enorm_mul,Real.enorm_eq_ofReal (a.likelihood_pos _).le,Real.enorm_eq_ofReal_abs]
  exact h

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube.Layers
