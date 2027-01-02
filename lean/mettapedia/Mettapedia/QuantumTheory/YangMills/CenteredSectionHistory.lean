import Mettapedia.QuantumTheory.YangMills.CenteredSectionChange

/-!
# Gauge changes on an entire centered history

The coordinates of a finite history carry product probability Haar.
Conditioning on the final field reweights this product by the ordered
kernel factors and the input density, divided by the actual generated
density. Changing the tree orderings gives a triangular coupling of
these laws. The rotations inherited from coarser layers enter by
multiplication and do not amplify each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound Exterior
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory.GaugeIntegration

/-- Orderings of the four axes, independently specified at every cell. -/
def Trees : (Axis → ℕ) → Schedule → Type
  | _, [] => Unit
  | n, (k,_) :: a => (Box n → Rank) × Trees (dilate k n) a

namespace Trees

structure Reference where
  Space : Type
  [vol : MeasureSpace Space]
  [prob : IsProbabilityMeasure (volume : Measure Space)]

attribute [instance] Reference.vol Reference.prob

def Reference.cons (Y : Type) [MeasureSpace Y] [IsProbabilityMeasure (volume : Measure Y)]
    (R : Reference) : Reference where
  Space := Y × R.Space

def reference : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) → Trees n a → Reference
  | _, _, [], _ =>
    { Space := Unit
      prob := (inferInstance : IsProbabilityMeasure (Measure.dirac (PUnit.unit : Unit))) }
  | n, _, (k,_) :: a, r =>
    Reference.cons (Free k r.1 → SU2) (reference (dilate k n) a r.2)

abbrev Inputs {n : Axis → ℕ} [∀ i, NeZero (n i)] {a : Schedule} (r : Trees n a) :=
  (reference n a r).Space

/-- Coordinates are transformed in reverse chronological order. -/
def couple : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r t : Trees n a) → (Box n → SU2) → Inputs r → Inputs t
  | _, _, [], _, _, _, y => y
  | n, _, (k,_) :: a, r, t, g, y =>
    (change k r.1 t.1 g y.1, couple (dilate k n) a r.2 t.2
      (compensate k r.1 t.1 g y.1) y.2)

/-- The joint weight of the whole history on the free sections.
The incoming law may already have undergone any preceding schedule. -/
def history (β : ℝ) (p : Schedule) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r : Trees n a) → Field (Box n) SU2 → Inputs r → ℝ
  | n, _, [], _, V, _ => evolve β n p V
  | n, _, (k,s) :: a, r, V, y =>
    let U := (forest k r.1).fix y.1
    (rectangle k n).density s (V,U) * history β p (dilate k n) a r.2 U y.2

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {a : Schedule}

theorem history_couple (β : ℝ) (p : Schedule) (r t : Trees n a) (g : Box n → SU2)
    (V : Field (Box n) SU2) (y : Inputs r) :
    history β p n a t (gauge (unit _) g V) (couple n a r t g y) = history β p n a r V y := by
  induction a generalizing n with
  | nil => exact evolve_gauge β n p g V
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    simp only [couple,history]
    rw [density_change,change_field,ih]

theorem measurable_couple (r t : Trees n a) :
    Measurable (Function.uncurry (couple n a r t)) := by
  induction a generalizing n with
  | nil => exact measurable_snd
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    have hm : Measurable fun z : (Box n → SU2) × ((Free k r.1 → SU2) × Inputs r.2) => change k r.1 t.1 z.1 z.2.1 := by
      have hh := (preserving_retag k r.1 t.1).measurable
      unfold change
      fun_prop
    have hc : Measurable fun z : (Box n → SU2) × ((Free k r.1 → SU2) × Inputs r.2) => compensate k r.1 t.1 z.1 z.2.1 := by
      unfold compensate frame
      fun_prop
    have h := (ih r.2 t.2).comp (hc.prodMk (measurable_snd.comp measurable_snd))
    exact hm.prodMk h

theorem preserving_couple (r t : Trees n a) (g : Box n → SU2) :
    MeasurePreserving (couple n a r t g) volume volume := by
  induction a generalizing n with
  | nil => exact MeasurePreserving.id _
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    let f (y : Free k r.1 → SU2) := compensate k r.1 t.1 g y
    have hc : Measurable f := by unfold f compensate frame; fun_prop
    have he := (measurable_couple r.2 t.2).comp
      ((hc.comp measurable_fst).prodMk (measurable_snd (β := Inputs r.2)))
    exact (preserving_change k r.1 t.1 g).skew_product
      (g := fun y => couple (dilate k n) a r.2 t.2 (f y))
      (μc := volume) (μd := volume) he
      (Filter.Eventually.of_forall fun y => (ih r.2 t.2 (f y)).map_eq)

theorem measurable_history (β : ℝ) (p : Schedule) (r : Trees n a) :
    Measurable (Function.uncurry (history β p n a r)) := by
  induction a generalizing n with
  | nil => exact (evolve β n p).continuous.measurable.comp measurable_fst
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    have hu : Measurable (fun z : Field (Box n) SU2 × ((Free k r.1 → SU2) × Inputs r.2) =>
        (forest k r.1).fix z.2.1) :=
      (forest k r.1).measurable_fix.comp (measurable_fst.comp measurable_snd)
    exact ((rectangle k n).density s).continuous.measurable.comp
      (measurable_fst.prodMk hu) |>.mul
      ((ih r.2).comp (hu.prodMk (measurable_snd.comp measurable_snd)))

theorem history_pos (β : ℝ) (p : Schedule) (r : Trees n a)
    (V : Field (Box n) SU2) (y : Inputs r) : 0 < history β p n a r V y := by
  induction a generalizing n with
  | nil => exact evolve_pos β n p V
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    exact mul_pos ((rectangle k n).density_pos s _) (ih r.2 _ y.2)

theorem mass (β : ℝ) (p : Schedule) (r : Trees n a) (V : Field (Box n) SU2) :
    (∫⁻ y, ENNReal.ofReal (history β p n a r V y)) = ENNReal.ofReal (evolve β n (a++p) V) := by
  induction a generalizing n with
  | nil =>
    simp only [history,List.nil_append,lintegral_const,measure_univ,mul_one]
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    let B := rectangle k n
    let T := forest k r.1
    let H (z : (Free k r.1 → SU2) × Inputs r.2) := ENNReal.ofReal (history β p n ((k,s)::a) r V z)
    have hm : Measurable H := ((measurable_history β p r).comp
      (measurable_const (a := V) |>.prodMk measurable_id)).ennreal_ofReal
    have hu := lintegral_prod (μ := volume) (ν := volume) H hm.aemeasurable
    let f := fun y => evolve β (dilate k n) (a++p) (T.fix y) * B.density s (V,T.fix y)
    have he : evolve β n ((k,s)::(a++p)) V = ∫ y, f y := evolve_fixed k r.1 β s (a++p) V
    have hf : Integrable f := by
      by_contra hn
      exact (evolve_pos β n _ V).ne' (he.trans (integral_undef hn))
    have hj : ∀ y, 0 ≤ f y := fun y =>
      mul_nonneg (evolve_pos β (dilate k n) _ _).le (B.density_pos _ _).le
    rw [List.cons_append,he,ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hj)]
    refine hu.trans (lintegral_congr fun y => ?_)
    dsimp only [H,f,T,B]
    simp only [history,ENNReal.ofReal_mul ((rectangle k n).density_pos _ _).le,
      ENNReal.ofReal_mul (evolve_pos _ _ _ _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ih, mul_comm]

def ratio (β : ℝ) (p : Schedule) (r : Trees n a) (V : Field (Box n) SU2) (y : Inputs r) :=
  (ENNReal.ofReal (evolve β n (a++p) V))⁻¹ * ENNReal.ofReal (history β p n a r V y)

theorem measurable_ratio (β : ℝ) (p : Schedule) (r : Trees n a) (V : Field (Box n) SU2) :
    Measurable (ratio β p r V) :=
  measurable_const.mul (((measurable_history β p r).comp
    ((measurable_const (a := V)).prodMk measurable_id)).ennreal_ofReal)

def conditional (β : ℝ) (p : Schedule) (r : Trees n a) (V : Field (Box n) SU2) :
    Measure (Inputs r) :=
  volume.withDensity (ratio β p r V)

instance conditional_prob (β : ℝ) (p : Schedule) (r : Trees n a) (V : Field (Box n) SU2) :
    IsProbabilityMeasure (conditional β p r V) where
  measure_univ := by
    have hm : Measurable (fun y => ENNReal.ofReal (history β p n a r V y)) :=
      ((measurable_history β p r).comp
        ((measurable_const (a := V)).prodMk measurable_id)).ennreal_ofReal
    rw [conditional, withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    unfold ratio
    rw [lintegral_const_mul _ hm,mass,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (evolve_pos _ _ _ _)).ne'
        ENNReal.ofReal_ne_top]

theorem conditional_couple (β : ℝ) (p : Schedule) (r t : Trees n a) (g : Box n → SU2)
    (V : Field (Box n) SU2) :
    MeasurePreserving (couple n a r t g) (conditional β p r V)
      (conditional β p t (gauge (unit _) g V)) := by
  have hc := preserving_couple r t g
  refine ⟨hc.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hc.measurable hS,conditional,conditional,
    withDensity_apply _ (hc.measurable hS),withDensity_apply _ hS,
    ← lintegral_indicator (hc.measurable hS),← lintegral_indicator hS,
    ← hc.lintegral_comp ((measurable_ratio β p t _).indicator hS)]
  refine lintegral_congr fun y => ?_
  simp only [Set.indicator,Set.mem_preimage,ratio,history_couple,evolve_gauge]

/-- Uniform chord control in the actual link fields, including every
intermediate configuration. -/
def Within (d : ℝ) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r : Trees n a) → Inputs r → Inputs r → Prop
  | _, _, [], _, _, _ => True
  | n, _, (k,_) :: a, r, y, w =>
    (∀ l, gap ((forest k r.1).fix y.1 l) ((forest k r.1).fix w.1 l) ≤ d) ∧
    Within d (dilate k n) a r.2 y.2 w.2

omit [∀ i, NeZero (n i)] in
private theorem gauge_gap {U W : Field (Box n) SU2} {g h : Box n → SU2}
    {d R : ℝ} (hu : ∀ l, gap (U l) (W l) ≤ d) (hg : ∀ z, gap (g z) (h z) ≤ R)
    (l : Box n × Axis) :
    gap (gauge (unit _) g U l) (gauge (unit _) h W l) ≤ d + 2 * R := by
  let z := l.1 + unit n l.2
  have he : gap (g z)⁻¹ (h z)⁻¹ ≤ R := by
    rw [← left (g z),mul_inv_cancel,← right _ _ (h z),one_mul,mul_assoc,inv_mul_cancel,
      mul_one,CenteredTileBound.symm]
    exact hg z
  have hn := (gap_mul (g l.1) (U l) (h l.1) (W l)).trans (add_le_add (hg l.1) (hu l))
  have hc := (gap_mul (g l.1 * U l) (g z)⁻¹ (h l.1 * W l) (h z)⁻¹).trans (add_le_add hn he)
  rw [show R + d + R = d + 2 * R by ring] at hc
  exact hc

/-- The total amplification is at most one plus eight times the sum
of the cell radii at fixed terminal frame. In particular it grows at
most linearly with depth for the ternary schedule. -/
theorem couple_distortion (r t : Trees n a) {d R : ℝ} (hd : 0 ≤ d)
    {g h : Box n → SU2} (hg : ∀ z, gap (g z) (h z) ≤ R)
    {y w : Inputs r} (hy : Within d n a r y w) :
    Within (d + 2*(R + 4*((a.map Prod.fst).sum:ℝ)*d)) n a t
      (couple n a r t g y) (couple n a r t h w) := by
  induction a generalizing n R with
  | nil => trivial
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    rw [Within] at hy
    have hh (z) :
        gap (compensate k r.1 t.1 g y.1 z) (compensate k r.1 t.1 h w.1 z) ≤ R + 4*k*d :=
      (compensate_gap k r.1 t.1 g h y.1 w.1 hd hy.1 z).trans (add_le_add_left (hg _) _)
    simp only [couple, Within,List.map_cons,List.sum_cons,Nat.cast_add]
    constructor
    · intro l
      rw [change_field,change_field]
      refine (gauge_gap hy.1 hh l).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · rw [show R + 4*((k:ℝ) + (a.map Prod.fst).sum)*d =
          R + 4*k*d + 4*(a.map Prod.fst).sum*d by ring]
      exact ih r.2 t.2 hh hy.2

/-- The only new sites affected at a step lie in cells with a new
tree or cells inheriting a changed anchor rotation. -/
def descendants (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (r t : Box n → Rank) (O : Set (Box n)) :=
  parent k n ⁻¹' (O ∪ {x | r x ≠ t x})

def Outside : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (r t : Trees n a) → Set (Box n) → Inputs r → Inputs t → Prop
  | _, _, [], _, _, _, _, _ => True
  | n, _, (k,_) :: a, r, t, O, y, w =>
    let P := descendants k r.1 t.1 O
    Agree P ((forest k r.1).fix y.1) ((forest k t.1).fix w.1) ∧
    Outside (dilate k n) a r.2 t.2 P y.2 w.2

theorem couple_outside (r t : Trees n a) {O : Set (Box n)} {g : Box n → SU2}
    (hg : ∀ x ∉ O, g x = 1) (y : Inputs r) :
    Outside n a r t O y (couple n a r t g y) := by
  induction a generalizing n with
  | nil => trivial
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    have hh (z) (hz : z ∉ descendants k r.1 t.1 O) :
        compensate k r.1 t.1 g y.1 z = 1 := by
      have ha := not_or.mp hz
      rw [compensate,Pi.mul_apply,Function.comp_apply,hg _ ha.1,
        frame_away k r.1 t.1 y.1 (not_not.mp ha.2),one_mul]
    simp only [Outside,couple]
    refine ⟨?_,ih r.2 t.2 hh y.2⟩
    intro l hl
    rw [change_field,CenteredWords.gauge,hh _ (not_or.mp hl).1,hh _ (not_or.mp hl).2]
    simp

/-- In particular, changing the coordinates gives exactly the same
integrals of marks off the affected cells. The marks can be bounded
measurable hard tests. For arbitrary marks the Bochner convention applies. -/
theorem conditional_outside (β : ℝ) (p : Schedule) (r t : Trees n a)
    {O : Set (Box n)} {g : Box n → SU2} (hg : ∀ x ∉ O, g x = 1)
    (V : Field (Box n) SU2) (F : Inputs r → ℝ) (H : Inputs t → ℝ) (hm : Measurable H)
    (he : ∀ y w, Outside n a r t O y w → F y = H w) :
    (∫ y, F y ∂conditional β p r V) =
    ∫ w, H w ∂conditional β p t (gauge (unit _) g V) := by
  have hc := conditional_couple β p r t g V
  have ha := integral_map_of_stronglyMeasurable (μ := conditional β p r V)
    hc.measurable hm.stronglyMeasurable
  rw [hc.map_eq] at ha
  exact (integral_congr_ae (ae_of_all _ fun y => he y _ (couple_outside r t hg y))).trans ha.symm

end Trees
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
