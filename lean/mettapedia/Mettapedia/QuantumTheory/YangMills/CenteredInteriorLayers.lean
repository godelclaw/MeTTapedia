import Mettapedia.QuantumTheory.YangMills.CenteredExteriorSections

/-!
# The two factors of the centered history kernel

On a complete exterior record the joint likelihood splits into the
exterior factor and a normalized forward process for the other links.
This applies to a spatially varying precision at every step.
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

def initial : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), a.Path → Config p
  | _, _, .start, x => x.1
  | _, _, @add _ _ _ n _ k o _ _ _ a, x => a.initial x.2

def boundary : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), Config n → a.Record → Config p
  | _, _, .start, v, _ => v
  | _, _, @add _ _ _ n _ k o A r _ a, _, y => a.boundary (A.sectionMap r y.1) y.2

def likelihood : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), a.Path → ℝ
  | _, _, .start, _ => 1
  | _, _, @add _ _ _ n _ k o _ _ s a, x =>
    restricted k n s univ (x.1,x.2.1) * a.likelihood x.2

def outside : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), Config n → a.Record → ℝ
  | _, _, .start, _, _ => 1
  | _, _, @add _ _ _ n _ k o A r s a, v, y =>
    restricted k n s (links R (parent k n o)) (v,A.sectionMap r y.1) *
      a.outside (A.sectionMap r y.1) y.2

def inside : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), a.Record → a.Path → ℝ
  | _, _, .start, _, _ => 1
  | _, _, @add _ _ _ n _ k o A r s a, y, x =>
    restricted k n s (links R (parent k n o))ᶜ
      (x.1,pinned (region R o) (A.sectionMap r y.1) x.2.1) *
        a.inside y.2 x.2

def pull : ∀ {n : Axis → ℕ} {z : Box n} (a : Layers R u z), Config n → a.Record →
    (Config n → ℝ) → Config p → ℝ
  | _, _, .start, _, _, f => f
  | _, _, @add _ _ _ n _ k o A r s a, v, y, f =>
    a.pull (A.sectionMap r y.1) y.2 ((draw k s (region R (parent k n o)) v).pull f)

omit hn in
theorem initial_gauge (a : Layers R u z) (g : Box p → SU2) (x : a.Path) :
    a.initial (a.act g x) = gauge (unit p) g (a.initial x) := by
  induction a with
  | start => rfl
  | add A r s a ih => exact ih x.2

omit hn in
theorem likelihood_gauge (a : Layers R u z) (g : Box p → SU2) (x : a.Path) :
    a.likelihood (a.act g x) = a.likelihood x := by
  induction a with
  | start => rfl
  | @add n _ k o A r s a ih =>
    exact congrArg₂ (· * ·) (gauge_restricted s univ (a.frame g) x.1 x.2.1) (ih x.2)

omit hn in
theorem likelihood_pos (a : Layers R u z) (x : a.Path) : 0 < a.likelihood x := by
  induction a with
  | start => exact zero_lt_one
  | add A r s a ih => exact mul_pos (restrict_pos _ _ _) (ih x.2)

omit hn in
theorem inside_pos (a : Layers R u z) (y : a.Record) (x : a.Path) : 0 < a.inside y x := by
  induction a with
  | start => exact zero_lt_one
  | add A r s a ih => exact mul_pos (restrict_pos _ _ _) (ih y.2 x.2)

omit hn in
theorem outside_pos (a : Layers R u z) (v : Config n) (y : a.Record) : 0 < a.outside v y := by
  induction a with
  | start => exact zero_lt_one
  | add A r s a ih => exact mul_pos (restrict_pos _ _ _) (ih _ y.2)

theorem split (a : Layers R u z) (v : Config n) (y : a.Record) (x : a.Path) :
    a.likelihood (a.fix v y x) = a.outside v y * a.inside y x := by
  revert hn
  induction a with
  | start => intro hn; exact (one_mul _).symm
  | @add n _ k o A r s a ih =>
    intro hn
    let V := A.sectionMap r y.1
    let U := pinned (region R o) V x.2.1
    let L := links R (parent k n o)
    have he : restricted k n s L (v,U) = restricted k n s L (v,V) :=
      restrict_local (region_map k R o) s _ _ _ _ (fun _ _ => rfl)
        (pin_agree (region R o) _ _)
    change restricted k n s univ (pin L v x.1,U) * a.likelihood (a.fix V y.2 x.2) =
      (restricted k n s L (v,V) * a.outside V y.2) *
      (restricted k n s Lᶜ (x.1,U) * a.inside y.2 x.2)
    rw [pin_factor,he,ih V y.2 x.2,mul_mul_mul_comm]

theorem measurable_likelihood (a : Layers R u z) : Measurable a.likelihood := by
  revert hn
  induction a with
  | start => intro hn; exact measurable_const
  | @add n _ k o A r s a ih =>
    intro hn
    exact (((restricted k n s univ).continuous.measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (ih.comp measurable_snd))

theorem measurable_inside (a : Layers R u z) (y : a.Record) : Measurable (a.inside y) := by
  revert hn
  induction a with
  | start => intro hn; exact measurable_const
  | @add n _ k o A r s a ih =>
    intro hn
    let V := A.sectionMap r y.1
    exact (((restricted k n s (links R (parent k n o))ᶜ).continuous.measurable.comp
      (measurable_fst.prodMk ((pinned (region R o) V).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)))).mul
          ((ih y.2).comp measurable_snd))

theorem measurable_initial (a : Layers R u z) : Measurable a.initial := by
  revert hn
  induction a with
  | start => intro hn; exact measurable_fst
  | add A r s a ih => intro hn; exact ih.comp measurable_snd

omit hn in
theorem pull_test (a : Layers R u z) (v : Config n) (y : a.Record)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    Test (orbit (region R u)) (a.pull v y f) := by
  induction a with
  | start => exact hf
  | @add n _ k o A r s a ih =>
    exact ih _ y.2 ((draw _ _ _ v).pull_test (draw_respects (region_map k R o) s v) hf)

private theorem draw_value {k : ℕ} (s : Box n × Axis → ℝ)
    {P : Set (Box n)} (v : Config n) (U : Config (dilate k n))
    {f : Config n → ℝ} (hf : Test (orbit P) f) :
    (∫⁻ V, ENNReal.ofReal (restricted k n s (kept P)ᶜ (V,U)) *
      ENNReal.ofReal (f (pinned P v V))) =
      ENNReal.ofReal ((draw k s P v).pull f U) := by
  let J := draw k s P v
  have hh : Integrable fun V => J.weight (U,V) * f (J.out (U,V)) := by
    refine (J.integrable U).mono'
      (((J.density.mul (hf.measurable.comp J.endpoint)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ fun V => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (J.nonneg _),abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (J.nonneg _) (hf.le _)
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hh
    (ae_of_all _ fun V => mul_nonneg (J.nonneg _) (hf.nonneg _))).symm
  exact lintegral_congr fun V => (ENNReal.ofReal_mul (J.nonneg (U,V))).symm

/-- After fixing the entire exterior, sampling all the interior fields
amounts to one initial integral and the consecutive normalized draws.
The initial weight may be unbounded. -/
theorem forward [hp : ∀ i, NeZero (p i)] (a : Layers R u z) (v : Config n)
    (y : a.Record) {K : Config p → ℝ≥0∞} (hk : Measurable K)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    (∫⁻ x : a.Path, K (a.initial (a.fix v y x)) *
        (ENNReal.ofReal (a.inside y x) * ENNReal.ofReal (f (pinned (region R z) v x.1)))) =
    ∫⁻ X, let U := pinned (region R u) (a.boundary v y) X
          K U * ENNReal.ofReal (a.pull v y f U) := by
  revert hn
  induction a with
  | start =>
    intro hn
    let V := pinned (region R u) v
    let W (b : Config p × (start (R := R) (u := u)).earlier.Space) := K (V b.1) * ENNReal.ofReal (f (V b.1))
    have hw : Measurable W :=
      (hk.mul hf.measurable.ennreal_ofReal).comp (V.continuous.measurable.comp measurable_fst)
    simp only [inside, ENNReal.ofReal_one, one_mul]
    refine (lintegral_prod (μ := volume) (ν := volume) W hw.aemeasurable).trans ?_
    simp only [W,lintegral_const,measure_univ,mul_one]
    rfl
  | @add n _ k o A r s a ih =>
    intro hn
    let P := region R (parent k n o)
    let e := A.sectionMap r y.1
    let J := draw k s P v
    let W (b : Config n × a.Path) :=
      K (a.initial (a.fix e y.2 b.2)) *
        (ENNReal.ofReal (restricted k n s (kept P)ᶜ (b.1,pinned (region R o) e b.2.1) *
          a.inside y.2 b.2) * ENNReal.ofReal (f (pinned P v b.1)))
    have hw : Measurable W :=
      ((hk.comp a.measurable_initial).comp
        ((a.measurable_fix e).comp (measurable_const.prodMk measurable_snd))).mul
      (((((restricted k n s _).continuous.measurable.comp
        (measurable_fst.prodMk ((pinned _ e).continuous.measurable.comp
          (measurable_fst.comp measurable_snd)))).mul
            ((a.measurable_inside y.2).comp measurable_snd)).ennreal_ofReal).mul
          (hf.measurable.ennreal_ofReal.comp
            ((pinned P v).continuous.measurable.comp measurable_fst)))
    have ht := J.pull_test (draw_respects (region_map k R o) s v) hf
    refine (lintegral_prod_symm (μ := volume) (ν := volume) W hw.aemeasurable).trans
      (Eq.trans ?_ (ih e y.2 ht))
    refine lintegral_congr fun x => ?_
    let U := pinned (region R o) e x.1
    have hu := (restricted k n s (kept P)ᶜ).continuous.measurable.comp
      (measurable_id.prodMk (measurable_const (a := U)))
    have hm : Measurable (fun V => ENNReal.ofReal (restricted k n s (kept P)ᶜ (V,U)) *
        ENNReal.ofReal (f (pinned P v V))) :=
      hu.ennreal_ofReal.mul (hf.measurable.ennreal_ofReal.comp (pinned P v).continuous.measurable)
    have hma : Measurable (fun V => ENNReal.ofReal (a.inside y.2 x) *
        (ENNReal.ofReal (restricted k n s (kept P)ᶜ (V,U)) *
        ENNReal.ofReal (f (pinned P v V)))) := measurable_const.mul hm
    rw [← draw_value s v U hf, ← lintegral_const_mul _ hm,
      ← lintegral_const_mul _ hma]
    refine lintegral_congr fun V => ?_
    dsimp only [W,Pi.mul_apply,Function.comp_apply]
    rw [ENNReal.ofReal_mul (restrict_pos _ _ _).le,mul_comm _ (ENNReal.ofReal (a.inside y.2 x)),
      mul_assoc]

omit hn in
theorem pull_one (a : Layers R u z) (v : Config n) (y : a.Record) :
    a.pull v y (fun _ => 1) = fun _ => 1 := by
  induction a with
  | start => rfl
  | @add n _ k o A r s a ih =>
    let J := draw k s (region R (parent k n o)) v
    have H : J.pull (fun _ => 1) = fun _ => 1 := by
      funext U
      simpa only [Draw.pull,mul_one] using J.one U
    change a.pull (A.sectionMap r y.1) y.2 (J.pull (fun _ => 1)) = _
    rw [H]
    exact ih _ _

theorem normalized [hp : ∀ i, NeZero (p i)] (a : Layers R u z) (y : a.Record) :
    (∫⁻ x, ENNReal.ofReal (a.inside y x)) = 1 := by
  have ht : Test (orbit (region R z)) (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ _ => rfl⟩
  have h := a.forward 1 y (measurable_const (a := (1 : ℝ≥0∞))) ht
  simp only [pull_one, ENNReal.ofReal_one, one_mul, mul_one, lintegral_const, measure_univ] at h
  exact h

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube.Layers
