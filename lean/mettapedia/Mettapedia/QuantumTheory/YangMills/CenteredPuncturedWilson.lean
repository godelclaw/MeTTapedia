import Mettapedia.QuantumTheory.YangMills.CenteredHistoryVariation

/-!
# Punctured Wilson histories

A group of centered integrations may start from the generated density
of any preceding Wilson schedule. We disintegrate at a fixed terminal
exterior and identify the complete weighting of the exterior sections.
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

variable [hp : ∀ i, NeZero (p i)]

/-- Agreement with a schedule of spatially constant concentrations. -/
def Uses : ∀ {n : Axis → ℕ} {z : Box n}, Layers R u z → Schedule → Prop
  | _, _, .start, b => b = []
  | _, _, @add _ _ _ n _ k o _ _ s a, b =>
    ∃ t c, b = (k,t)::c ∧ s = (fun _ => t) ∧ a.Uses c

variable (a : Layers R u z) (β : ℝ) (prior : Schedule)

def incoming (x : a.Path) := evolve β p prior (a.initial x)

theorem measurable_incoming : Measurable (a.incoming β prior) :=
  (evolve β p prior).continuous.measurable.comp a.measurable_initial

omit hn in
theorem incoming_gauge : a.Invariant fun x => ENNReal.ofReal |a.incoming β prior x| := by
  intro g _ x
  simp only [incoming,initial_gauge,evolve_gauge]

/-- Equality at every retained field, without requiring the incoming
Wilson density to be normalized. -/
theorem integrate {b : Schedule} (h : a.Uses b) (v : Config n) :
    (∫⁻ t, ENNReal.ofReal (a.likelihood (v,t)) *
      ENNReal.ofReal (a.incoming β prior (v,t))) =
        ENNReal.ofReal (evolve β n (b ++ prior) v) := by
  revert hn
  induction a generalizing b with
  | start =>
    intro hn
    obtain rfl : b = [] := h
    simp only [List.nil_append,likelihood,incoming,initial,ENNReal.ofReal_one,one_mul,
      lintegral_const,measure_univ,mul_one]
  | @add n _ k o A r s a ih =>
    intro hn
    obtain ⟨t,c,rfl,rfl,hc⟩ := h
    let K (U : Config (dilate k n)) := restricted k n (fun _ => t) univ (v,U)
    let W := evolve β (dilate k n) (c ++ prior)
    have he : evolve β n (((k,t)::c) ++ prior) v = ∫ U, W U * K U := by
      rw [List.cons_append,evolve,← update_one,update_apply]
      simp only [ContinuousMap.one_apply,mul_one]
      rfl
    have hi : Integrable fun U => W U * K U := by
      by_contra hu
      exact (evolve_pos β n _ v).ne' (he.trans (integral_undef hu))
    let l := add A r (fun _ => t) a
    let F (x : a.Path) :=
      ENNReal.ofReal (l.likelihood (v,x)) * ENNReal.ofReal (l.incoming β prior (v,x))
    have hm : Measurable F := (l.measurable_likelihood.ennreal_ofReal.mul
      (l.measurable_incoming β prior).ennreal_ofReal).comp (measurable_const.prodMk measurable_id)
    rw [he,ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun U => mul_nonneg (evolve_pos _ _ _ _).le (restrict_pos _ _ _).le)]
    refine (lintegral_prod (μ := volume) (ν := volume) F hm.aemeasurable).trans
      (lintegral_congr fun U => ?_)
    change (∫⁻ x, ENNReal.ofReal (K U * a.likelihood (U,x)) *
      ENNReal.ofReal (a.incoming β prior (U,x))) = ENNReal.ofReal (W U * K U)
    have hk : 0 ≤ K U := (restrict_pos _ _ _).le
    simp only [ENNReal.ofReal_mul hk,mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ih hc U,mul_comm,
      ENNReal.ofReal_mul (evolve_pos _ _ _ _).le]

theorem project_evolve {b : Schedule} (h : a.Uses b) (v : Config n) :
    a.project (a.incoming β prior) v = evolve β n (b ++ prior) v := by
  unfold project
  have hn' (t) : 0 ≤ a.likelihood (v,t) * a.incoming β prior (v,t) :=
    mul_nonneg (a.likelihood_pos _).le (evolve_pos _ _ _ _).le
  have hm := (a.measurable_likelihood.mul (a.measurable_incoming β prior)).comp
    ((measurable_const (a := v)).prodMk measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn') hm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_mul (a.likelihood_pos _).le]
  rw [a.integrate β prior h v, ENNReal.toReal_ofReal (evolve_pos _ _ _ _).le]

/-- The joint weight of the input and an output test at the fixed
terminal exterior. -/
theorem marginal {b : Schedule} (h : a.Uses b) (v : Config n)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    (∫⁻ X, let V := pinned (region R z) v X
           ENNReal.ofReal (evolve β n (b ++ prior) V) * ENNReal.ofReal (f V)) =
    ∫⁻ y, ENNReal.ofReal (a.outside v y) *
      ∫⁻ X, let U := pinned (region R u) (a.boundary v y) X
            ENNReal.ofReal (evolve β p prior U) * ENNReal.ofReal (a.pull v y f U) := by
  let G := a.incoming β prior
  let C := a.cost G f
  have hc : Measurable C := a.measurable_cost (a.measurable_incoming β prior) hf.measurable
  let J (x : a.Path) := C (pinned (region R z) v x.1,x.2)
  have hj : Measurable J :=
    hc.comp (((pinned (region R z) v).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  refine Eq.trans ?_ ((a.simultaneous v C hc (a.invariant_cost (a.incoming_gauge β prior) hf)).trans ?_)
  · refine Eq.trans ?_ (lintegral_prod (μ := volume) (ν := volume) J hj.aemeasurable).symm
    refine lintegral_congr fun X => ?_
    let V := pinned (region R z) v X
    dsimp only [J,C,cost]
    rw [← a.integrate β prior h V, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun t => by
      rw [abs_of_pos (show 0 < G (V,t) from evolve_pos _ _ _ _)]
  · refine lintegral_congr fun y => ?_
    refine Eq.trans ?_ (congrArg (fun q => ENNReal.ofReal (a.outside v y) * q)
      (a.forward v y (evolve β p prior).continuous.measurable.ennreal_ofReal hf))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    dsimp only [C,cost]
    rw [a.split, ENNReal.ofReal_mul (a.outside_pos _ _).le,
      abs_of_pos (show 0 < G (a.fix v y x) from evolve_pos _ _ _ _)]
    rw [mul_right_comm _ _ (ENNReal.ofReal (G _)), mul_assoc, mul_assoc]
    rfl

omit hp in
private theorem fixed {W : C(Config n,ℝ)} (hw : ∀ U, 0 < W U) (v : Config n)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    (∫⁻ X, let V := pinned (region R z) v X
           ENNReal.ofReal (W V) * ENNReal.ofReal (f V)) =
      ENNReal.ofReal (Exterior.mass (region R z) W v) *
        ENNReal.ofReal (∫ U, f U ∂interior (region R z) W v) := by
  let P := region R z
  let V := pinned P v
  have hw' : Integrable fun X => W (V X) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (W.continuous.comp V.continuous)
  have hi : Integrable fun X => W (V X) * f (V X) := by
    refine hw'.mono (((W.continuous.measurable.mul hf.measurable).comp
      V.continuous.measurable).aestronglyMeasurable) (ae_of_all _ fun X => ?_)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (hw _),abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (hw _).le (hf.le _)
  have hpos := mass_pos hw P v
  rw [interior_integral P hw v hf.measurable,← ENNReal.ofReal_mul hpos.le,
    mul_div_cancel₀ _ hpos.ne']
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun X => mul_nonneg (hw _).le (hf.nonneg _))).symm
  exact lintegral_congr fun X => (ENNReal.ofReal_mul (hw (V X)).le).symm

/-- At every held exterior the mixing weight of an exterior record
is the exterior likelihood times its initial mass, divided by the
terminal mass. The inner expectation uses the initial conditional law
followed by all forward draws on the same record. -/
theorem disintegrate {b : Schedule} (h : a.Uses b) (v : Config n)
    {f : Config n → ℝ} (hf : Test (orbit (region R z)) f) :
    ENNReal.ofReal (Exterior.mass (region R z) (evolve β n (b ++ prior)) v) *
      ENNReal.ofReal (∫ V, f V ∂interior (region R z) (evolve β n (b ++ prior)) v) =
    ∫⁻ y, ENNReal.ofReal (a.outside v y) *
      ENNReal.ofReal (Exterior.mass (region R u) (evolve β p prior) (a.boundary v y)) *
      ENNReal.ofReal (∫ U, a.pull v y f U
        ∂interior (region R u) (evolve β p prior) (a.boundary v y)) := by
  rw [← fixed (evolve_pos _ _ _) v hf,a.marginal β prior h v hf]
  refine lintegral_congr fun y => ?_
  rw [fixed (evolve_pos _ _ _) _ (a.pull_test v y hf), mul_assoc]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube.Layers
