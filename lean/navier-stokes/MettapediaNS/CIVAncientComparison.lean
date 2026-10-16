import MettapediaNS.CIVLocalComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vanishing of decaying ancient solutions with partial diffusion

The comparison part of Constantin--Ignatova--Vicol, arXiv:2609.20803v2,
Lemma 3.3 applies at almost every initial time. To use decay in the remote
past, initial times must also belong to that full-measure set. Positive-
measure early intervals supply such times; countable exhaustion covers
the entire ancient domain.

The consumer below derives comparison from the actual weak equation and
locally bounded chosen Lipschitz representatives. It does not assume
monotonicity of the solution's essential bound. The passage from Sobolev
data to these representatives is a separate hypothesis adapter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAncientComparison

open Set Filter Function MeasureTheory
open CIVWeakTimeEquation CIVLocalComparison
open scoped Topology NNReal

section TimeArgument

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private theorem small_on_interval {q : ℝ → E → ℝ} {T a b ε : ℝ}
    (hab : a < b) (hbT : b < T) (hε : 0 < ε)
    (hcomp : ∀ a b : ℝ, a < b → b < T →
      ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ x ∂μ, |q s x| ≤ M) →
        ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M)
    (hpast : ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ x ∂μ, |q s x| ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x ∂μ, |q t x| ≤ ε := by
  obtain ⟨c, hc⟩ := hpast
  let α := min (a - 1) (c - 1)
  have hαa : α ≤ a - 1 := min_le_left _ _
  have hαc : α ≤ c - 1 := min_le_right _ _
  have hJab : Ioo α (α + 1 / 2) ⊆ Icc α b := by
    intro s hs
    exact ⟨hs.1.le, by linarith [hs.2]⟩
  have hJc : Ioo α (α + 1 / 2) ⊆ Iio c := by
    intro s hs
    change s < c
    linarith [hs.2]
  have hgood := ae_restrict_of_ae_restrict_of_subset hJab (hcomp α b (by linarith) hbT)
  have hsmall := ae_restrict_of_ae_restrict_of_subset hJc hc
  have hpositive : volume (Ioo α (α + 1 / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨s, hs, hcs, hss⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpositive (hgood.and hsmall)
  exact ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_left (show s ≤ a by linarith [hs.2])) (hcs ε hε.le hss)

/-- Compact-interval comparison and uniform smallness in the remote past
force vanishing on the whole ancient domain. This time argument is shared
by the chosen-field and Sobolev-data PDE consumers. -/
theorem ancient_zero_of_comparison {q : ℝ → E → ℝ} {T : ℝ}
    (hcomp : ∀ a b : ℝ, a < b → b < T →
      ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ x ∂μ, |q s x| ≤ M) →
        ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M)
    (hpast : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ x ∂μ, |q s x| ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0 := by
  let a := fun n : ℕ => T - ((n : ℝ) + 2)
  let b := fun n : ℕ => T - 1 / ((n : ℝ) + 2)
  have hab (n : ℕ) : a n < b n := by
    have hh : 1 / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
    dsimp [a, b]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hbT (n : ℕ) : b n < T := by
    dsimp [b]
    exact sub_lt_self _ (by positivity)
  have hcover : (⋃ n : ℕ, Icc (a n) (b n)) = Iio T := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact hn.2.trans_lt (hbT n)
    · intro ht
      have hd : 0 < T - t := sub_pos.mpr ht
      obtain ⟨n, hn⟩ := exists_nat_gt (max (T - t) (1 / (T - t)))
      have hleft := (le_max_left (T - t) (1 / (T - t))).trans_lt hn
      have hright := (le_max_right (T - t) (1 / (T - t))).trans_lt hn
      have hr := (div_lt_iff₀ hd).mp hright
      have hfrac : 1 / ((n : ℝ) + 2) ≤ T - t :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      exact mem_iUnion.mpr ⟨n, ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩⟩
  rw [← hcover, ae_restrict_iUnion_iff]
  intro n
  have hsmall (j : ℕ) := small_on_interval (hab n) (hbT n)
    (by positivity : 0 < 1 / ((j : ℝ) + 1)) hcomp
      (hpast (1 / ((j : ℝ) + 1)) (by positivity))
  filter_upwards [ae_all_iff.2 hsmall] with t ht
  filter_upwards [ae_all_iff.2 ht] with x hx
  have hz : |q t x| ≤ 0 :=
    ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hx)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

/-- Uniform polynomial decay in the remote past supplies arbitrarily
small spatial bounds at almost every sufficiently early time. -/
theorem uniform_past_smallness_of_polynomial_decay {q : ℝ → E → ℝ} {T C κ : ℝ}
    (hκ : 0 < κ)
    (hdecay : ∀ᵐ s ∂volume.restrict (Iio (min (-1) T)), ∀ᵐ x ∂μ,
      |q s x| ≤ C * |s| ^ (-κ)) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ,
      ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ x ∂μ, |q s x| ≤ ε := by
  intro ε hε
  have hlim : Tendsto (fun s : ℝ => C * (-s) ^ (-κ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hκ).comp tendsto_neg_atBot_atTop).const_mul C
  obtain ⟨c, hc⟩ := eventually_atBot.mp (hlim.eventually (gt_mem_nhds hε))
  let k := min c (min (-1) (T - 1))
  have hkC : k ≤ c := min_le_left _ _
  have hkneg : k ≤ -1 := (min_le_right _ _).trans (min_le_left _ _)
  have hkT : k ≤ T - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Iio k ⊆ Iio (min (-1) T) := by
    intro s hs
    change s < k at hs
    exact lt_min (hs.trans_le hkneg) (by linarith)
  refine ⟨k, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdecay,
    ae_restrict_mem measurableSet_Iio] with s hs hsk
  change s < k at hsk
  have hsn : s < 0 := by linarith
  have hsC := hc s (hsk.le.trans hkC)
  filter_upwards [hs] with x hx
  rw [abs_of_neg hsn] at hx
  exact hx.trans hsC.le

end TimeArgument

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Chosen-field version of the local bounds in the comparison lemma.
The constants may vary with the compact time interval. -/
def HasLocalBounds (T : ℝ) (B : ℝ → E → E) (d q : ℝ → E → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → b < T → ∃ L : ℝ≥0, ∃ U P D : ℝ,
    0 ≤ D ∧ 0 ≤ U ∧
    (∀ u ∈ Icc a b, LipschitzWith L (B u)) ∧
    (∀ u ∈ Icc a b, ∀ x, ‖B u x‖ ≤ P) ∧
    (∀ u ∈ Icc a b, ∀ x, |d u x| ≤ D) ∧
    (∀ u ∈ Icc a b, ∀ x, |q u x| ≤ U)

/-- An actual ancient weak solution vanishes when its uniform size tends
to zero in the remote past. Comparison is derived from the equation on
each compact interval, not assumed. -/
theorem weak_ancient_solution_eq_zero {n : ℕ} {V : Fin n → E} {T : ℝ}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn (Iio T) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hlocal : HasLocalBounds T B d q)
    (hpast : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ x ∂μ, |q s x| ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0 := by
  apply ancient_zero_of_comparison ?_ hpast
  intro a b hab hbT
  let δ := (T - b) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hbT)
  have hbδ : b + δ < T := by dsimp [δ]; linarith
  obtain ⟨L, U, P, D, hD, hU, hB, hBb, hdb, hqb⟩ :=
    hlocal (a - δ) (b + δ) (by linarith) hbδ
  have hsub : Ioo (a - δ) (b + δ) ⊆ Iio T := fun _ ht => ht.2.trans hbδ
  exact weak_solution_abs_comparison_local hab hδ (weak_solution_restrict hweak hsub)
    hBm hdm hqm (fun u hu => hB u (Ioo_subset_Icc_self hu))
    (fun u hu => hBb u (Ioo_subset_Icc_self hu))
    (fun u hu => hdb u (Ioo_subset_Icc_self hu))
    (fun u hu => hqb u (Ioo_subset_Icc_self hu)) hD hU

/-- The polynomial past decay in CIV Lemma 3.3 supplies the smallness
needed by the actual ancient-solution comparison. -/
theorem weak_ancient_solution_eq_zero_of_polynomial_decay
    {n : ℕ} {V : Fin n → E} {T C κ : ℝ}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn (Iio T) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hlocal : HasLocalBounds T B d q) (hκ : 0 < κ)
    (hdecay : ∀ᵐ s ∂volume.restrict (Iio (min (-1) T)), ∀ᵐ x ∂μ,
      |q s x| ≤ C * |s| ^ (-κ)) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0 := by
  apply weak_ancient_solution_eq_zero hweak hBm hdm hqm hlocal
  exact uniform_past_smallness_of_polynomial_decay hκ hdecay

omit [BorelSpace E] in
/-- Almost-everywhere ancient vanishing also kills a continuous
representative on any open region where it represents the scalar. -/
theorem continuous_representative_eq_zero {q : ℝ → E → ℝ} {T : ℝ}
    (hqm : Measurable (uncurry q))
    (hz : ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0)
    {O : Set (ℝ × E)} (hO : IsOpen O) (hsub : O ⊆ Iio T ×ˢ univ)
    {F : ℝ × E → ℝ} (hF : ContinuousOn F O)
    (he : F =ᵐ[(volume.prod μ).restrict O] uncurry q) :
    EqOn F (fun _ => 0) O := by
  have hp : uncurry q =ᵐ[(volume.restrict (Iio T)).prod μ] (fun _ => 0) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hqm measurable_const)).mpr hz
  rw [Measure.restrict_prod_eq_prod_univ] at hp
  exact Measure.eqOn_open_of_ae_eq
    (he.trans (ae_restrict_of_ae_restrict_of_subset hsub hp)) hO hF continuousOn_const

omit [BorelSpace E] in
/-- A representative continuous up to the boundary has zero continuous
trace there. In particular this applies at an upper-time endpoint in
the closure of the represented open region. -/
theorem continuous_trace_eq_zero {q : ℝ → E → ℝ} {T : ℝ}
    (hqm : Measurable (uncurry q))
    (hz : ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0)
    {O : Set (ℝ × E)} (hO : IsOpen O) (hsub : O ⊆ Iio T ×ˢ univ)
    {F : ℝ × E → ℝ} (hF : ContinuousOn F (closure O))
    (he : F =ᵐ[(volume.prod μ).restrict O] uncurry q) :
    EqOn F (fun _ => 0) (closure O) := by
  have hh := continuous_representative_eq_zero hqm hz hO hsub (hF.mono subset_closure) he
  exact hh.of_subset_closure hF continuousOn_const subset_closure subset_rfl

end Mettapedia.FluidDynamics.NavierStokes.CIVAncientComparison
