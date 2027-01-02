import MettapediaNS.CIVWeakCompactness
import MettapediaNS.CIVLiftedWeakEquation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Bounds and derivative identities of common weak limits

Weak L2 limits of uniformly bounded real fields retain the same essential
bound. Simultaneous extraction of a smooth field and its directional
derivatives preserves their integration-by-parts identities on every
compact region. The limiting derivative is identified by the actual
prelimit calculus, rather than postulated independently.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakFieldLimit

open Set Function Filter MeasureTheory
open CIVWeakCompactness CIVPartialDiffusion
open scoped Topology NNReal ContDiff

/-- Testing against measurable-set indicators preserves an eventual sharp
essential bound in a weak L2 limit. Finitely many early rescalings cannot
enlarge the bound of the limiting field. -/
theorem ae_abs_le_of_eventual_weak_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : ℕ → X → ℝ} {v : X → ℝ} (C : ℝ≥0)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |u n x| ≤ C)
    (hweak : ∀ w, MemLp w 2 μ →
      Tendsto (fun n => ∫ x, u n x * w x ∂μ) atTop (𝓝 (∫ x, v x * w x ∂μ))) :
    ∀ᵐ x ∂μ, |v x| ≤ C := by
  have hui (n : ℕ) : Integrable (u n) μ := (hu n).integrable (by norm_num)
  have hvi : Integrable v μ := hv.integrable (by norm_num)
  have hset (s : Set X) (hs : MeasurableSet s) :
      Tendsto (fun n => ∫ x in s, u n x ∂μ) atTop (𝓝 (∫ x in s, v x ∂μ)) := by
    have h := hweak (s.indicator (fun _ => (1 : ℝ))) ((memLp_const 1).indicator hs.nullMeasurableSet)
    simpa only [← indicator_mul_right, mul_one, integral_indicator hs] using h
  have hupper : ∀ᵐ x ∂μ, v x ≤ C := by
    apply ae_le_of_forall_setIntegral_le hvi (integrable_const (C : ℝ))
    intro s hs _
    apply le_of_tendsto (hset s hs)
    filter_upwards [hb] with n hn
    apply integral_mono_ae (hui n).integrableOn (integrable_const _)
    filter_upwards [ae_restrict_of_ae hn] with x hx
    exact (le_abs_self _).trans hx
  have hlower : ∀ᵐ x ∂μ, -(C : ℝ) ≤ v x := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-(C : ℝ))) hvi
    intro s hs _
    apply ge_of_tendsto (hset s hs)
    filter_upwards [hb] with n hn
    apply integral_mono_ae (integrable_const _) (hui n).integrableOn
    filter_upwards [ae_restrict_of_ae hn] with x hx
    exact (abs_le.mp hx).1
  filter_upwards [hlower, hupper] with x hl hu'
  exact abs_le.mpr ⟨hl, hu'⟩

/-- A bound valid throughout the sequence is a special case of the
eventual-bound principle. -/
theorem ae_abs_le_of_weak_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : ℕ → X → ℝ} {v : X → ℝ} (C : ℝ≥0)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ C)
    (hweak : ∀ w, MemLp w 2 μ →
      Tendsto (fun n => ∫ x, u n x * w x ∂μ) atTop (𝓝 (∫ x, v x * w x ∂μ))) :
    ∀ᵐ x ∂μ, |v x| ≤ C :=
  ae_abs_le_of_eventual_weak_L2 C hu hv (Eventually.of_forall hb) hweak

/-- Continuous early fields on a compact region can be included in a
finite extraction bound. This auxiliary bound need not be the sharper
eventual bound inherited by the limit. -/
theorem exists_uniform_bound_of_eventual {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : ℕ → X → ℝ}
    (hf : ∀ n, ContinuousOn (f n) K) (C : ℝ≥0)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ K, |f n x| ≤ C) :
    ∃ M : ℝ≥0, ∀ n x, x ∈ K → |f n x| ≤ M := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  choose A hA using fun n : Fin N => hK.exists_bound_of_continuousOn (hf n)
  let S : ℝ≥0 := ∑ n : Fin N, (A n).toNNReal
  refine ⟨C + S, ?_⟩
  intro n x hx
  by_cases hn : N ≤ n
  · exact (hN n hn x hx).trans (by
      simp only [NNReal.coe_add]
      exact le_add_of_nonneg_right S.coe_nonneg)
  · let j : Fin N := ⟨n, lt_of_not_ge hn⟩
    have hs : (A j).toNNReal ≤ S :=
      Finset.single_le_sum (f := fun i : Fin N => (A i).toNNReal)
        (fun _ _ => bot_le) (Finset.mem_univ j)
    calc
      |f n x| ≤ A j := by simpa only [Real.norm_eq_abs] using hA j x hx
      _ ≤ ((A j).toNNReal : ℝ) := Real.le_coe_toNNReal _
      _ ≤ S := by exact_mod_cast hs
      _ ≤ C + S := by
        exact le_add_of_nonneg_left C.coe_nonneg

/-- Countably many bounded fields on possibly different compact regions
have one compatible subsequence, with all original bounds retained. -/
theorem exists_common_bounded_subsequence {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsSeparable (μ i)]
    (u : ι → ℕ → X → ℝ) (C : ι → ℝ≥0)
    (hm : ∀ i n, AEStronglyMeasurable (u i n) (μ i))
    (hb : ∀ i n, ∀ᵐ x ∂μ i, |u i n x| ≤ C i) :
    ∃ v : ι → X → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, MemLp (v i) 2 (μ i)) ∧ (∀ i, ∀ᵐ x ∂μ i, |v i x| ≤ C i) ∧
      ∀ i w, MemLp w 2 (μ i) →
        Tendsto (fun n => ∫ x, u i (σ n) x * w x ∂μ i) atTop
          (𝓝 (∫ x, v i x * w x ∂μ i)) := by
  obtain ⟨v, σ, hσ, hv, hlim⟩ := exists_common_L2_subsequence μ u C hm hb
  refine ⟨v, σ, hσ, hv, ?_, hlim⟩
  intro i
  apply ae_abs_le_of_weak_L2 (C i) (fun n => ?_) (hv i)
    (fun n => hb i (σ n)) (hlim i)
  exact MemLp.of_bound (hm i (σ n)) (C i)
    (by simpa only [Real.norm_eq_abs] using hb i (σ n))

/-- Local representatives extracted from the same sequence agree almost
everywhere on overlaps. This is the compatibility needed before gluing
limits from a countable exhaustion into one field. -/
theorem ae_eq_on_overlap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K L : Set X} (hK : MeasurableSet K) (hL : MeasurableSet L)
    [IsFiniteMeasure (μ.restrict K)] [IsFiniteMeasure (μ.restrict L)]
    {u : ℕ → X → ℝ} {a b : X → ℝ}
    (ha : MemLp a 2 (μ.restrict K)) (hb : MemLp b 2 (μ.restrict L))
    (hwa : ∀ w, MemLp w 2 (μ.restrict K) →
      Tendsto (fun n => ∫ x in K, u n x * w x ∂μ) atTop
        (𝓝 (∫ x in K, a x * w x ∂μ)))
    (hwb : ∀ w, MemLp w 2 (μ.restrict L) →
      Tendsto (fun n => ∫ x in L, u n x * w x ∂μ) atTop
        (𝓝 (∫ x in L, b x * w x ∂μ))) :
    a =ᵐ[μ.restrict (K ∩ L)] b := by
  have ha' : Integrable a (μ.restrict (K ∩ L)) :=
    (ha.integrable (by norm_num)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hb' : Integrable b (μ.restrict (K ∩ L)) :=
    (hb.integrable (by norm_num)).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  apply Integrable.ae_eq_of_forall_setIntegral_eq a b ha' hb'
  intro s hs _
  let A := s ∩ (K ∩ L)
  have hA : MeasurableSet A := hs.inter (hK.inter hL)
  have hAK : A ∩ K = A := inter_eq_left.mpr (fun _ h => h.2.1)
  have hAL : A ∩ L = A := inter_eq_left.mpr (fun _ h => h.2.2)
  have h1 := hwa (A.indicator (fun _ => (1 : ℝ))) ((memLp_const 1).indicator hA.nullMeasurableSet)
  have h2 := hwb (A.indicator (fun _ => (1 : ℝ))) ((memLp_const 1).indicator hA.nullMeasurableSet)
  simp only [← indicator_mul_right, mul_one, integral_indicator hA, Measure.restrict_restrict hA,
    hAK] at h1
  simp only [← indicator_mul_right, mul_one, integral_indicator hA, Measure.restrict_restrict hA,
    hAL] at h2
  simpa only [Measure.restrict_restrict hs] using tendsto_nhds_unique h1 h2

/-- Compatible local representatives on countably many measurable regions
have one globally measurable representative. The overlaps need agree
only almost everywhere: one common null set is removed before applying
Mathlib's measurable gluing theorem. No coverage hypothesis is needed for
the arbitrary values outside the union of the regions. -/
theorem exists_measurable_gluing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : ℕ → Set X) (hK : ∀ k, MeasurableSet (K k)) (u : ℕ → X → ℝ)
    (hm : ∀ k, AEStronglyMeasurable (u k) (μ.restrict (K k)))
    (hc : ∀ k l, u k =ᵐ[μ.restrict (K k ∩ K l)] u l) :
    ∃ v : X → ℝ, Measurable v ∧ ∀ k, v =ᵐ[μ.restrict (K k)] u k := by
  classical
  let f (k : ℕ) : X → ℝ := (hm k).mk (u k)
  have hfm (k : ℕ) : Measurable (f k) := (hm k).stronglyMeasurable_mk.measurable
  have he (k : ℕ) : u k =ᵐ[μ.restrict (K k)] f k := (hm k).ae_eq_mk
  have hfc (k l : ℕ) : f k =ᵐ[μ.restrict (K k ∩ K l)] f l := by
    filter_upwards [hc k l,
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (he k),
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (he l)] with x h h1 h2
    exact h1.symm.trans (h.trans h2)
  let G : Set X := ⋂ k, ⋂ l, (K k ∩ K l)ᶜ ∪ {x | f k x = f l x}
  have hGm : MeasurableSet G :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
      ((hK k).inter (hK l)).compl.union (measurableSet_eq_fun (hfm k) (hfm l))
  have hG : ∀ᵐ x ∂μ, x ∈ G := by
    simp only [G, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    apply (ae_all_iff).2
    intro k
    apply (ae_all_iff).2
    intro l
    filter_upwards [(ae_restrict_iff' ((hK k).inter (hK l))).1 (hfc k l)] with x hx
    by_cases h : x ∈ K k ∩ K l
    · exact Or.inr (hx h)
    · exact Or.inl h
  obtain ⟨v, hvm, hv⟩ := exists_measurable_piecewise (fun k => K k ∩ G)
    (fun k => (hK k).inter hGm) f hfm (by
      intro k l _ x hx
      have hg := mem_iInter.mp (mem_iInter.mp hx.1.2 k) l
      rcases hg with hn | heq
      · exact False.elim (hn ⟨hx.1.1, hx.2.1⟩)
      · exact heq)
  refine ⟨v, hvm, ?_⟩
  intro k
  filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem (hK k), he k] with x hx hk heq
  exact (hv k ⟨hk, hx⟩).trans heq.symm

/-- A common refinement extracts countably many actual continuous observations
on compact regions, glues their limits and retains the sharp eventual
bounds. Finite early prefixes enter only the extraction constants. -/
theorem exists_common_eventual_subsequence {ι X : Type*} [Countable ι]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    (K : ℕ → Set X) (hK : ∀ k, IsCompact (K k))
    [∀ k, IsSeparable (μ.restrict (K k))]
    (u : ι → ℕ → X → ℝ) (hc : ∀ i n, Continuous (u i n))
    (C : ℕ → ι → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ x ∈ K k, |u i n x| ≤ C k i)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ v : ι → X → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (μ.restrict (K k))) ∧
      (∀ k i, ∀ᵐ x ∂μ.restrict (K k), |v i x| ≤ C k i) ∧
      ∀ k i w, MemLp w 2 (μ.restrict (K k)) →
        Tendsto (fun n => ∫ x in K k, u i (τ (σ n)) x * w x ∂μ)
          atTop (𝓝 (∫ x in K k, v i x * w x ∂μ)) := by
  choose D hD using fun k i => exists_uniform_bound_of_eventual (hK k)
    (fun n => (hc i n).continuousOn) (C k i) (hb k i)
  let ν (i : ℕ × ι) : Measure X := μ.restrict (K i.1)
  let : ∀ i : ℕ × ι, IsFiniteMeasure (ν i) :=
    fun i => isFiniteMeasure_restrict.mpr (hK i.1).measure_lt_top.ne
  let (i : ℕ × ι) : IsSeparable (ν i) := inferInstance
  have hm (i : ℕ × ι) (n : ℕ) : AEStronglyMeasurable (u i.2 (τ n)) (ν i) :=
    (hc i.2 (τ n)).aestronglyMeasurable
  have hbound (i : ℕ × ι) (n : ℕ) : ∀ᵐ x ∂ν i, |u i.2 (τ n) x| ≤ D i.1 i.2 := by
    filter_upwards [ae_restrict_mem (hK i.1).measurableSet] with x hx
    exact hD i.1 i.2 (τ n) x hx
  obtain ⟨z, σ, hσ, hz, _, hw⟩ := exists_common_bounded_subsequence ν
    (fun i n => u i.2 (τ n)) (fun i => D i.1 i.2) hm hbound
  have hzb (k : ℕ) (i : ι) : ∀ᵐ x ∂μ.restrict (K k), |z (k, i) x| ≤ C k i := by
    let : IsFiniteMeasure (μ.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    apply ae_abs_le_of_eventual_weak_L2 (C k i)
      (fun n => MemLp.of_bound (hm (k, i) (σ n)) (D k i)
        (by simpa only [Real.norm_eq_abs] using hbound (k, i) (σ n))) (hz (k, i)) ?_ (hw (k, i))
    filter_upwards [(hτ.comp hσ).tendsto_atTop.eventually (hb k i)] with n hn
    filter_upwards [ae_restrict_mem (hK k).measurableSet] with x hx
    exact hn x hx
  have hcompat (i : ι) (k l : ℕ) :
      z (k, i) =ᵐ[μ.restrict (K k ∩ K l)] z (l, i) := by
    let : IsFiniteMeasure (μ.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    let : IsFiniteMeasure (μ.restrict (K l)) :=
      isFiniteMeasure_restrict.mpr (hK l).measure_lt_top.ne
    exact ae_eq_on_overlap (hK k).measurableSet (hK l).measurableSet
      (hz (k, i)) (hz (l, i)) (hw (k, i)) (hw (l, i))
  choose v hvm hve using fun i => exists_measurable_gluing K
    (fun k => (hK k).measurableSet) (fun k => z (k, i)) (fun k => (hz (k, i)).aestronglyMeasurable) (hcompat i)
  refine ⟨v, σ, hσ, hvm, ?_, ?_, ?_⟩
  · exact fun k i => (memLp_congr_ae (hve i k)).mpr (hz (k, i))
  · intro k i
    filter_upwards [hve i k, hzb k i] with x hx hx'
    rwa [hx]
  · intro k i w hwm
    have he : (∫ x in K k, v i x * w x ∂μ) = ∫ x in K k, z (k, i) x * w x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hve i k] with x hx
      rw [hx]
    rw [he]
    exact hw (k, i) w hwm

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A common weak limit of an actual smooth field and its directional
derivative still satisfies their integration-by-parts identity. The test
and its derivative are paired on the same compact region. -/
theorem directional_identity_of_weak_limits {K : Set E}
    {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {a b : E → ℝ} (v : E)
    (ha : ∀ w, MemLp w 2 (μ.restrict K) →
      Tendsto (fun n => ∫ x in K, f n x * w x ∂μ) atTop
        (𝓝 (∫ x in K, a x * w x ∂μ)))
    (hb : ∀ w, MemLp w 2 (μ.restrict K) →
      Tendsto (fun n => ∫ x in K, directional v (f n) x * w x ∂μ) atTop
        (𝓝 (∫ x in K, b x * w x ∂μ)))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφK : tsupport φ ⊆ K) :
    (∫ x in K, a x * directional v φ x ∂μ) = -(∫ x in K, b x * φ x ∂μ) := by
  have hd := directional_smooth hφ v
  have hdc : HasCompactSupport (directional v φ) := hc.fderiv_apply ℝ v
  have hp := (ha (directional v φ)
    ((hd.continuous.memLp_of_hasCompactSupport hdc).restrict K)).add
    (hb φ ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict K))
  have he (n : ℕ) : (∫ x in K, f n x * directional v φ x ∂μ) +
      (∫ x in K, directional v (f n) x * φ x ∂μ) = 0 := by
    have hi1 : Integrable (fun x => fderiv ℝ (f n) x v * φ x) μ :=
      ((directional_smooth (hf n) v).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
        hc.mul_left
    have hi2 : Integrable (fun x => f n x * fderiv ℝ φ x v) μ :=
      ((hf n).continuous.mul hd.continuous).integrable_of_hasCompactSupport hdc.mul_left
    have hi3 : Integrable (fun x => f n x * φ x) μ :=
      ((hf n).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
    have hid := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
      (fun _ _ => (hf n).differentiable (by simp) |>.differentiableAt)
      (fun _ _ => hφ.differentiable (by simp) |>.differentiableAt)
    have h1 : (∫ x in K, f n x * directional v φ x ∂μ) =
        ∫ x, f n x * directional v φ x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hφK h)
      simp [directional, fderiv_of_notMem_tsupport ℝ hx']
    have h2 : (∫ x in K, directional v (f n) x * φ x ∂μ) =
        ∫ x, directional v (f n) x * φ x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))]
    rw [h1, h2]
    change (∫ x, f n x * fderiv ℝ φ x v ∂μ) +
      (∫ x, fderiv ℝ (f n) x v * φ x ∂μ) = 0
    linarith
  have hz : (∫ x in K, a x * directional v φ x ∂μ) +
      (∫ x in K, b x * φ x ∂μ) = 0 :=
    tendsto_nhds_unique hp (by simpa only [he] using tendsto_const_nhds)
  linarith

end Derivatives

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakFieldLimit
