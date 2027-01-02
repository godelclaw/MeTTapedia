import Mettapedia.Analysis.JetPullback
import Mettapedia.ProbabilityTheory.LogConcave
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite derivatives of compact marginals

Partial differentiation through a compact integral controls each operator
norm by the integral of a majorant. For a composition with vanishing
quadratic response on a linear subspace, errors in the position and
differential of a random lift are charged in mean.

For measurable factors, a parameter-dependent change of variables
can hold their arguments fixed. The resulting density cancels out
of a relative derivative bound. Under a product law, differentiation
can also discard a bounded number of cutoff factors while retaining
an exponential bound for a simultaneous exceptional event.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory ContinuousLinearMap

namespace Mettapedia.ProbabilityTheory.CompactMarginal

open LogConcave Mettapedia.Analysis

universe u

variable {E G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)]
  {K : Set T} {k n : ℕ}

section Dominated

open scoped Topology
open Filter

variable {X Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → X → Y}

/-- The integrated coordinate may contain measurable indicators.
Domination need only hold locally in the parameter and may have
arbitrary cost. A separate majorant at the desired point gives the
quantitative estimate. -/
structure Dominated (μ : Measure Ω) (n : ℕ) (f : Ω → X → Y) : Prop where
  smooth : ∀ᵐ w ∂μ, ContDiff ℝ n (f w)
  measurable : ∀ j ≤ n, ∀ x, AEStronglyMeasurable (fun w => iteratedFDeriv ℝ j (f w) x) μ
  bound : ∀ x, ∃ s ∈ 𝓝 x, ∃ B, Integrable B μ ∧
    ∀ᵐ w ∂μ, ∀ y ∈ s, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (f w) y‖ ≤ B w

namespace Dominated

variable (h : Dominated μ n f)
include h

omit [CompleteSpace Y] in
lemma integrable (hk : k ≤ n) (x : X) :
    Integrable (fun w => iteratedFDeriv ℝ k (f w) x) μ := by
  obtain ⟨s, hs, B, hB, hb⟩ := h.bound x
  exact hB.mono' (h.measurable k hk x) (hb.mono fun _ hw => hw x (mem_of_mem_nhds hs) k hk)

private lemma next (hk : k < n) (x : X) :
    HasFDerivAt (fun y => ∫ w, iteratedFDeriv ℝ k (f w) y ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) Y
        (∫ w, iteratedFDeriv ℝ (k+1) (f w) x ∂μ)) x := by
  let L : (X [×k+1]→L[ℝ] Y) →L[ℝ] X →L[ℝ] X [×k]→L[ℝ] Y :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k+1) => X) Y).toContinuousLinearEquiv.toContinuousLinearMap
  change HasFDerivAt _ (L (∫ w, iteratedFDeriv ℝ (k+1) (f w) x ∂μ)) x
  have hL := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := X →L[ℝ] X [×k]→L[ℝ] Y)
    (E := X [×k+1]→L[ℝ] Y) L (h.integrable (k := k+1) hk x)
  rw [← hL]
  obtain ⟨s, hs, B, hB, hb⟩ := h.bound x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y w => iteratedFDeriv ℝ k (f w) y)
    (F' := fun y w => L (iteratedFDeriv ℝ (k+1) (f w) y)) hs
    (Eventually.of_forall (h.measurable k hk.le)) (h.integrable hk.le x)
    (L.continuous.comp_aestronglyMeasurable (h.measurable _ hk x)) _ hB
  · filter_upwards [h.smooth] with w hw
    intro y _
    exact ((contDiff_nat_iff_continuous_differentiable.mp hw).2 k hk y).hasFDerivAt
  · filter_upwards [hb] with w hw
    intro y hy
    change ‖fderiv ℝ (iteratedFDeriv ℝ k (f w)) y‖ ≤ B w
    rw [norm_fderiv_iteratedFDeriv]
    exact hw y hy _ hk

/-- All finite-order derivatives commute with integration under a
single local domination test. -/
theorem derivative (hk : k ≤ n) (x : X) :
    iteratedFDeriv ℝ k (fun y => ∫ w, f w y ∂μ) x =
      ∫ w, iteratedFDeriv ℝ k (f w) x ∂μ := by
  induction k generalizing x with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X Y).toContinuousLinearEquiv.toContinuousLinearMap
    apply (continuousMultilinearCurryFin0 ℝ X Y).injective
    change L _ = L _
    rw [← L.integral_comp_comm (h.integrable hk x)]
    rfl
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      show iteratedFDeriv ℝ k (fun y => ∫ w, f w y ∂μ) =
        fun y => ∫ w, iteratedFDeriv ℝ k (f w) y ∂μ from funext (ih (by omega)),
      (h.next hk x).fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem contDiff : ContDiff ℝ n (fun x => ∫ w, f w x ∂μ) := by
  rw [contDiff_nat_iff_continuous_differentiable]
  constructor
  · intro j hj
    simp_rw [h.derivative hj]
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨s, hs, B, hB, hb⟩ := h.bound x
    refine continuousAt_of_dominated (Eventually.of_forall (h.measurable j hj)) ?_ hB ?_
    · filter_upwards [hs] with y hy
      exact hb.mono fun _ hw => hw y hy j hj
    · exact h.smooth.mono fun _ hw =>
        ((contDiff_nat_iff_continuous_differentiable.mp hw).1 j hj).continuousAt
  · intro j hj
    simp_rw [h.derivative hj.le]
    exact fun x => (h.next hj x).differentiableAt

omit [CompleteSpace Y] in
lemma weight {a : Ω → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ᵐ w ∂μ, |a w| ≤ A) :
    Dominated μ n (fun w => a w • f w) := by
  refine ⟨h.smooth.mono (fun w hw => hw.const_smul (a w)), ?_, ?_⟩
  · intro j hj x
    refine (ha.aestronglyMeasurable.smul (h.measurable j hj x)).congr ?_
    filter_upwards [h.smooth] with w hw
    exact (iteratedFDeriv_const_smul_apply
      (a := a w) ((hw.of_le (by exact_mod_cast hj)).contDiffAt (x := x))).symm
  · intro x
    obtain ⟨s, hs, B, hB, hb⟩ := h.bound x
    refine ⟨s, hs, _, hB.const_mul A, ?_⟩
    filter_upwards [h.smooth, hA, hb] with w hw haw hbw
    intro y hy j hj
    rw [iteratedFDeriv_const_smul_apply ((hw.of_le (by exact_mod_cast hj)).contDiffAt),
      norm_smul, Real.norm_eq_abs]
    have hn := (abs_nonneg _).trans haw
    exact mul_le_mul haw (hbw y hy j hj) (norm_nonneg _) hn

end Dominated

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- A change to fixed coordinates for a bounded measurable factor.
The chart may depend on the parameter. Differentiation uses its full
density times the remaining weight. A pointwise bound relative to
the density is then integrated in the original coordinates without
a supremum of the density or its inverse. -/
theorem moving_read (T : X → Z → Ω) (hT : ∀ x, Measurable (T x))
    (J : Ω → X → ℝ) (hJ : ∀ x, Measurable fun w => J w x) (hj : ∀ w x, 0 ≤ J w x)
    (ht : ∀ x, ν.map (T x) = μ.withDensity (fun w => ENNReal.ofReal (J w x)))
    (f : Ω → X → ℝ) (hf : ∀ x, Measurable fun w => f w x)
    (hd : Dominated μ n (fun w x => J w x * f w x))
    (a : Ω → ℝ) (ha : Measurable a) {A : ℝ} (hA : ∀ᵐ w ∂μ, |a w| ≤ A) :
    let F := fun x => ∫ z, a (T x z) * f (T x z) x ∂ν
    ContDiff ℝ n F ∧
    ∀ x k, k ≤ n → ∀ B : Ω → ℝ, Measurable B → Integrable (B ∘ T x) ν →
      (∀ᵐ w ∂μ, |a w| * ‖iteratedFDeriv ℝ k (fun y => J w y * f w y) x‖ ≤ J w x * B w) →
      ‖iteratedFDeriv ℝ k F x‖ ≤ ∫ z, B (T x z) ∂ν := by
  let G := fun w x => J w x * f w x
  have he (x : X) (p : Ω → ℝ) (hp : Measurable p) :
      (∫ z, p (T x z) ∂ν) = ∫ w, J w x * p w ∂μ := by
    rw [← integral_map (hT x).aemeasurable hp.aestronglyMeasurable, ht x,
      integral_withDensity_eq_integral_toReal_smul (hJ x).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hj _ _), smul_eq_mul]
  have eq : (fun x => ∫ z, a (T x z) * f (T x z) x ∂ν) =
      fun x => ∫ w, (a w • G w) x ∂μ := by
    funext x
    rw [he x (fun w => a w * f w x) (ha.mul (hf x))]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_left_comm (J w x) (a w) (f w x))
  dsimp only
  rw [eq]
  have hw : Dominated μ n (fun w => a w • G w) := hd.weight ha hA
  refine ⟨hw.contDiff, ?_⟩
  intro x i hi B hB hb hp
  have hiB := (integrable_map_measure hB.aestronglyMeasurable (hT x).aemeasurable).mpr hb
  rw [ht x, integrable_withDensity_iff_integrable_smul' (hJ x).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hiB
  simp only [ENNReal.toReal_ofReal (hj _ _), smul_eq_mul] at hiB
  rw [hw.derivative hi, he x _ hB]
  apply norm_integral_le_of_norm_le hiB
  filter_upwards [hd.smooth, hp] with w hgw hbw
  have hg : ContDiff ℝ i (G w) := hgw.of_le (by exact_mod_cast hi)
  rw [iteratedFDeriv_const_smul_apply hg.contDiffAt, norm_smul, Real.norm_eq_abs]
  exact hbw

end Dominated

section Cutoffs

open Finset

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]

/-- A derivative may remove up to k normalized cutoffs, even at positions
selected after observing the field. A nonnegative score records any
exceptional event still required. Taking D equal to one plus the number
of coordinates gives a polynomial loss at fixed order. -/
theorem deleted_cutoffs {w u : ι → Ω → ℝ} {D A C L : ℝ} (δ : ι → ℝ)
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hw : ∀ i z, 0 ≤ w i z ∧ w i z ≤ A)
    (hi : ∀ i, Integrable (w i) (μ i)) (hn : ∀ i, (∫ z, w i z ∂μ i) ≤ 1)
    (hu : ∀ i z, 0 ≤ u i z)
    (he : ∀ i, Integrable (fun z => Real.exp (u i z) - 1) (μ i))
    (ht : ∀ i, (∫ z, Real.exp (u i z) - 1 ∂μ i) ≤ δ i)
    {F : (ι → Ω) → ℝ} (hm : AEStronglyMeasurable F (Measure.pi μ))
    (hp : ∀ᵐ z ∂Measure.pi μ, F z ≠ 0 → L ≤ ∑ i, u i (z i))
    (hb : ∀ᵐ z ∂Measure.pi μ, ∃ S : Finset ι, S.card ≤ k ∧
      |F z| ≤ C * ∏ i, if i ∈ S then A else w i (z i)) :
    Integrable F (Measure.pi μ) ∧
      |∫ z, F z ∂Measure.pi μ| ≤ C * D^k *
        Real.exp (A * (Fintype.card ι / D + ∑ i, δ i) - L) := by
  let v := fun i z => w i z + A / D + A * (Real.exp (u i z) - 1)
  have hd := zero_lt_one.trans_le hD
  have he' i z : 0 ≤ Real.exp (u i z) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hu i z))
  have hv i z : 0 ≤ v i z := add_nonneg
    (add_nonneg (hw i z).1 (by positivity)) (mul_nonneg hA (he' i z))
  have iv (i) : Integrable (v i) (μ i) :=
    ((hi i).add (integrable_const _)).add ((he i).const_mul A)
  have pv (i) : (∫ z, v i z ∂μ i) ≤ Real.exp (A / D + A * δ i) := by
    unfold v
    rw [integral_add (f := fun z => w i z + A / D) ((hi i).add (integrable_const _))
      ((he i).const_mul A),
      integral_add (hi i) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    linarith only [hn i, mul_le_mul_of_nonneg_left (ht i) hA,
      Real.add_one_le_exp (A / D + A * δ i)]
  have hj : Integrable (fun z : ι → Ω => C * D^k * Real.exp (-L) * ∏ i, v i (z i))
      (Measure.pi μ) := (Integrable.fintype_prod iv).const_mul _
  have bound : ∀ᵐ z ∂Measure.pi μ, ‖F z‖ ≤ C * D^k * Real.exp (-L) * ∏ i, v i (z i) := by
    filter_upwards [hb, hp] with z hz hpz
    obtain ⟨S, hS, h⟩ := hz
    have hh := prod_nonneg (s := univ) (fun i _ => hv i (z i))
    rw [Real.norm_eq_abs]
    by_cases h0 : F z = 0
    · rw [h0, abs_zero]
      exact mul_nonneg (by positivity) hh
    have hpt (i) : (if i ∈ S then A else w i (z i)) * Real.exp (u i (z i)) ≤
        (if i ∈ S then D else 1) * v i (z i) := by
      by_cases hmem : i ∈ S
      · rw [ite_eq_left hmem, ite_eq_left hmem]
        unfold v
        rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
        linarith only [mul_nonneg hd.le (hw i (z i)).1,
          mul_le_mul_of_nonneg_right hD (mul_nonneg hA (he' i (z i)))]
      · rw [ite_eq_right hmem, ite_eq_right hmem, one_mul]
        unfold v
        linarith only [div_nonneg hA hd.le, mul_le_mul_of_nonneg_right (hw i (z i)).2
          (he' i (z i))]
    have hpw : (∏ i, if i ∈ S then D else 1) ≤ D^k := by
      rw [← prod_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp, prod_const]
      exact pow_le_pow_right₀ hD hS
    rw [Real.exp_neg, mul_right_comm (C * D^k), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ C * (∏ i, if i ∈ S then A else w i (z i)) * Real.exp (∑ i, u i (z i)) :=
        mul_le_mul h (Real.exp_le_exp.mpr (hpz h0)) (Real.exp_pos _).le
          ((abs_nonneg _).trans h)
      _ ≤ C * ((∏ i, if i ∈ S then D else 1) * (∏ i, v i (z i))) := by
        rw [mul_assoc, Real.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
        apply mul_le_mul_of_nonneg_left _ hC
        apply prod_le_prod₀ _ (fun i _ => hpt i)
        intro i _
        exact mul_nonneg (by split <;> first | exact hA | exact (hw i (z i)).1)
          (Real.exp_pos _).le
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  refine ⟨hj.mono' hm bound, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hj bound).trans ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod v]
  have hprod := prod_le_prod₀ (s := univ)
    (fun i _ => integral_nonneg (hv i) (μ := μ i)) (fun i _ => pv i)
  apply (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C * D^k * Real.exp (-L))).trans
  rw [← Real.exp_sum, mul_assoc (C * D^k), ← Real.exp_add, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum]
  exact le_of_eq (by congr 2; ring)

end Cutoffs

private def partialX (f : E × T → G) (p : E × T) :=
  (fderiv ℝ f p).comp (inl ℝ E T)

omit [FiniteDimensional ℝ E] [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)] in
private lemma partialX_smooth {f : E × T → G} (hf : ContDiff ℝ (k+1 : ℕ) f) :
    ContDiff ℝ k (partialX f) := by
  exact (hf.fderiv_right (m := k) (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ E] [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)] in
private lemma partialX_eq {f : E × T → G} (hf : ContDiff ℝ 1 f) (t : T) :
    (fun x => partialX f (x,t)) = fderiv ℝ (fun x => f (x,t)) := by
  funext x
  have h : HasFDerivAt (fun y : E => (y,t)) (inl ℝ E T) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((hf.differentiable (by decide) (x,t)).hasFDerivAt.comp x h).fderiv.symm

private lemma fderiv_compact {f : E × T → G} (hf : ContDiff ℝ 1 f) (hK : IsCompact K) :
    fderiv ℝ (fun x => ∫ t in K, f (x,t)) = fun x => ∫ t in K, partialX f (x,t) :=
  funext fun x => (hasFDerivAt_integral_compact f hf x hK).fderiv

theorem smooth {f : E × T → G} (hf : ContDiff ℝ k f) (hK : IsCompact K) :
    ContDiff ℝ k (fun x => ∫ t in K, f (x,t)) := by
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_parametric_integral_of_continuous
      (f := fun x t => f (x,t)) hf.continuous hK
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_compact _ h1 x hK).differentiableAt, ?_, ?_⟩
    · simp
    · rw [fderiv_compact h1 hK]
      exact ih (partialX_smooth hf)

/-- The majorant need only hold at the chosen point. Joint regularity
and compactness justify all derivative interchanges. -/
theorem derivative_bound {f : E × T → G} {x : E} (hK : IsCompact K)
    (hf : ContDiff ℝ k f) {B : T → ℝ} (hB : IntegrableOn B K)
    (hb : ∀ t ∈ K, ‖iteratedFDeriv ℝ k (fun y => f (y,t)) x‖ ≤ B t) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ t in K, f (y,t)) x‖ ≤ ∫ t in K, B t := by
  induction k generalizing G with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact norm_integral_le_of_norm_le hB
      ((ae_restrict_mem hK.measurableSet).mono hb)
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_compact h1 hK]
    apply ih (partialX_smooth hf)
    intro t ht
    rw [partialX_eq h1, norm_iteratedFDeriv_fderiv]
    exact hb t ht

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jointly smooth lift of a field and an auxiliary random variable.
Only the integrated errors of the two lower orders occur on the right.
The restricted measure need not be normalized. -/
theorem pullback {f : F → G} {g : E × T → F} (A : E →L[ℝ] F)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) (hn : 3 ≤ n)
    (hK : IsCompact K) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    {C L : ℝ} (hc : 0 ≤ C) (hL : L ≤ 1) (ha : ‖A‖ ≤ L)
    {δ ε : T → ℝ} (hδ : IntegrableOn δ K) (hε : IntegrableOn ε K)
    (hd : ∀ t ∈ K, ‖g (0,t)‖ ≤ δ t)
    (he : ∀ t ∈ K, ‖fderiv ℝ (fun x => g (x,t)) 0 - A‖ ≤ ε t)
    (hb : ∀ t ∈ K, ∀ z ∈ segment ℝ (0:F) (g (0,t)), ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    (hf' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, i ≤ n →
      ‖iteratedFDeriv ℝ i f (g (z,t))‖ ≤ C)
    (hg' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x => g (x,t)) z‖ ≤ L^i)
    {z : E} (hz : z ∈ s) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (fun x => ∫ t in K, f (g (x,t))) z‖ ≤
      C * ((if k < 2 then 4 else 2*L^2) * (∫ t in K, δ t) + 2 * L * (∫ t in K, ε t) +
        volume.real K * n.factorial * L^3) := by
  let a := if k < 2 then (4:ℝ) else 2*L^2
  let B := fun t => C * (a*δ t + 2*L*ε t + n.factorial * L^3)
  have hc' : IntegrableOn (fun _t : T => (n.factorial:ℝ) * L^3) K :=
    integrableOn_const hK.measure_ne_top
  have hd' := hδ.const_mul a
  have he' := hε.const_mul (2*L)
  have hB : IntegrableOn B K := ((hd'.add he').add hc').const_mul C
  have hfg : ContDiff ℝ k (f ∘ g) := (hf.comp hg).of_le (by exact_mod_cast hk)
  refine (derivative_bound (x := z) hK hfg hB ?_).trans (le_of_eq ?_)
  · intro t ht
    have hg₁ : ContDiff ℝ n (fun x : E => g (x,t)) :=
      hg.comp (contDiff_id.prodMk contDiff_const)
    exact JetPullback.pullback A hs h0 hr hn hf hg₁ hf0 hf1 hf2 hc hL ha
      (hd t ht) (he t ht) (hb t ht) (hf' t ht) (hg' t ht) hz hk
  · unfold B
    rw [integral_const_mul, integral_add (f := fun t => a*δ t + 2*L*ε t) (hd'.add he') hc',
      integral_add hd' he',
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_assoc (volume.real K)]

/-- Cost after four-dimensional volume rescaling. The displacement need
only be small in mean in the fine norm. A differential error of order
one over the cube of the block side yields an inverse side gain. -/
private lemma rescale {b P Δ Ω d e m C : ℝ} (hb : 0 < b) (hp : 0 ≤ P)
    (hc : 0 ≤ C) (hd : d ≤ Δ) (he : e ≤ Ω / b^3) (hm : m ≤ 1) :
    b^4 * (C * (2*(P/b^2)^2*d + 2*(P/b^2)*e + m*(Nat.factorial 5:ℝ)*(P/b^2)^3)) ≤
      C * (2*P^2*Δ + 2*P*Ω/b + 120*P^3/b^2) := by
  calc
    _ ≤ b^4 * (C * (2*(P/b^2)^2*Δ + 2*(P/b^2)*(Ω/b^3) +
          1*(Nat.factorial 5:ℝ)*(P/b^2)^3)) := by gcongr
    _ = _ := by norm_num [Nat.factorial]; field_simp

/-- Uniform estimate through five derivatives after removing the
constant and linear response and summing the cost of a block of
volume b⁴. No dimension of the field or noise space enters the estimate. -/
theorem block_bound {f : F → G} {g : E × T → F} (A : E →L[ℝ] F)
    {s : Set E} (hs : Convex ℝ s) (h0 : (0:E) ∈ s)
    (hr : ∀ z ∈ s, ‖z‖ ≤ 1) {b P Δ Ω : ℝ} (hb0 : 0 < b)
    (hK : IsCompact K) (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g)
    (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0)
    (hf2 : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 (A x) (A y) = 0)
    {C : ℝ} (hc : 0 ≤ C) (hP : 0 ≤ P) (hL : P/b^2 ≤ 1) (ha : ‖A‖ ≤ P/b^2)
    {δ ε : T → ℝ} (hδ : IntegrableOn δ K) (hε : IntegrableOn ε K)
    (hd : ∀ t ∈ K, ‖g (0,t)‖ ≤ δ t)
    (he : ∀ t ∈ K, ‖fderiv ℝ (fun x => g (x,t)) 0 - A‖ ≤ ε t)
    (hb : ∀ t ∈ K, ∀ z ∈ segment ℝ (0:F) (g (0,t)), ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i f z‖ ≤ C)
    (hf' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, i ≤ 5 →
      ‖iteratedFDeriv ℝ i f (g (z,t))‖ ≤ C)
    (hg' : ∀ t ∈ K, ∀ z ∈ s, ∀ i : ℕ, 1 ≤ i → i ≤ 5 →
      ‖iteratedFDeriv ℝ i (fun x => g (x,t)) z‖ ≤ (P/b^2)^i)
    (hm : volume.real K ≤ 1) (hd' : (∫ t in K, δ t) ≤ Δ)
    (he' : (∫ t in K, ε t) ≤ Ω/b^3)
    {z : E} (hz : z ∈ s) (hk : k ≤ 5) :
    b^4 * ‖iteratedFDeriv ℝ k
      (JetPullback.residual (fun x => ∫ t in K, f (g (x,t)))) z‖ ≤
      C * (2*P^2*Δ + 2*P*Ω/b + 120*P^3/b^2) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (rescale hb0 hP hc hd' he' hm)
  refine JetPullback.residual_bound hs h0 hr (n := 5) (by decide)
    (smooth (f := f ∘ g) (hf.comp hg) hK) ?_ hk hz
  intro i hi hin w hw
  have hh := pullback A hs h0 hr (by decide : 3 ≤ 5) hK hf hg hf0 hf1 hf2
    hc hL ha hδ hε hd he hb hf' hg' hw hin
  rw [ite_eq_right (not_lt.mpr hi)] at hh
  exact hh

end Mettapedia.ProbabilityTheory.CompactMarginal
