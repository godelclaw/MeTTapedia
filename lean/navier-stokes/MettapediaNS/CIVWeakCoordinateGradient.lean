import MettapediaNS.CIVCoordinateGradient
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The original fluid's coordinate weak gradient

The actual classical derivative satisfies the compact spatial test law.
Locally integrable derivatives of the same velocity satisfying that law
agree almost everywhere, so their physical Dirichlet integrals agree.

The test convention is the one used by Scott Armstrong and Vlad Vicol's
`CKN.HasWeakPartialDerivOn`: the velocity component precedes the spatial
direction. Integration by parts and distributional uniqueness are reused
from Mathlib. No suitable-solution or terminal regularity conclusion is
asserted by the derivative interface alone.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakCoordinateGradient

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField)
open SwirlBudget CIVAngularTensor CIVInnerBallGradient CIVCoordinateGradient
open EulerSmoothLimit
open scoped Topology ContDiff

theorem coordinateBall_isOpen (ρ : ℝ) : IsOpen (coordinateBall ρ) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have he : coordinateBall ρ = T ⁻¹' ball (0 : Space) ρ := by
    ext x
    simp only [coordinateBall, mem_ofPred_eq, coordinateNorm_eq, mem_preimage,
      mem_ball_zero_iff]
    rfl
  rw [he]
  exact isOpen_ball.preimage T.continuous

theorem coordinateBall_volume_lt_top (ρ : ℝ) : volume (coordinateBall ρ) < ⊤ := by
  have he := spatialChart_volume.measure_preimage
    (coordinateBall_isOpen ρ).measurableSet.nullMeasurableSet
  rw [spatialChart_preimage_ball] at he
  rw [← he]
  exact (measure_mono ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : Space) ρ).measure_lt_top

private theorem physical_slice_extension {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ G : Space → Space, ContDiff ℝ ∞ G ∧
      ∀ x ∈ closedBall (0 : Space) ρ, (fun y => u (t, y)) =ᶠ[𝓝 x] G := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hρ hρr
  refine ⟨fun y => g (t, y), hg.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  intro x hx
  have hj : u =ᶠ[𝓝 (t, x)] g :=
    Filter.mem_of_superset (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hx⟩)) (fun _ h => hug h)
  exact hj.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto

private theorem slice_extension {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ G : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ ∞ G ∧
      ∀ x ∈ coordinateBall ρ,
        coordinateVelocity (fun y => u (t, y)) =ᶠ[𝓝 x] G ∧
        ∀ i j : Fin 3, coordinateGradient (fun y => u (t, y)) x i j =
          fderiv ℝ (fun y => G y i) x (Pi.single j 1) := by
  obtain ⟨g, hg, he⟩ := physical_slice_extension hu ht hρ hρr
  let S := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let G := coordinateVelocity g
  have hG : ContDiff ℝ ∞ G := S.contDiff.comp (hg.comp S.symm.contDiff)
  refine ⟨G, hG, ?_⟩
  intro x hx
  have hx' : (WithLp.toLp 2 x : Space) ∈ closedBall (0 : Space) ρ := by
    apply ball_subset_closedBall
    rw [mem_ball_zero_iff]
    change Real.sqrt (∑ i : Fin 3, x i ^ 2) < ρ at hx
    rw [coordinateNorm_eq] at hx
    exact hx
  have hs := he (WithLp.toLp 2 x) hx'
  have hcoord : coordinateVelocity (fun y => u (t, y)) =ᶠ[𝓝 x] G := by
    have hc := hs.comp_tendsto S.symm.continuous.continuousAt.tendsto
    exact hc.mono (fun y hy => congrArg S hy)
  refine ⟨hcoord, ?_⟩
  intro i j
  change fderiv ℝ (fun y => u (t, y)) (WithLp.toLp 2 x) (e j) i = _
  rw [hs.fderiv_eq]
  exact coordinateGradient_eq_partial (U := g) (x := x) (hg.differentiable (by simp) _) i j

private theorem global_test_identity {f φ : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {s : Set (Fin 3 → ℝ)} (hs : tsupport φ ⊆ s) (j : Fin 3) :
    (∫ x in s, f x * fderiv ℝ φ x (Pi.single j 1)) =
      -∫ x in s, fderiv ℝ f x (Pi.single j 1) * φ x := by
  let v : Fin 3 → ℝ := Pi.single j 1
  have hdf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi1 : Integrable (fun x => fderiv ℝ f x v * φ x) volume :=
    (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi2 : Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
    (hf.continuous.mul hdφ).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v).mul_left
  have hi3 : Integrable (fun x => f x * φ x) volume :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact he
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp

/-- The weak spatial test law is derived from the same original local
velocity, using one smooth extension agreeing on the entire inner ball.
No equation or regularity is imposed outside the physical cylinder. -/
theorem original_coordinate_test_identity {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ coordinateBall ρ) (i j : Fin 3) :
    (∫ x in coordinateBall ρ, coordinateVelocity (fun y => u (t, y)) x i *
      fderiv ℝ φ x (Pi.single j 1)) =
      -∫ x in coordinateBall ρ, coordinateGradient (fun y => u (t, y)) x i j * φ x := by
  obtain ⟨G, hG, he⟩ := slice_extension hu ht hρ hρr
  have hGi : ContDiff ℝ ∞ (fun y => G y i) := (contDiff_apply ℝ (fun _ => ℝ) i).comp hG
  calc
    _ = ∫ x in coordinateBall ρ, G x i * fderiv ℝ φ x (Pi.single j 1) := by
      apply setIntegral_congr_fun (coordinateBall_isOpen ρ).measurableSet
      intro x hx
      dsimp only
      rw [(he x hx).1.eq_of_nhds]
    _ = -∫ x in coordinateBall ρ, fderiv ℝ (fun y => G y i) x (Pi.single j 1) * φ x :=
      global_test_identity (hGi.of_le (by simp)) hφ hc hs j
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun (coordinateBall_isOpen ρ).measurableSet
      intro x hx
      dsimp only
      rw [(he x hx).2 i j]

/-- Each entry of the actual classical gradient is continuous on the
inner ball and hence locally integrable there. -/
theorem original_coordinate_gradient_continuousOn {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r) (i j : Fin 3) :
    ContinuousOn (fun x => coordinateGradient (fun y => u (t, y)) x i j) (coordinateBall ρ) := by
  obtain ⟨G, hG, he⟩ := slice_extension hu ht hρ hρr
  have hGi : ContDiff ℝ ∞ (fun y => G y i) := (contDiff_apply ℝ (fun _ => ℝ) i).comp hG
  exact ((hGi.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.congr
    (fun x hx => (he x hx).2 i j)

private theorem tested_derivative_unique {s : Set (Fin 3 → ℝ)} (hs : IsOpen s)
    {g h : (Fin 3 → ℝ) → ℝ}
    (hg : LocallyIntegrableOn g s volume) (hh : LocallyIntegrableOn h s volume)
    (htest : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ x in s, g x * φ x) = ∫ x in s, h x * φ x) :
    g =ᵐ[volume.restrict s] h := by
  have hz : ∀ᵐ x ∂volume, x ∈ s → g x - h x = 0 :=
    hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => g x - h x) (hg.sub hh) ?_
  · rw [Filter.EventuallyEq, ae_restrict_iff' hs.measurableSet]
    filter_upwards [hz] with x hx hxs
    exact sub_eq_zero.mp (hx hxs)
  intro φ hφ hc hsub
  have hig : IntegrableOn (fun x => g x * φ x) s := by
    have hi := (hg.integrableOn_compact_subset hsub hc.isCompact).smul_continuousOn
      hφ.continuous.continuousOn hc.isCompact
    apply (show IntegrableOn (fun x => g x * φ x) (tsupport φ) volume by
      simpa [smul_eq_mul] using hi).of_forall_sdiff_eq_zero hs.measurableSet
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]
  have hih : IntegrableOn (fun x => h x * φ x) s := by
    have hi := (hh.integrableOn_compact_subset hsub hc.isCompact).smul_continuousOn
      hφ.continuous.continuousOn hc.isCompact
    apply (show IntegrableOn (fun x => h x * φ x) (tsupport φ) volume by
      simpa [smul_eq_mul] using hi).of_forall_sdiff_eq_zero hs.measurableSet
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]
  have hout (x : Fin 3 → ℝ) (hx : x ∉ s) : φ x • (g x - h x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), zero_smul]
  calc
    (∫ x, φ x • (g x - h x)) = ∫ x in s, φ x • (g x - h x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ = ∫ x in s, g x * φ x - h x * φ x := by
      apply setIntegral_congr_fun hs.measurableSet
      intro x _
      simp only [smul_eq_mul]
      ring
    _ = (∫ x in s, g x * φ x) - ∫ x in s, h x * φ x := integral_sub hig hih
    _ = 0 := by rw [htest φ hφ hc hsub, sub_self]

/-- A locally integrable weak gradient of this same actual velocity is
the classical coordinate matrix almost everywhere. Its test identities
are the raw suitable-solution premises, not an assumed tensor equality. -/
theorem original_coordinate_gradient_unique {u : VelocityField} {a b r t ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r)
    {D : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hD : ∀ i j, LocallyIntegrableOn (fun x => D x i j) (coordinateBall ρ) volume)
    (hweak : ∀ (i j : Fin 3) (φ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ coordinateBall ρ →
      (∫ x in coordinateBall ρ, coordinateVelocity (fun y => u (t, y)) x i *
        fderiv ℝ φ x (Pi.single j 1)) = -∫ x in coordinateBall ρ, D x i j * φ x) :
    D =ᵐ[volume.restrict (coordinateBall ρ)] coordinateGradient (fun y => u (t, y)) := by
  have he (i j : Fin 3) : (fun x => D x i j) =ᵐ[volume.restrict (coordinateBall ρ)]
      fun x => coordinateGradient (fun y => u (t, y)) x i j := by
    apply tested_derivative_unique (coordinateBall_isOpen ρ) (hD i j)
      ((original_coordinate_gradient_continuousOn hu ht hρ hρr i j).locallyIntegrableOn
        (coordinateBall_isOpen ρ).measurableSet)
    intro φ hφ hc hs
    apply neg_injective
    rw [← hweak i j φ hφ hc hs, original_coordinate_test_identity hu ht hρ hρr hφ hc hs i j]
  have hall : ∀ᵐ x ∂volume.restrict (coordinateBall ρ), ∀ i j : Fin 3,
      D x i j = coordinateGradient (fun y => u (t, y)) x i j := by
    simpa only [ae_all_iff, Filter.EventuallyEq] using he
  filter_upwards [hall] with x hx
  exact funext (fun i => funext (fun j => hx i j))

/-- The weak gradient of the same velocity gives exactly the original
physical ball energy, including on every smaller spatial ball. -/
theorem original_weak_gradient_ball_integral {u : VelocityField} {a b r t ρ ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hρ : 0 < ρ) (hρr : ρ < r) (hℓρ : ℓ ≤ ρ)
    {D : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hD : ∀ i j, LocallyIntegrableOn (fun x => D x i j) (coordinateBall ρ) volume)
    (hweak : ∀ (i j : Fin 3) (φ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ coordinateBall ρ →
      (∫ x in coordinateBall ρ, coordinateVelocity (fun y => u (t, y)) x i *
        fderiv ℝ φ x (Pi.single j 1)) = -∫ x in coordinateBall ρ, D x i j * φ x) :
    (∫ x in coordinateBall ℓ, ∑ i : Fin 3, ∑ j : Fin 3, D x i j ^ 2) =
      ballEnergy (fun y => u (t, y)) ℓ := by
  rw [ballEnergy_coordinate_integral]
  have he := original_coordinate_gradient_unique hu ht hρ hρr hD hweak
  have he' := ae_restrict_of_ae_restrict_of_subset
    (show coordinateBall ℓ ⊆ coordinateBall ρ from fun x hx => lt_of_lt_of_le hx hℓρ) he
  exact integral_congr_ae (he'.mono (fun x hx => by dsimp only; rw [hx]))

/-- Native matrix `L2` control supplies the physical sum of squared
entries, with the universal factor nine retained in the domination. -/
theorem density_integrable_of_memLp_two
    {D : ((Fin 3 → ℝ) × ℝ) → Fin 3 → Fin 3 → ℝ}
    {μ : Measure ((Fin 3 → ℝ) × ℝ)} (hD : MemLp D 2 μ) :
    Integrable (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) μ := by
  have hc : Continuous (fun A : Fin 3 → Fin 3 → ℝ => ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2))
  have hn := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  apply (hn.const_mul 9).mono' (hc.comp_aestronglyMeasurable hD.aestronglyMeasurable)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (D z i j))))]
  have he (i j : Fin 3) : D z i j ^ 2 ≤ ‖D z‖ ^ 2 := by
    have hh := (norm_le_pi_norm (D z i) j).trans (norm_le_pi_norm (D z) i)
    have hh' := (sq_le_sq₀ (norm_nonneg (D z i j)) (norm_nonneg (D z))).mpr hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => he i j))
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith

/-- Joint measurability and the genuine square-integral bound supply
the locally integrable gradient entries on almost every time slice.
They are not additional assumptions on the physical solution. -/
theorem coordinate_density_integrable_slices
    {D : ((Fin 3 → ℝ) × ℝ) → Fin 3 → Fin 3 → ℝ} {a b ρ : ℝ}
    (hm : AEStronglyMeasurable D (volume.restrict (coordinateBall ρ ×ˢ Ioo a b)))
    (hi : IntegrableOn (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
      (coordinateBall ρ ×ˢ Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i j : Fin 3,
      LocallyIntegrableOn (fun x => D (x, t) i j) (coordinateBall ρ) volume := by
  change AEStronglyMeasurable D
    ((volume.prod volume).restrict (coordinateBall ρ ×ˢ Ioo a b)) at hm
  change Integrable (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
    ((volume.prod volume).restrict (coordinateBall ρ ×ˢ Ioo a b)) at hi
  rw [← Measure.prod_restrict] at hm hi
  let : IsFiniteMeasure (volume.restrict (coordinateBall ρ)) :=
    isFiniteMeasure_restrict.mpr (coordinateBall_volume_lt_top ρ).ne
  have hs (i j : Fin 3) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      LocallyIntegrableOn (fun x => D (x, t) i j) (coordinateBall ρ) volume := by
    have hmij : AEStronglyMeasurable (fun z => D z i j)
        ((volume.restrict (coordinateBall ρ)).prod (volume.restrict (Ioo a b))) :=
      (continuous_apply j).comp_aestronglyMeasurable
        ((continuous_apply i).comp_aestronglyMeasurable hm)
    have hiij : Integrable (fun z => D z i j ^ 2)
        ((volume.restrict (coordinateBall ρ)).prod (volume.restrict (Ioo a b))) := by
      apply hi.mono' (hmij.pow 2)
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun k _ => sq_nonneg (D z i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun m _ => sq_nonneg (D z k m)))
          (Finset.mem_univ i))
    filter_upwards [hmij.prodMk_right, hiij.prod_left_ae] with t hmt hit
    have hLp := (memLp_two_iff_integrable_sq hmt).mpr hit
    have hit' : IntegrableOn (fun x => D (x, t) i j) (coordinateBall ρ) volume :=
      hLp.integrable (by norm_num)
    exact hit'.locallyIntegrableOn
  simpa only [ae_all_iff] using hs

/-- The original ball energy equals the weak-gradient cylinder integral.
The slice local-integrability inputs are derived from the supplied
joint square integral before uniqueness and Fubini are used. -/
theorem original_weak_gradient_cylinder_integral
    {u : VelocityField} {a b r α β ρ ℓ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ha : a ≤ α) (hb : β ≤ b) (hρ : 0 < ρ) (hρr : ρ < r) (hℓρ : ℓ ≤ ρ)
    {D : ((Fin 3 → ℝ) × ℝ) → Fin 3 → Fin 3 → ℝ}
    (hm : AEStronglyMeasurable D (volume.restrict (coordinateBall ρ ×ˢ Ioo α β)))
    (hi : IntegrableOn (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
      (coordinateBall ρ ×ˢ Ioo α β))
    (hweak : ∀ᵐ t ∂volume.restrict (Ioo α β),
      ∀ (i j : Fin 3) (φ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ coordinateBall ρ →
      (∫ x in coordinateBall ρ, coordinateVelocity (fun y => u (t, y)) x i *
        fderiv ℝ φ x (Pi.single j 1)) = -∫ x in coordinateBall ρ, D (x, t) i j * φ x) :
    (∫ z in coordinateBall ℓ ×ˢ Ioo α β, ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) =
      ∫ t in Ioo α β, ballEnergy (fun y => u (t, y)) ℓ := by
  have hlocal := coordinate_density_integrable_slices hm hi
  have his := hi.mono_set (show coordinateBall ℓ ×ˢ Ioo α β ⊆ coordinateBall ρ ×ˢ Ioo α β
    from fun z hz => ⟨lt_of_lt_of_le hz.1 hℓρ, hz.2⟩)
  change Integrable (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
    ((volume.prod volume).restrict (coordinateBall ℓ ×ˢ Ioo α β)) at his
  rw [← Measure.prod_restrict] at his
  change (∫ z, (∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
    ∂((volume.prod volume).restrict (coordinateBall ℓ ×ˢ Ioo α β))) = _
  rw [← Measure.prod_restrict, integral_prod_symm _ his]
  apply integral_congr_ae
  filter_upwards [hweak, hlocal, ae_restrict_mem measurableSet_Ioo] with t hw htD ht
  exact original_weak_gradient_ball_integral hu ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    hρ hρr hℓρ htD hw

/-- The same suitable gradient inherits shrinking-cylinder decay from
the original ball-energy history. Genuine terminal joint integrability
and the actual slice test identities remain explicit physical inputs.
Closed-top cylinders have the same integral as open-top cylinders. -/
theorem original_weak_gradient_cylinder_decay
    {u : VelocityField} {a₀ a r ρ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (ha : a₀ < a) (ha0 : a < 0) (hρ : 0 < ρ) (hρr : ρ < r)
    {D : ((Fin 3 → ℝ) × ℝ) → Fin 3 → Fin 3 → ℝ}
    (hD : MemLp D 2 (volume.restrict (coordinateBall ρ ×ˢ Ioo a 0)))
    (hweak : ∀ᵐ t ∂volume.restrict (Ioo a 0),
      ∀ (i j : Fin 3) (φ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ coordinateBall ρ →
      (∫ x in coordinateBall ρ, coordinateVelocity (fun y => u (t, y)) x i *
        fderiv ℝ φ x (Pi.single j 1)) = -∫ x in coordinateBall ρ, D (x, t) i j * φ x)
    (hdecay : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ t in Ioo (-(ℓ ^ 2)) 0,
      ballEnergy (fun y => u (t, y)) ℓ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
      ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hm := hD.aestronglyMeasurable
  have hi : IntegrableOn (fun z => ∑ i : Fin 3, ∑ j : Fin 3, D z i j ^ 2)
      (coordinateBall ρ ×ˢ Ioo a 0) := density_integrable_of_memLp_two hD
  have hrad : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have htime : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, a < -(ℓ ^ 2) := by
    have hc : ContinuousAt (fun ℓ : ℝ => -(ℓ ^ 2)) 0 := (continuousAt_id.pow 2).neg
    have ht : Tendsto (fun ℓ : ℝ => -(ℓ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_gt_nhds ha0)
  apply hdecay.congr'
  filter_upwards [hrad, htime] with ℓ hℓρ ht
  have hsub : Ioo (-(ℓ ^ 2)) 0 ⊆ Ioo a 0 := fun t hs => ⟨ht.trans hs.1, hs.2⟩
  have hprod : coordinateBall ρ ×ˢ Ioo (-(ℓ ^ 2)) 0 ⊆ coordinateBall ρ ×ˢ Ioo a 0 :=
    fun z hz => ⟨hz.1, hsub hz.2⟩
  have hm' := hm.mono_measure (Measure.restrict_mono_set volume hprod)
  have hi' := hi.mono_set hprod
  have hw' := ae_restrict_of_ae_restrict_of_subset hsub hweak
  rw [coordinate_cylinder_top_integral]
  simp only [coordinateCylinder]
  rw [original_weak_gradient_cylinder_integral hu (ha.trans ht).le le_rfl
    hρ hρr hℓρ.le hm' hi' hw']

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakCoordinateGradient
