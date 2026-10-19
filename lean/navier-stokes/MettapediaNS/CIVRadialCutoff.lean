import MettapediaNS.CIVEnstrophyGradient

/-!
# A genuine rotation-invariant cutoff with a prescribed inner ball

A real smooth bump is composed with the squared Euclidean norm. This
supplies rotational invariance without requiring an arbitrary bump on
the spatial vector space to preserve rotations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRadialCutoff

open Set Filter Function MeasureTheory Metric InnerProductSpace
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularTensor
open EulerSmoothLimit EulerMeanHarmonic EulerVectorCalculus
open scoped Topology ContDiff

/-- A smooth cutoff is one on the entire closed inner ball, with its
gradient supported in the actual closed annulus. -/
theorem exists_cutoff {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ (∀ θ x, χ (rot θ x) = χ x) ∧
      (∀ x ∈ closedBall (0 : Space) ρ, χ x = 1) ∧
      tsupport χ ⊆ closedBall (0 : Space) R ∧
      tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ := by
  have hR : 0 < R := hρ.trans hρR
  let b : ContDiffBump (0 : ℝ) :=
    ⟨ρ ^ 2, R ^ 2, sq_pos_of_pos hρ, (sq_lt_sq₀ hρ.le hR.le).mpr hρR⟩
  let χ := fun x : Space => b (‖x‖ ^ 2)
  have hs : ContDiff ℝ ∞ χ := b.contDiff.comp (contDiff_id.norm_sq ℝ)
  have hone (x : Space) (hx : x ∈ closedBall (0 : Space) ρ) : χ x = 1 := by
    apply b.one_of_mem_closedBall
    change |‖x‖ ^ 2 - 0| ≤ ρ ^ 2
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mpr (mem_closedBall_zero_iff.mp hx)
  have hsupport : tsupport χ ⊆ closedBall (0 : Space) R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hh : ‖x‖ ^ 2 ∈ ball (0 : ℝ) b.rOut := by
      rw [← b.support_eq]
      exact hx
    have hh' : ‖x‖ ^ 2 < R ^ 2 := by
      change dist (‖x‖ ^ 2) (0 : ℝ) < R ^ 2 at hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (‖x‖ : ℝ))] at hh
      exact hh
    exact mem_closedBall_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg _) hR.le).mp hh').le
  have hgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ := by
    apply closure_minimal _ (isClosed_closedBall.sdiff isOpen_ball)
    intro x hx
    have houter : x ∈ tsupport χ := by
      by_contra hn
      apply hx
      ext i
      rw [gradient_coordinate]
      simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ hn, zero_apply,
        PiLp.zero_apply]
    refine ⟨hsupport houter, ?_⟩
    intro hinner
    have he : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hinner)
        (fun y hy => hone y (ball_subset_closedBall hy))
    apply hx
    ext i
    rw [gradient_coordinate]
    unfold partialDerivative
    rw [he.fderiv_eq]
    simp
  refine ⟨χ, hs, ?_, hone, hsupport, hgrad⟩
  intro θ x
  simp only [χ, norm_rot]

end Mettapedia.FluidDynamics.NavierStokes.CIVRadialCutoff
