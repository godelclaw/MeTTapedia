import MettapediaNS.SparsenessAnalyticContraction
import MettapediaNS.PeriodicStochasticCauchyContinuation
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.FourierOfficialTheorems

/-!
# Sparse analytic peak slices and periodic continuation

The actual Fourier Navier--Stokes vorticity is used throughout. A signed
component is restricted to a physical straight line on the torus, and its
analytic extension, complex bound and one-dimensional Lebesgue sparseness
are retained jointly. The constants are the nonsharp Poisson/Harnack
variant in `SparsenessAnalyticContraction`, inspired by Bradshaw--Farhat--
Grujic, arXiv:1704.05546, Theorem 19.

The hypotheses are imposed only at a running component maximum above an
original threshold. They give an actual BKM bound on every same-datum
prefix and hence continuation past the prescribed horizon. The analytic
disk hypothesis is explicit: the periodic critical-radius analyticity
bridge and the dynamic supply of sparse peak slices are not proved here.
In particular, this is not a formalization of the full published PDE
criterion with those analytic hypotheses removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.PeriodicSparsenessContinuation

open Complex MeasureTheory Set Metric
open MettapediaNS.SparsenessAnalyticContraction
open PeriodicFourierTriad PancakeCurlOutputTail PancakeBlockReality
  PancakeHigherSobolevWeights PancakeHigherSobolevVelocityRate PancakeHigherLocalVelocity
  PancakeLatticeDecayEnvelope PancakeHigherDerivativeMoments PancakeLocalInfiniteVelocity
  LocalLowDiffusionBudget LocalEnstrophyDiffusion FourierTameTriad FourierContinuation
  FourierTameContinuation FourierVorticitySupContinuation FourierEighthMomentControl
  FourierGlobalSolution FourierRegularityEquivalence PeriodicStochasticCauchyContinuation

local notation "T3" => UnitAddTorus (Fin 3)
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- A straight physical line, reduced modulo the torus period. -/
def linePoint (x : T3) (d : R3) (s : ℝ) : T3 :=
  fun i ↦ x i + ((s * d i : ℝ) : UnitAddCircle)

@[simp] theorem linePoint_zero (x : T3) (d : R3) : linePoint x d 0 = x := by
  ext i
  simp [linePoint]

/-- All observations refer to one signed component on one physical line. -/
structure SignedAnalyticSlice (w : T3 → R3) (x : T3) (j : Fin 3) (A : ℝ) where
  direction : R3
  direction_unit : ‖direction‖ = 1
  radius : ℝ
  radius_pos : 0 < radius
  sign : ℝ
  sign_unit : sign = 1 ∨ sign = -1
  sign_at_center : sign * w x j = |w x j|
  extension : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ extension (closedBall 0 radius)
  bound : ∀ z ∈ closedBall (0 : ℂ) radius, ‖extension z‖ ≤ (65 / 64) * A
  trace_eq : ∀ s ∈ Icc (-radius) radius,
    (extension s).re = sign * w (linePoint x direction s) j
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  delta_lt : delta < 15 / 16
  sparse : LineSparse (fun s ↦ max (sign * w (linePoint x direction s) j) 0)
    ((32 / 65) * A) delta radius

/-- No Euclidean/max-component convention is hidden in the analytic step. -/
theorem SignedAnalyticSlice.component_contraction {w : T3 → R3} {x : T3}
    {j : Fin 3} {A : ℝ} (c : SignedAnalyticSlice w x j A) (hA : 0 ≤ A) :
    |w x j| ≤ (991 / 992) * A := by
  have hs : LineSparse (fun s ↦ (c.extension s).re) (A / 2) c.delta c.radius := by
    apply le_trans (measure_mono ?_) c.sparse
    intro s hs
    refine ⟨hs.1, ?_⟩
    have ht := c.trace_eq s ⟨hs.1.1.le, hs.1.2.le⟩
    have hh : (32 / 65 : ℝ) * A ≤ A / 2 := by linarith
    have hlow := le_max_left (c.sign * w (linePoint x c.direction s) j) (0 : ℝ)
    have hreal : A / 2 < c.sign * w (linePoint x c.direction s) j := by
      rw [← ht]
      exact hs.2
    exact (hh.trans_lt hreal).trans_le hlow
  have h := analytic_component_contraction_of_sparse c.radius_pos hA
    c.delta_nonneg c.delta_lt c.analytic c.bound hs
  have hc := c.trace_eq 0 ⟨by linarith [c.radius_pos], c.radius_pos.le⟩
  simpa only [linePoint_zero, c.sign_at_center] using hc.symm.trans_le h

/-- The analytic and sparse observations are supplied at the same actual
running component maximum. Their physical derivation remains a hypothesis. -/
def PeakSparseAnalytic {m : ℕ} {nu T : ℝ} {u₀ : FourierVelocity}
    (c : TameSolutionOn nu m u₀ T) (B : ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : T3, ∀ j : Fin 3, ∀ A : ℝ,
    B < A → |fullVorticity (c.coefficients t) x j| = A →
    (∀ s ∈ Icc (0 : ℝ) t, ∀ y : T3, ∀ i : Fin 3,
      |fullVorticity (c.coefficients s) y i| ≤ A) →
    Nonempty (SignedAnalyticSlice (fullVorticity (c.coefficients t)) x j A)

/-- Joint continuity needed to attain a running component maximum on a
shorter closed interval, including its initial endpoint. -/
theorem continuous_components_of_tame {m : ℕ} {nu T : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    {S : ℝ} (_hS : 0 ≤ S) (hST : S < T) :
    Continuous (fun p : (Icc (0 : ℝ) S × T3) × Fin 3 ↦
      |fullVorticity (c.coefficients p.1.1) p.1.2 p.2|) := by
  obtain ⟨B, hB⟩ := c.sobolev_local S hST
  obtain ⟨E, hE⟩ := c.order_local S hST
  let s := restrictLocal c.toSolutionOn hST hB
  let g : Wavevector → ℝ := fun k ↦ Real.sqrt E * latticeDecayWeight k
  have hSum : Summable g := summable_latticeDecayWeight.mul_left _
  have h6 : ∀ t ∈ Icc (0 : ℝ) S, ∀ F : Finset Wavevector,
      velocityEnergy (2 + 4) F (s.coefficients t) ≤ E :=
    fun t ht F ↦ (velocityEnergy_le_of_order_le (by omega) _ F).trans (hE t ht F)
  have hc := continuous_fullVorticity_spaceTime s g hSum
    (fun t ht k ↦ orderMoment_le_latticeEnvelope 2 _ E (h6 t ht) k)
  apply continuous_prod_of_discrete_right.mpr
  intro j
  have hj : Continuous (fun v : R3 ↦ v j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
  exact (hj.comp hc).abs

/-- Sparse analytic peak slices bound every actual vorticity component
by the original threshold; a separate peak is not introduced at seams. -/
theorem component_le_of_peakSparseAnalytic {m : ℕ} {nu T : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    (B : ℝ) (hB : 0 ≤ B)
    (h₀ : ∀ x : T3, ∀ j : Fin 3, |fullVorticity (c.coefficients 0) x j| ≤ B)
    (hg : PeakSparseAnalytic c B) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) T)
    (x : T3) (j : Fin 3) : |fullVorticity (c.coefficients τ) x j| ≤ B := by
  let : Nonempty (Icc (0 : ℝ) τ) := ⟨⟨0, le_rfl, hτ.1⟩⟩
  let f : (Icc (0 : ℝ) τ × T3) × Fin 3 → ℝ :=
    fun p ↦ |fullVorticity (c.coefficients p.1.1) p.1.2 p.2|
  have hc : Continuous f := continuous_components_of_tame hm c hτ.1 hτ.2
  obtain ⟨p, _, hp⟩ := (isCompact_univ :
    IsCompact (univ : Set ((Icc (0 : ℝ) τ × T3) × Fin 3))).exists_isMaxOn
    (Set.univ_nonempty : (univ : Set ((Icc (0 : ℝ) τ × T3) × Fin 3)).Nonempty)
    hc.continuousOn
  let q : (Icc (0 : ℝ) τ × T3) × Fin 3 := ((⟨τ, hτ.1, le_rfl⟩, x), j)
  have htarget' : f q ≤ f p := hp (Set.mem_univ q)
  have htarget : |fullVorticity (c.coefficients τ) x j| ≤ f p := by
    simpa only [f, q] using htarget'
  suffices f p ≤ B from htarget.trans this
  by_contra hn
  have hBp : B < f p := lt_of_not_ge hn
  have ht0 : 0 < (p.1.1 : ℝ) := by
    have ht := p.1.1.2.1
    by_contra hz
    have he : (p.1.1 : ℝ) = 0 := le_antisymm (le_of_not_gt hz) ht
    have hinit := h₀ p.1.2 p.2
    dsimp only [f] at hBp
    rw [he] at hBp
    exact (not_lt_of_ge hinit) hBp
  have htT : (p.1.1 : ℝ) < T := p.1.1.2.2.trans_lt hτ.2
  have hb : ∀ s ∈ Icc (0 : ℝ) (p.1.1 : ℝ), ∀ y : T3, ∀ i : Fin 3,
      |fullVorticity (c.coefficients s) y i| ≤ f p := by
    intro s hs y i
    let q' : (Icc (0 : ℝ) τ × T3) × Fin 3 :=
      ((⟨s, hs.1, hs.2.trans p.1.1.2.2⟩, y), i)
    have he : f q' ≤ f p := hp (Set.mem_univ q')
    simpa only [f, q'] using he
  obtain ⟨slice⟩ := hg p.1.1 ⟨ht0, htT⟩ p.1.2 p.2 (f p) hBp rfl hb
  have hd := slice.component_contraction (hB.trans hBp.le)
  change f p ≤ (991 / 992) * f p at hd
  linarith

/-- A deliberately nonsharp conversion from three scalar component bounds
to the Euclidean norm used by the existing BKM consumer. -/
theorem euclidean_norm_le_three_mul {v : R3} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j : Fin 3, |v j| ≤ B) : ‖v‖ ≤ 3 * B := by
  have hs : ‖v‖ ^ 2 ≤ 3 * B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j : Fin 3, (v j) ^ 2 ≤ ∑ _j : Fin 3, B ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        calc
          (v j) ^ 2 = |v j| ^ 2 := (sq_abs _).symm
          _ ≤ B ^ 2 := (sq_le_sq₀ (abs_nonneg _) hB).mpr (hv j)
      _ = 3 * B ^ 2 := by simp
  nlinarith [norm_nonneg v, sq_nonneg B]

/-- The supremum in BKM is bounded before the time integral is taken. -/
theorem vorticitySup_le_of_peakSparseAnalytic {m : ℕ} {nu T : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    (B : ℝ) (hB : 0 ≤ B)
    (h₀ : ∀ x : T3, ∀ j : Fin 3, |fullVorticity u₀ x j| ≤ B)
    (hg : PeakSparseAnalytic c B) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) T) :
    vorticitySup (c.coefficients τ) ≤ 3 * B := by
  apply ciSup_le
  intro x
  apply euclidean_norm_le_three_mul hB
  intro j
  apply component_le_of_peakSparseAnalytic hm c B hB _ hg hτ x j
  simpa only [c.initial] using h₀

/-- One original threshold gives one finite BKM allowance for every
endpoint of the actual prefix. -/
theorem vorticitySup_integral_le_of_peakSparseAnalytic {m : ℕ} {nu T H : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    (B : ℝ) (hB : 0 ≤ B)
    (h₀ : ∀ x : T3, ∀ j : Fin 3, |fullVorticity u₀ x j| ≤ B)
    (hg : PeakSparseAnalytic c B) (hTH : T ≤ H)
    (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) T) :
    (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t)) ≤ 3 * B * H := by
  calc
    (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t))
        ≤ ∫ _t in (0 : ℝ)..τ, 3 * B := by
      apply intervalIntegral.integral_mono_on hτ.1
        ((continuousOn_vorticitySup_of_tame hm c hτ.1 hτ.2).intervalIntegrable_of_Icc hτ.1)
        (intervalIntegrable_const)
      intro t ht
      exact vorticitySup_le_of_peakSparseAnalytic hm c B hB h₀ hg
        ⟨ht.1, ht.2.trans_lt hτ.2⟩
    _ = 3 * B * τ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    _ ≤ 3 * B * H := mul_le_mul_of_nonneg_left (hτ.2.le.trans hTH) (by positivity)

/-- **Sparse analytic slices plus BKM on T3.** The slice hypothesis must
hold for every same-datum prefix, with the threshold fixed before it. -/
theorem exists_tameSolutionOn_past_horizon_of_peakSparseAnalytic
    {m : ℕ} {nu H : ℝ} {u₀ : FourierVelocity}
    (hm : 7 ≤ m) (hnu : 0 < nu) (hH : 0 < H)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (B : ℝ) (hB : 0 ≤ B)
    (h₀ : ∀ x : T3, ∀ j : Fin 3, |fullVorticity u₀ x j| ≤ B)
    (hgeom : ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T, PeakSparseAnalytic c B) :
    ∃ T, H < T ∧ Nonempty (TameSolutionOn nu m u₀ T) := by
  apply exists_tameSolutionOn_past_horizon_of_vorticitySup_bound hm hnu hH hr hd hz hE₀0 hE₀
    (3 * B * H)
  intro T hT c τ hτ
  exact vorticitySup_integral_le_of_peakSparseAnalytic hm c B hB h₀ (hgeom T hT c) hT τ hτ

/-- Original-data sparse analytic peak slices on every finite horizon
give the already constructed global periodic solution. -/
theorem nonempty_globalSolution_of_peakSparseAnalytic {m : ℕ} {nu : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 < nu)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (hgate : ∀ H, 0 < H → ∃ B : ℝ, 0 ≤ B ∧
      (∀ x : T3, ∀ j : Fin 3, |fullVorticity u₀ x j| ≤ B) ∧
      ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T, PeakSparseAnalytic c B) :
    Nonempty (GlobalSolution nu m u₀) := by
  apply nonempty_globalSolution_of_vorticitySup hm hnu hr hd hz hE₀0 hE₀
  intro H hH
  obtain ⟨B, hB, h₀, hg⟩ := hgate H hH
  exact ⟨3 * B * H, fun T hT c τ hτ ↦
    vorticitySup_integral_le_of_peakSparseAnalytic hm c B hB h₀ (hg T hT c) hT τ hτ⟩

/-- The conditional sparse analytic slice criterion reaches the existing
official periodic statement. No sparse-slice supply is asserted here. -/
theorem periodicStatementB_of_peakSparseAnalytic {m : ℕ} (hm : 7 ≤ m)
    (h : ∀ nu : ℝ, 0 < nu → ∀ u₀ : FourierVelocity, Admissible m u₀ →
      ∀ H, 0 < H → ∃ B : ℝ, 0 ≤ B ∧
        (∀ x : T3, ∀ j : Fin 3, |fullVorticity u₀ x j| ≤ B) ∧
        ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T, PeakSparseAnalytic c B) :
    OfficialPeriodicProblem.PeriodicStatementB := by
  apply FourierOfficialTheorems.periodicStatementB_of_periodicRegularity hm
  intro nu hnu u₀ hu
  obtain ⟨hr, hd, hz, E₀, hE₀⟩ := hu
  have hE₀0 : 0 ≤ E₀ := le_trans (by simp [velocityEnergy_eq]) (hE₀ ∅)
  exact nonempty_globalSolution_of_peakSparseAnalytic hm hnu hr hd hz hE₀0 hE₀
    (h nu hnu u₀ ⟨hr, hd, hz, E₀, hE₀⟩)

end Mettapedia.FluidDynamics.NavierStokes.PeriodicSparsenessContinuation
