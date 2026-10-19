import MettapediaNS.CIVAngularMean
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local smooth extensions on physical cylinders

A product of time and radial spatial bump functions equals one on a
smaller rotation-invariant cylinder and is supported inside the original
cylinder. Multiplication by this cutoff constructs a genuine global
smooth extension without imposing an equation outside the physical region.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalCutoff

open Set Filter Function Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget CIVAngularMean
open scoped Topology ContDiff

/-- An open physical time cylinder, with its spatial ball centred on
the fixed rotation axis. -/
def cylinder (a b r : ℝ) : Set SpaceTime := Ioo a b ×ˢ ball (0 : Space) r

theorem cylinder_isOpen (a b r : ℝ) : IsOpen (cylinder a b r) := isOpen_Ioo.prod isOpen_ball

theorem cylinder_rot {a b r : ℝ} {q : SpaceTime} (hq : q ∈ cylinder a b r) (θ : ℝ) :
    (q.1, rot θ q.2) ∈ cylinder a b r := by
  refine ⟨hq.1, ?_⟩
  simpa only [mem_ball, dist_zero_right, norm_rot] using hq.2

/-- A compact inner cylinder admits a smooth extension agreeing on a
larger OPEN rotation-invariant neighbourhood. Its time depth need not
be comparable to its distance from either outer time boundary. -/
theorem exists_inner_cylinder_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) {f : SpaceTime → F} {a b r α β ρ : ℝ}
    (hf : ContDiffOn ℝ n f (cylinder a b r))
    (ha : a < α) (hαβ : α < β) (hb : β < b) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ Ω : Set SpaceTime, IsOpen Ω ∧
      (Icc α β ×ˢ closedBall (0 : Space) ρ) ⊆ Ω ∧ Ω ⊆ cylinder a b r ∧
      (∀ q ∈ Ω, ∀ θ, (q.1, rot θ q.2) ∈ Ω) ∧
      ∃ g : SpaceTime → F, ContDiff ℝ n g ∧ EqOn f g Ω := by
  let ε := min (α - a) (b - β) / 4
  let t := (α + β) / 2
  let d := (β - α) / 2
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by norm_num)
  have hεa : 2 * ε < α - a := by dsimp [ε]; linarith [min_le_left (α - a) (b - β)]
  have hεb : 2 * ε < b - β := by dsimp [ε]; linarith [min_le_right (α - a) (b - β)]
  have hd : 0 < d := by dsimp [d]; linarith
  let ri := (ρ + r) / 2
  let ro := (ri + r) / 2
  have hri : 0 < ri := by dsimp [ri]; linarith
  have hρri : ρ < ri := by dsimp [ri]; linarith
  have hriro : ri < ro := by dsimp [ri, ro]; linarith
  have hror : ro < r := by dsimp [ri, ro]; linarith
  let ψ : ContDiffBump t := ⟨d + ε, d + 2 * ε, by positivity, by linarith⟩
  let η : ContDiffBump (0 : Space) := ⟨ri, ro, hri, hriro⟩
  let χ : SpaceTime → ℝ := fun q => ψ q.1 * η q.2
  have hχ : ContDiff ℝ n χ := (ψ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
  let K : Set SpaceTime := closedBall t (d + 2 * ε) ×ˢ closedBall (0 : Space) ro
  have hs : support χ ⊆ K := by
    intro q hq
    change ψ q.1 * η q.2 ≠ 0 at hq
    have hh := mul_ne_zero_iff.mp hq
    constructor
    · change q.1 ∈ closedBall t ψ.rOut
      apply ball_subset_closedBall
      rw [← ψ.support_eq]
      exact hh.1
    · change q.2 ∈ closedBall (0 : Space) η.rOut
      apply ball_subset_closedBall
      rw [← η.support_eq]
      exact hh.2
  have hts : tsupport χ ⊆ K := closure_minimal hs (isClosed_closedBall.prod isClosed_closedBall)
  have hK : K ⊆ cylinder a b r := by
    intro q hq
    have hh : |q.1 - t| ≤ d + 2 * ε := by simpa only [mem_closedBall, Real.dist_eq] using hq.1
    have hh' := abs_le.mp hh
    have hta : a < q.1 := by dsimp [t, d] at hh'; linarith
    have htb : q.1 < b := by dsimp [t, d] at hh'; linarith
    refine ⟨⟨hta, htb⟩, ?_⟩
    have hn : ‖q.2‖ ≤ ro := by simpa only [mem_closedBall, dist_zero_right] using hq.2
    exact mem_ball_zero_iff.mpr (hn.trans_lt hror)
  let Ω := cylinder (α - ε) (β + ε) ri
  have hΩ : IsOpen Ω := cylinder_isOpen _ _ _
  have hone : ∀ q ∈ Ω, χ q = 1 := by
    intro q hq
    have hqt : q.1 ∈ closedBall t ψ.rIn := by
      change |q.1 - t| ≤ d + ε
      apply abs_le.mpr
      dsimp [t, d]
      constructor <;> linarith [hq.1.1, hq.1.2]
    have hqx : q.2 ∈ closedBall (0 : Space) η.rIn := ball_subset_closedBall hq.2
    exact (congrArg₂ (· * ·) (ψ.one_of_mem_closedBall hqt) (η.one_of_mem_closedBall hqx)).trans (mul_one 1)
  let g : SpaceTime → F := fun q => χ q • f q
  have hg : ContDiff ℝ n g := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hf.contDiffAt ((cylinder_isOpen a b r).mem_nhds (hK (hts hq))))
    · have he : χ =ᶠ[𝓝 q] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hq
      have he' : g =ᶠ[𝓝 q] (fun _ => 0) := he.mono (fun y hy => by simp [g, hy])
      exact contDiffAt_const.congr_of_eventuallyEq he'
  refine ⟨Ω, hΩ, ?_, ?_, (fun q hq θ => cylinder_rot hq θ), g, hg, ?_⟩
  · intro q hq
    refine ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ?_⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq.2).trans_lt hρri)
  · intro q hq
    have hχq : q ∈ support χ := by rw [mem_support, hone q hq]; norm_num
    exact hK (subset_closure hχq |> hts)
  · intro q hq
    simp [g, hone q hq]

/-- A local smooth field admits a globally smooth extension agreeing
on an open rotation-invariant neighbourhood of the whole observation
orbit. The neighbourhood remains inside the original physical cylinder. -/
theorem exists_cylinder_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) {f : SpaceTime → F} {a b r t : ℝ} {x : Space}
    (hf : ContDiffOn ℝ n f (cylinder a b r)) (ht : t ∈ Ioo a b) (hx : ‖x‖ < r) :
    ∃ Ω : Set SpaceTime, IsOpen Ω ∧ (t, x) ∈ Ω ∧ Ω ⊆ cylinder a b r ∧
      (∀ q ∈ Ω, ∀ θ, (q.1, rot θ q.2) ∈ Ω) ∧
      ∃ g : SpaceTime → F, ContDiff ℝ n g ∧ EqOn f g Ω := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  let ρ := (‖x‖ + r) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hαβ : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg x]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  obtain ⟨Ω, ho, hi, hs, hr, g, hg, he⟩ := exists_inner_cylinder_extension n hf ha hαβ hb hρ hρr
  refine ⟨Ω, ho, hi ?_, hs, hr, g, hg, he⟩
  refine ⟨⟨by dsimp [α]; linarith [ht.1], by dsimp [β]; linarith [ht.2]⟩, ?_⟩
  apply mem_closedBall_zero_iff.mpr
  dsimp [ρ]
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalCutoff
