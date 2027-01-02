import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarQuadratic
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFixedRoot
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft
import Mettapedia.Analysis.FiniteSumEnergy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Covariant quadratic stiffness of the actual averaged Wilson block

The exact Wilson quadratic coefficient is half the counting sum of squared
plaquette-holonomy first derivatives. The actual polar block contracts this
energy at every flat background, including inhomogeneous and noncentral ones.
No classification of torus holonomies or choice of Cartan diagonalizer is used.

The actual block derivative is its canonical path average plus an explicit
coarse gauge gradient. The canonical average contracts counting squared mass
by one quarter and transports gauge gradients through the actual connectors.
Gauge compensation preserves every soft mismatch. Their propagated curvature
cost is at most `32` times their total squared mass, independently of depth.
Consequently alpha/(alpha+32) times the coarse curvature is bounded by the
finest curvature plus alpha times all actual derivative mismatches.
The soft penalty and classical Wilson joint Hessians are identified exactly.

These are quadratic comparisons at compatible flat backgrounds. They do not
identify a full generated kinetic tensor with an identity-background reference,
prove a curved neighborhood or spatially weighted reserve, pay nonlinear
source-partition ratios or bad regions, or establish a repeatable RG step.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Filter
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedHessian
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock
open SU2WilsonBlockIntegration.Thermal
open MaxwellAveragedBlock (Cell cellPoint)
open MaxwellAveragedSoft (geometricWeight geometricWeight_nonneg geometricWeight_le softRate softRate_pos)

private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-! ## Exact quadratic limits and hard blocks -/

/-- The actual counting sum of squared plaquette-holonomy first derivatives. At a flat background its half is the Wilson quadratic Taylor coefficient. -/
def curvatureJet {n : ℕ} (U : ℝ → Field n) : ℝ :=
  ∑ p : Plaquette 4 n,
    ‖deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0‖^2

lemma contDiffAt_walk {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (x : Site 4 n) (ds : List (Fin 4)) :
    ContDiffAt ℝ 2 (fun t => quaternion (walk (U t) x ds)) 0 := by
  induction ds generalizing x with
  | nil => simpa only [walk, quaternion_one] using contDiffAt_const (c := (1 : ℍ))
  | cons μ ds ih =>
    simpa only [walk, quaternion_mul] using (hU (x, μ)).mul (ih (x + step μ))

lemma contDiffAt_path {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    ContDiffAt ℝ 2 (fun t => quaternion (path (U t) l ε)) 0 := by
  have hc (x : Site 4 n) := contDiffAt_walk U hU (doubleSite x) (directions ε)
  simpa only [path, connector, quaternion_mul, Function.comp_def, starL'_apply,
    SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((hc l.1).mul (hU (MaxwellAveragedBlock.cellPoint l.1 ε, l.2))).mul
      (hU (MaxwellAveragedBlock.cellPoint l.1 ε + step l.2, l.2))).mul
      ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contDiffAt.comp 0 (hc (l.1 + step l.2)))

lemma contDiffAt_holonomy {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (p : Plaquette 4 n) :
    ContDiffAt ℝ 2
      (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0 := by
  have hs (i : Fin 4) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contDiffAt.comp 0 (hU (linkAt p i))
  simpa only [holonomy, quaternion_mul, Function.comp_def, starL'_apply,
    SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((hU (linkAt p 0)).mul (hU (linkAt p 1))).mul (hs 2)).mul (hs 3)

lemma contDiffAt_action {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0) :
    ContDiffAt ℝ 2 (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (U t)) 0 := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply, potential_eq,
    scalar_eq_quaternion_re, ←realCLM_apply]
  exact ContDiffAt.sum (fun p _ => contDiffAt_const.sub
    (realCLM.contDiff.contDiffAt.comp 0 (contDiffAt_holonomy U hU p)))

lemma flat_holonomy {n : ℕ} (U : Field n)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction n U = 0) (p : Plaquette 4 n) :
    holonomy (fun i => U (linkAt p i)) = 1 := by
  apply (SU2WilsonAveragedEntropy.potential_zero_iff _).mp
  exact le_antisymm
    (by simpa only [hU] using SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n U p)
    (SU2WilsonBlockIntegration.potential_bounds _).1

lemma action_scaled_limit {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (U 0) = 0) :
    Tendsto (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n (U t) / t^2)
      (𝓝[≠] 0) (𝓝 ((1/2 : ℝ) * curvatureJet U)) := by
  have hp (p : Plaquette 4 n) : Tendsto
      (fun t : ℝ => SU2WilsonBlockIntegration.potential
        (holonomy (fun i => U t (linkAt p i))) / t^2)
      (𝓝[≠] 0) (𝓝 ((1/2 : ℝ) *
        ‖deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0‖^2)) := by
    have h0 : quaternion (holonomy (fun i => U 0 (linkAt p i))) = 1 := by
      rw [flat_holonomy (U 0) hflat p, quaternion_one]
    have hd := (contDiffAt_holonomy U hU p).differentiableAt (by norm_num)
    have h := ((hd.hasDerivAt.tendsto_slope).norm.pow 2).const_mul (1/2 : ℝ)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [SU2WilsonAveragedJets.scaled_potential ht0]
    simp only [slope_def_module, sub_zero, h0, SU2WilsonAveragedJets.scaled]
  simpa only [SU2WilsonAssembly.ScaleTwo.totalAction_apply, curvatureJet,
    sum_div, ←mul_sum] using tendsto_finsetSum univ (fun p _ => hp p)

lemma block_flat {n : ℕ} (U : Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U = 0) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U) = 0 := by
  have h := SU2WilsonAveragedCurvature.action_block_le U (ε := 0) (by norm_num)
    (fun p => by simpa only [hU] using
      SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction (doubleIndex n) U p)
  exact le_antisymm (by simpa [hU] using h)
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)

lemma contDiffAt_block_of_flat {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0)
    (l : Link 4 n) :
    ContDiffAt ℝ 2 (fun t => quaternion (SU2WilsonAveragedJets.block (U t) l)) 0 := by
  have hm : ContDiffAt ℝ 2 (fun t => mean (U t) l) 0 := by
    unfold mean
    exact (ContDiffAt.sum (fun ε _ => contDiffAt_path U hU l ε)).const_smul _
  have hn : mean (U 0) l ≠ 0 := by
    rw [SU2WilsonAveragedEntropy.zero_action_mean (U 0) hflat l]
    exact norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
  have h := ((hm.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hm
  apply h.congr_of_eventuallyEq
  filter_upwards [hm.continuousAt.eventually_ne hn] with t ht
  exact SU2WilsonAveragedJets.quaternion_polar ht

/-- Sharp quadratic curvature comparison for the actual polar block, at any flat background. -/
theorem curvatureJet_block_le {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0) :
    curvatureJet (fun t => SU2WilsonAveragedJets.block (U t)) ≤ curvatureJet U := by
  have hs := (contDiffAt_action U hU).continuousAt.tendsto
  rw [hflat] at hs
  have hcoef : Tendsto
      (fun t => (1 + 65536 * Real.sqrt
        (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t)))^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hr : Tendsto
        (fun t => Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hs).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero, one_pow] using ((hr.const_mul 65536).const_add 1).pow 2
  have hright := hcoef.mul (action_scaled_limit U hU hflat)
  have hleft := action_scaled_limit
    (fun t => SU2WilsonAveragedJets.block (U t))
    (contDiffAt_block_of_flat U hU hflat) (block_flat (U 0) hflat)
  have hle : (1/2 : ℝ) * curvatureJet (fun t => SU2WilsonAveragedJets.block (U t)) ≤
      1 * ((1/2 : ℝ) * curvatureJet U) := by
    apply le_of_tendsto_of_tendsto' hleft hright
    intro t
    have h := SU2WilsonAveragedCurvature.action_block_le (U t)
      (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)
      (fun p => SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction _ (U t) p)
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h (sq_nonneg t)
  linarith only [hle]

lemma iterate_flat (n : ℕ) : ∀ j (U : Field (scaleIndex n j)),
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) U = 0 →
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.iterate n j U) = 0 := by
  intro j
  induction j with
  | zero => intro U hU; exact hU
  | succ j ih => intro U hU; exact ih _ (block_flat U hU)

lemma contDiffAt_iterate_of_flat (n : ℕ) : ∀ j (U : ℝ → Field (scaleIndex n j)),
    (∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0) →
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (U 0) = 0 →
    ∀ l, ContDiffAt ℝ 2
      (fun t => quaternion (SU2WilsonAveragedJets.iterate n j (U t) l)) 0 := by
  intro j
  induction j with
  | zero => intro U hU _; exact hU
  | succ j ih =>
    intro U hU hflat
    exact ih (fun t => SU2WilsonAveragedJets.block (U t))
      (contDiffAt_block_of_flat U hU hflat) (block_flat (U 0) hflat)

/-- The coefficient one is fixed before volume, depth and every flat field curve. -/
theorem curvatureJet_iterate_le (n : ℕ) : ∀ j (U : ℝ → Field (scaleIndex n j)),
    (∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0) →
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (U 0) = 0 →
    curvatureJet (fun t => SU2WilsonAveragedJets.iterate n j (U t)) ≤ curvatureJet U := by
  intro j
  induction j with
  | zero => intro U _ _; exact le_rfl
  | succ j ih =>
    intro U hU hflat
    exact (ih (fun t => SU2WilsonAveragedJets.block (U t))
      (contDiffAt_block_of_flat U hU hflat) (block_flat (U 0) hflat)).trans
      (curvatureJet_block_le U hU hflat)

/-! ## Canonical averaging and the actual covariant tangent -/

/-- Quaternion conjugation in the source frame of a link. -/
def adjointAction (g : SU2) (a : ℍ) : ℍ := quaternion g * a * star (quaternion g)

lemma quaternion_mul_star_unit (g : SU2) : quaternion g * star (quaternion g) = 1 := by
  rw [←SU2WilsonAveragedLinearization.quaternion_inv_star,
    ←quaternion_mul, mul_inv_cancel, quaternion_one]

lemma quaternion_star_mul_unit (g : SU2) : star (quaternion g) * quaternion g = 1 := by
  rw [←SU2WilsonAveragedLinearization.quaternion_inv_star,
    ←quaternion_mul, inv_mul_cancel, quaternion_one]

lemma norm_adjointAction (g : SU2) (a : ℍ) : ‖adjointAction g a‖ = ‖a‖ := by
  simp only [adjointAction, norm_mul, norm_star, norm_quaternion, one_mul, mul_one]

lemma adjointAction_add (g : SU2) (a b : ℍ) :
    adjointAction g (a+b) = adjointAction g a + adjointAction g b := by
  simp only [adjointAction, mul_add, add_mul]

lemma adjointAction_mul (g h : SU2) (a : ℍ) :
    adjointAction (g*h) a = adjointAction g (adjointAction h a) := by
  simp only [adjointAction, quaternion_mul, star_mul, mul_assoc]

/-- The left-trivialized derivative of an actual SU(2) curve at zero. -/
def leftJet (f : ℝ → SU2) : ℍ :=
  deriv (fun t => quaternion (f t)) 0 * star (quaternion (f 0))

lemma leftJet_mul (f g : ℝ → SU2)
    (hf : ContDiffAt ℝ 2 (fun t => quaternion (f t)) 0)
    (hg : ContDiffAt ℝ 2 (fun t => quaternion (g t)) 0) :
    leftJet (fun t => f t * g t) = leftJet f + adjointAction (f 0) (leftJet g) := by
  have hd := ((hf.differentiableAt (by norm_num)).hasDerivAt.mul
    (hg.differentiableAt (by norm_num)).hasDerivAt).deriv
  simp only [Pi.mul_def] at hd
  unfold leftJet
  simp only [quaternion_mul]
  rw [hd, star_mul]
  change (_+_)*_ = _+_
  calc
    _ = (deriv (fun t => quaternion (f t)) 0 *
        (quaternion (g 0) * star (quaternion (g 0)))) * star (quaternion (f 0)) +
      quaternion (f 0) * (deriv (fun t => quaternion (g t)) 0 *
        star (quaternion (g 0))) * star (quaternion (f 0)) := by noncomm_ring
    _ = _ := by rw [quaternion_mul_star_unit, mul_one]; rfl

/-- Canonical transported two-link averaging. The actual polar Jacobian also contains a coarse gauge gradient. -/
def canonicalBlock {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) : Link 4 n → ℍ := fun l =>
  (1/16 : ℝ) • ∑ ε : Cell 4, adjointAction (connector B l.1 ε)
    (A (cellPoint l.1 ε, l.2) + adjointAction (B (cellPoint l.1 ε, l.2))
      (A (cellPoint l.1 ε + step l.2, l.2)))

/-- Counting squared mass on the current torus, without a volume normalization. -/
def countingMass {n : ℕ} (A : Link 4 n → ℍ) : ℝ := ∑ l, ‖A l‖^2

lemma canonicalBlock_point_sq_le {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) (x : Site 4 n) (μ : Fin 4) :
    ‖canonicalBlock B A (x,μ)‖^2 ≤ (1/8 : ℝ) * ∑ ε : Cell 4,
      (‖A (cellPoint x ε,μ)‖^2 + ‖A (cellPoint x ε+step μ,μ)‖^2) := by
  have hs := norm_sum_sq_le_card_mul_sum_norm_sq (univ : Finset (Cell 4))
    (fun ε => adjointAction (connector B x ε)
      (A (cellPoint x ε,μ)+adjointAction (B (cellPoint x ε,μ)) (A (cellPoint x ε+step μ,μ))))
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, norm_adjointAction] at hs
  have hp (ε : Cell 4) :
      ‖A (cellPoint x ε,μ)+adjointAction (B (cellPoint x ε,μ)) (A (cellPoint x ε+step μ,μ))‖^2 ≤
        2*‖A (cellPoint x ε,μ)‖^2+2*‖A (cellPoint x ε+step μ,μ)‖^2 := by
    have hn := norm_add_le (A (cellPoint x ε,μ))
      (adjointAction (B (cellPoint x ε,μ)) (A (cellPoint x ε+step μ,μ)))
    rw [norm_adjointAction] at hn
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hsquare, sq_nonneg (‖A (cellPoint x ε,μ)‖-‖A (cellPoint x ε+step μ,μ)‖)]
  have hsum := sum_le_sum (fun ε (_ : ε∈(univ : Finset (Cell 4))) => hp ε)
  change ‖(1/16 : ℝ) • _‖^2 ≤ _
  rw [norm_smul, mul_pow]
  norm_num
  simp only [sum_add_distrib, ←mul_sum] at hsum ⊢
  nlinarith only [hs, hsum]

/-- The canonical average contracts counting squared mass by one quarter at every background. -/
theorem countingMass_canonicalBlock_le {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) :
    countingMass (canonicalBlock B A) ≤ (1/4 : ℝ) * countingMass A := by
  have hp (μ : Fin 4) : (∑x : Site 4 n, ‖canonicalBlock B A (x,μ)‖^2) ≤
      (1/4 : ℝ) * ∑z : Site 4 (doubleIndex n), ‖A (z,μ)‖^2 := by
    calc
      _ ≤ ∑x : Site 4 n, (1/8 : ℝ) * ∑ε : Cell 4,
        (‖A (cellPoint x ε,μ)‖^2+‖A (cellPoint x ε+step μ,μ)‖^2) :=
        sum_le_sum (fun x _ => canonicalBlock_point_sq_le B A x μ)
      _ = _ := by
        rw [←mul_sum]
        simp_rw [sum_add_distrib]
        rw [MaxwellAveragedBlock.sum_cells (fun z => ‖A (z,μ)‖^2),
          MaxwellAveragedBlock.sum_cells_shift (fun z => ‖A (z,μ)‖^2) (step μ)]
        ring
  unfold countingMass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
    sum_comm (s := univ) (t := (univ : Finset (Fin 4))), mul_sum]
  exact sum_le_sum (fun μ _ => hp μ)

lemma leftJet_path {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (l : Link 4 n) (ε : Cell 4) :
    leftJet (fun t => path (U t) l ε) =
      leftJet (fun t => connector (U t) l.1 ε) +
      adjointAction (connector (U 0) l.1 ε)
        (leftJet (fun t => U t (cellPoint l.1 ε,l.2)) +
          adjointAction (U 0 (cellPoint l.1 ε,l.2))
            (leftJet (fun t => U t (cellPoint l.1 ε+step l.2,l.2)))) -
      adjointAction (path (U 0) l ε)
        (leftJet (fun t => connector (U t) (l.1+step l.2) ε)) := by
  let c (x : Site 4 n) (t : ℝ) := connector (U t) x ε
  let e (t : ℝ) := U t (cellPoint l.1 ε,l.2)
  let e' (t : ℝ) := U t (cellPoint l.1 ε+step l.2,l.2)
  have hc (x : Site 4 n) : ContDiffAt ℝ 2 (fun t => quaternion (c x t)) 0 :=
    contDiffAt_walk U hU (doubleSite x) (directions ε)
  have hce : ContDiffAt ℝ 2 (fun t => quaternion (c l.1 t * e t)) 0 := by
    simpa only [quaternion_mul] using (hc l.1).mul (hU (cellPoint l.1 ε,l.2))
  have heq : (fun t => path (U t) l ε * c (l.1+step l.2) t) =
      (fun t => (c l.1 t * e t) * e' t) := by
    funext t
    dsimp [c,e,e',path]
    group
  have hj := congrArg leftJet heq
  rw [leftJet_mul _ _ (contDiffAt_path U hU l ε) (hc (l.1+step l.2)),
    leftJet_mul _ _ hce (hU (cellPoint l.1 ε+step l.2,l.2)),
    leftJet_mul _ _ (hc l.1) (hU (cellPoint l.1 ε,l.2)),
    adjointAction_mul] at hj
  apply eq_sub_iff_add_eq.mpr
  simpa only [adjointAction_add, add_assoc, c, e, e'] using hj


lemma adjointAction_smul (g : SU2) (r : ℝ) (a : ℍ) :
    adjointAction g (r • a) = r • adjointAction g a := by
  simp only [adjointAction, mul_smul_comm, smul_mul_assoc]

lemma adjointAction_sum {ι : Type*} (s : Finset ι) (g : SU2) (a : ι → ℍ) :
    adjointAction g (∑ i ∈ s, a i) = ∑ i ∈ s, adjointAction g (a i) := by
  simp only [adjointAction, mul_sum, sum_mul]

lemma path_flat {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (l : Link 4 n) (ε : Cell 4) : path B l ε = WilsonDyadicGeometry.blockField B l := by
  rw [path_eq_gaugeFix_pair, SU2WilsonAveragedEntropy.zero_action_gaugeFix B hflat,
    referenceLift_pair]

lemma mean_hasDerivAt {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0) (l : Link 4 n) :
    HasDerivAt (fun t => mean (U t) l)
      ((1/16 : ℝ) • ∑ ε : Cell 4, deriv (fun t => quaternion (path (U t) l ε)) 0) 0 := by
  exact (HasDerivAt.fun_sum (fun ε (_ : ε ∈ (univ : Finset (Cell 4))) =>
    ((contDiffAt_path U hU l ε).differentiableAt (by norm_num)).hasDerivAt)).const_smul (1/16 : ℝ)

lemma path_deriv_orthogonal {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (l : Link 4 n) (ε : Cell 4) :
    ⟪quaternion (path (U 0) l ε), deriv (fun t => quaternion (path (U t) l ε)) 0⟫_ℝ = 0 := by
  have h := (((contDiffAt_path U hU l ε).differentiableAt (by norm_num)).hasDerivAt).norm_sq
  have he : (fun t => ‖quaternion (path (U t) l ε)‖^2) = (fun _ : ℝ => (1 : ℝ)) := by
    funext t; simp only [norm_quaternion, one_pow]
  rw [he] at h
  have hh := h.unique (hasDerivAt_const 0 (1 : ℝ))
  linarith only [hh]

lemma block_eq_blockField_of_flat {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0) :
    SU2WilsonAveragedJets.block B = WilsonDyadicGeometry.blockField B := by
  funext l
  apply quaternion_injective
  have hm := SU2WilsonAveragedEntropy.zero_action_mean B hflat l
  have hn : mean B l ≠ 0 := by
    rw [hm]
    exact norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num)
  change quaternion (SU2WilsonAveragedJets.polar (mean B l)) = _
  rw [SU2WilsonAveragedJets.quaternion_polar hn, hm, norm_quaternion, inv_one, one_smul]

lemma block_hasDerivAt_of_flat {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0)
    (l : Link 4 n) :
    HasDerivAt (fun t => quaternion (SU2WilsonAveragedJets.block (U t) l))
      (deriv (fun t => mean (U t) l) 0) 0 := by
  have hm := SU2WilsonAveragedEntropy.zero_action_mean (U 0) hflat l
  have hmd := mean_hasDerivAt U hU l
  have hmd' : HasDerivAt (fun t => mean (U t) l) (deriv (fun t => mean (U t) l) 0) 0 :=
    hmd.differentiableAt.hasDerivAt
  have hnorm : ‖mean (U 0) l‖ = 1 := by rw [hm, norm_quaternion]
  have hne : mean (U 0) l ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have hinner : ⟪mean (U 0) l, deriv (fun t => mean (U t) l) 0⟫_ℝ = 0 := by
    rw [hm, hmd.deriv, inner_smul_right, inner_sum]
    have hh (ε : Cell 4) :
        ⟪quaternion (blockField (U 0) l), deriv (fun t => quaternion (path (U t) l ε)) 0⟫_ℝ = 0 := by
      simpa only [path_flat (U 0) hflat] using path_deriv_orthogonal U hU l ε
    simp only [hh, sum_const_zero, mul_zero]
  have hnd : HasDerivAt (fun t => ‖mean (U t) l‖) 0 0 := by
    simpa only [hinner, zero_div] using hasDerivAt_norm hmd' hne
  have hp := (hnd.inv (by rw [hnorm]; norm_num)).smul hmd'
  simp only [Pi.inv_apply, neg_zero, zero_div, hnorm, inv_one,
    zero_smul, one_smul, add_zero] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [hmd.continuousAt.eventually_ne hne] with t ht
  exact SU2WilsonAveragedJets.quaternion_polar ht

lemma leftJet_block_eq_average {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0)
    (l : Link 4 n) :
    leftJet (fun t => SU2WilsonAveragedJets.block (U t) l) =
      (1/16 : ℝ) • ∑ ε : Cell 4, leftJet (fun t => path (U t) l ε) := by
  unfold leftJet
  dsimp only
  rw [(block_hasDerivAt_of_flat U hU hflat l).deriv,
    block_eq_blockField_of_flat (U 0) hflat, (mean_hasDerivAt U hU l).deriv]
  simp only [path_flat (U 0) hflat, smul_mul_assoc, sum_mul]

def gaugeGradient {n : ℕ} (B : Field n) (φ : Site 4 n → ℍ) : Link 4 n → ℍ :=
  fun l => φ l.1 - adjointAction (B l) (φ (l.1+step l.2))

def connectorJet {n : ℕ} (U : ℝ → Field (doubleIndex n)) (x : Site 4 n) : ℍ :=
  (1/16 : ℝ) • ∑ ε : Cell 4, leftJet (fun t => connector (U t) x ε)

/-- Exact derivative of the nonlinear polar block, with every common-endpoint connector contribution retained. -/
theorem leftJet_block_decomposition {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0) :
    (fun l => leftJet (fun t => SU2WilsonAveragedJets.block (U t) l)) =
      canonicalBlock (U 0) (fun e => leftJet (fun t => U t e)) +
        gaugeGradient (WilsonDyadicGeometry.blockField (U 0)) (connectorJet U) := by
  funext l
  rw [leftJet_block_eq_average U hU hflat l]
  simp_rw [leftJet_path U hU l, path_flat (U 0) hflat]
  simp only [sum_sub_distrib, sum_add_distrib, smul_add, smul_sub,
    Pi.add_apply, canonicalBlock, gaugeGradient, connectorJet,
    adjointAction_smul, adjointAction_sum]
  abel

lemma adjointAction_sub (g : SU2) (a b : ℍ) :
    adjointAction g (a-b) = adjointAction g a - adjointAction g b := by
  simp only [adjointAction, mul_sub, sub_mul]

lemma adjointAction_one (a : ℍ) : adjointAction 1 a = a := by
  simp only [adjointAction, quaternion_one, star_one, one_mul, mul_one]

def siteAverage {n : ℕ} (B : Field (doubleIndex n)) (φ : Site 4 (doubleIndex n) → ℍ)
    (x : Site 4 n) : ℍ := (1/16 : ℝ) • ∑ ε : Cell 4,
  adjointAction (connector B x ε) (φ (cellPoint x ε))

/-- Exact gauge descent for any pair of backgrounds with aligned ordered paths. -/
theorem canonicalBlock_gaugeGradient {n : ℕ} (B : Field (doubleIndex n)) (C : Field n)
    (halign : ∀ l ε, path B l ε = C l) (φ : Site 4 (doubleIndex n) → ℍ) :
    canonicalBlock B (gaugeGradient B φ) = gaugeGradient C (siteAverage B φ) := by
  funext l
  have hprod (ε : Cell 4) : connector B l.1 ε * B (cellPoint l.1 ε,l.2) *
      B (cellPoint l.1 ε+step l.2,l.2) = C l * connector B (l.1+step l.2) ε := by
    have h := congrArg (fun g => g * connector B (l.1+step l.2) ε) (halign l ε)
    simpa only [path, mul_assoc, inv_mul_cancel, mul_one] using h
  have hterm (ε : Cell 4) :
      adjointAction (connector B l.1 ε)
        (gaugeGradient B φ (cellPoint l.1 ε,l.2) +
          adjointAction (B (cellPoint l.1 ε,l.2))
            (gaugeGradient B φ (cellPoint l.1 ε+step l.2,l.2))) =
      adjointAction (connector B l.1 ε) (φ (cellPoint l.1 ε)) -
        adjointAction (C l) (adjointAction (connector B (l.1+step l.2) ε)
          (φ (cellPoint (l.1+step l.2) ε))) := by
    calc
      _ = adjointAction (connector B l.1 ε) (φ (cellPoint l.1 ε)) -
          adjointAction (connector B l.1 ε * B (cellPoint l.1 ε,l.2) *
            B (cellPoint l.1 ε+step l.2,l.2)) (φ (cellPoint l.1 ε+step l.2+step l.2)) := by
        simp only [gaugeGradient, adjointAction_sub, adjointAction_add, adjointAction_mul]
        abel
      _ = _ := by rw [hprod, adjointAction_mul, ←MaxwellAveragedBlock.cellPoint_step]
  dsimp only [canonicalBlock]
  simp_rw [hterm]
  simp only [sum_sub_distrib, smul_sub, gaugeGradient, siteAverage,
    adjointAction_smul, adjointAction_sum]

def fieldCurl {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) (p : Plaquette 4 n) : ℍ :=
  A (linkAt p 0) + adjointAction (B (linkAt p 0)) (A (linkAt p 1)) -
    adjointAction (B (linkAt p 3)) (A (linkAt p 2)) - A (linkAt p 3)

/-- Positive covariant curl energy. It agrees with the Wilson Hessian at a flat background; curvature contacts are not asserted to vanish elsewhere. -/
def fieldEnergy {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) : ℝ :=
  ∑ p : Plaquette 4 n, ‖fieldCurl B A p‖^2

lemma fieldCurl_add {n : ℕ} (B : Field n) (A D : Link 4 n → ℍ) (p : Plaquette 4 n) :
    fieldCurl B (A+D) p = fieldCurl B A p + fieldCurl B D p := by
  simp only [fieldCurl, Pi.add_apply, adjointAction_add]
  abel

lemma fieldCurl_gaugeGradient {n : ℕ} (B : Field n)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n B = 0)
    (φ : Site 4 n → ℍ) (p : Plaquette 4 n) :
    fieldCurl B (gaugeGradient B φ) p = 0 := by
  have hprod : B (linkAt p 0) * B (linkAt p 1) = B (linkAt p 3) * B (linkAt p 2) := by
    have h : holonomy (fun i => B (linkAt p i)) * B (linkAt p 3) * B (linkAt p 2) =
        B (linkAt p 0) * B (linkAt p 1) := by
      unfold holonomy
      group
    rw [flat_holonomy B hflat p, one_mul] at h
    exact h.symm
  have hsite : (linkAt p 1).1 + step (linkAt p 1).2 =
      (linkAt p 2).1 + step (linkAt p 2).2 := by
    change p.1 + step p.2.1.1 + step p.2.1.2 = p.1 + step p.2.1.2 + step p.2.1.1
    abel
  simp only [fieldCurl, gaugeGradient, adjointAction_sub]
  rw [←adjointAction_mul, ←adjointAction_mul, hprod, hsite]
  dsimp only [linkAt]
  apply Quaternion.ext <;> simp [adjointAction]

theorem fieldEnergy_add_gaugeGradient {n : ℕ} (B : Field n)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n B = 0)
    (A : Link 4 n → ℍ) (φ : Site 4 n → ℍ) :
    fieldEnergy B (A + gaugeGradient B φ) = fieldEnergy B A := by
  simp only [fieldEnergy, fieldCurl_add, fieldCurl_gaugeGradient B hflat, add_zero]

lemma leftJet_holonomy {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (U 0) = 0) (p : Plaquette 4 n) :
    leftJet (fun t => holonomy (fun i => U t (linkAt p i))) =
      fieldCurl (U 0) (fun e => leftJet (fun t => U t e)) p := by
  let H (t : ℝ) := holonomy (fun i => U t (linkAt p i))
  have hH := contDiffAt_holonomy U hU p
  have hH3 : ContDiffAt ℝ 2 (fun t => quaternion (H t * U t (linkAt p 3))) 0 := by
    simpa only [quaternion_mul] using hH.mul (hU (linkAt p 3))
  have heq : (fun t => (H t * U t (linkAt p 3)) * U t (linkAt p 2)) =
      (fun t => U t (linkAt p 0) * U t (linkAt p 1)) := by
    funext t
    dsimp [H,holonomy]
    group
  have hj := congrArg leftJet heq
  rw [leftJet_mul _ _ hH3 (hU (linkAt p 2)),
    leftJet_mul _ _ hH (hU (linkAt p 3)),
    leftJet_mul _ _ (hU (linkAt p 0)) (hU (linkAt p 1))] at hj
  have h0 : H 0 = 1 := flat_holonomy (U 0) hflat p
  simp only [h0, flat_holonomy (U 0) hflat p, adjointAction_one, one_mul] at hj
  unfold fieldCurl
  apply eq_sub_iff_add_eq.mpr
  apply eq_sub_iff_add_eq.mpr
  exact hj

theorem curvatureJet_eq_fieldEnergy {n : ℕ} (U : ℝ → Field n)
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (U 0) = 0) :
    curvatureJet U = fieldEnergy (U 0) (fun e => leftJet (fun t => U t e)) := by
  have hd (p : Plaquette 4 n) :
      deriv (fun t => quaternion (holonomy (fun i => U t (linkAt p i)))) 0 =
        fieldCurl (U 0) (fun e => leftJet (fun t => U t e)) p := by
    have h := leftJet_holonomy U hU hflat p
    simpa only [leftJet, flat_holonomy (U 0) hflat p,
      quaternion_one, star_one, mul_one] using h
  simp only [curvatureJet, fieldEnergy, hd]

theorem fieldEnergy_canonicalBlock_le_of_curve {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀ e, ContDiffAt ℝ 2 (fun t => quaternion (U t e)) 0)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) = 0) :
    fieldEnergy (blockField (U 0)) (canonicalBlock (U 0) (fun e => leftJet (fun t => U t e))) ≤
      fieldEnergy (U 0) (fun e => leftJet (fun t => U t e)) := by
  have hb : SU2WilsonAssembly.ScaleTwo.totalAction n (blockField (U 0)) = 0 := by
    rw [←block_eq_blockField_of_flat (U 0) hflat]
    exact block_flat (U 0) hflat
  have h := curvatureJet_block_le U hU hflat
  rw [curvatureJet_eq_fieldEnergy _ (contDiffAt_block_of_flat U hU hflat) (block_flat (U 0) hflat),
    curvatureJet_eq_fieldEnergy U hU hflat,
    block_eq_blockField_of_flat (U 0) hflat,
    leftJet_block_decomposition U hU hflat,
    fieldEnergy_add_gaugeGradient _ hb] at h
  exact h

lemma fieldCurl_norm_sq_le {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) (p : Plaquette 4 n) :
    ‖fieldCurl B A p‖^2 ≤ 4 * ∑ i : Fin 4, ‖A (linkAt p i)‖^2 := by
  have h := norm_sum_sq_le_card_mul_sum_norm_sq (univ : Finset (Fin 4))
    (fun i => (![A (linkAt p 0), adjointAction (B (linkAt p 0)) (A (linkAt p 1)),
      -adjointAction (B (linkAt p 3)) (A (linkAt p 2)), -A (linkAt p 3)] : Fin 4 → ℍ) i)
  simpa [fieldCurl, Fin.sum_univ_four, norm_adjointAction, sub_eq_add_neg] using h

theorem fieldEnergy_le_countingMass {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) :
    fieldEnergy B A ≤ 24 * countingMass A := by
  calc
    _ ≤ ∑ p : Plaquette 4 n, 4 * ∑ i : Fin 4, ‖A (linkAt p i)‖^2 :=
      sum_le_sum (fun p _ => fieldCurl_norm_sq_le B A p)
    _ = _ := by
      rw [←mul_sum, SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => ‖A e‖^2)]
      unfold countingMass
      ring

lemma leftJet_re_zero (f : ℝ → SU2)
    (hf : ContDiffAt ℝ 2 (fun t => quaternion (f t)) 0) : (leftJet f).re = 0 := by
  have h := ((hf.differentiableAt (by norm_num)).hasDerivAt).norm_sq
  have he : (fun t => ‖quaternion (f t)‖^2) = (fun _ : ℝ => (1 : ℝ)) := by
    funext t; simp only [norm_quaternion, one_pow]
  rw [he] at h
  have hh := h.unique (hasDerivAt_const 0 (1 : ℝ))
  unfold leftJet
  rw [←Quaternion.inner_def, real_inner_comm]
  linarith only [hh]

lemma adjointAction_re (g : SU2) (a : ℍ) : (adjointAction g a).re = a.re := by
  have hc (p q : ℍ) : (p*q).re = (q*p).re := by
    simp only [Quaternion.re_mul]
    ring
  unfold adjointAction
  rw [hc, ←mul_assoc, quaternion_star_mul_unit, one_mul]

lemma canonicalBlock_re_zero {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) (hA : ∀ e, (A e).re = 0) (l : Link 4 n) :
    (canonicalBlock B A l).re = 0 := by
  change realCLM (canonicalBlock B A l) = 0
  unfold canonicalBlock
  rw [map_smul, map_sum]
  simp [realCLM_apply, adjointAction_re, hA]

lemma gaugeGradient_re_zero {n : ℕ} (B : Field n)
    (φ : Site 4 n → ℍ) (hφ : ∀ x, (φ x).re = 0) (l : Link 4 n) :
    (gaugeGradient B φ l).re = 0 := by
  simp [gaugeGradient, adjointAction_re, hφ]

/-- Actual Lie variation. Pure imaginary inputs are realized exactly; general inputs are projected to their imaginary part. -/
def leftVariation {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) (t : ℝ) : Field n :=
  fun e => expChart (t • vectorL (A e)) * B e

lemma leftVariation_zero {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) :
    leftVariation B A 0 = B := by
  funext e
  simp only [leftVariation, zero_smul, expChart_zero, one_mul]

lemma contDiff_leftVariation {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) (e : Link 4 n) :
    ContDiff ℝ 2 (fun t => quaternion (leftVariation B A t e)) := by
  simpa only [leftVariation, quaternion_mul] using
    (contDiff_expChart (vectorL (A e))).mul contDiff_const

lemma contDiffAt_leftVariation {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) (e : Link 4 n) :
    ContDiffAt ℝ 2 (fun t => quaternion (leftVariation B A t e)) 0 :=
  (contDiff_leftVariation B A e).contDiffAt

lemma leftJet_leftVariation {n : ℕ} (B : Field n) (A : Link 4 n → ℍ)
    (hA : ∀ e, (A e).re = 0) (e : Link 4 n) :
    leftJet (fun t => leftVariation B A t e) = A e := by
  have hi : imaginary (vectorL (A e)) = A e := by
    rw [imaginary_vectorL, ←Quaternion.sub_re_self, hA]
    simp only [Quaternion.coe_zero, sub_zero]
  have hd : deriv (fun t : ℝ => quaternion (expChart (t • vectorL (A e))) * quaternion (B e)) 0 =
      imaginary (vectorL (A e)) * quaternion (B e) := by
    simpa only [Pi.mul_def] using ((hasDerivAt_expChart (vectorL (A e))).mul_const (quaternion (B e))).deriv
  unfold leftJet
  dsimp only
  simp only [leftVariation, quaternion_mul]
  rw [hd]
  simp only [zero_smul, expChart_zero, quaternion_one, one_mul]
  rw [mul_assoc, quaternion_mul_star_unit, mul_one, hi]

/-- The canonical average contracts physical curvature energy at every flat background, without choosing a Cartan frame. -/
theorem fieldEnergy_canonicalBlock_le {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (A : Link 4 (doubleIndex n) → ℍ) (hA : ∀ e, (A e).re = 0) :
    fieldEnergy (blockField B) (canonicalBlock B A) ≤ fieldEnergy B A := by
  have h := fieldEnergy_canonicalBlock_le_of_curve (leftVariation B A)
    (contDiffAt_leftVariation B A) (by rw [leftVariation_zero]; exact hflat)
  simpa only [leftVariation_zero, leftJet_leftVariation B A hA] using h

/-! ## Gauge-compensated soft histories -/

lemma countingMass_nonneg {n : ℕ} (A : Link 4 n → ℍ) : 0 ≤ countingMass A :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma fieldEnergy_nonneg {n : ℕ} (B : Field n) (A : Link 4 n → ℍ) : 0 ≤ fieldEnergy B A :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma canonicalBlock_add {n : ℕ} (B : Field (doubleIndex n))
    (A D : Link 4 (doubleIndex n) → ℍ) :
    canonicalBlock B (A+D) = canonicalBlock B A + canonicalBlock B D := by
  funext l
  simp only [canonicalBlock, Pi.add_apply]
  rw [←smul_add, ←sum_add_distrib]
  refine congrArg (fun q : ℍ => (1 / 16 : ℝ) • q) ?_
  apply sum_congr rfl
  intro ε _
  simp only [adjointAction_add]
  abel

lemma gaugeGradient_add {n : ℕ} (B : Field n) (φ ψ : Site 4 n → ℍ) :
    gaugeGradient B (φ+ψ) = gaugeGradient B φ + gaugeGradient B ψ := by
  funext l
  simp only [gaugeGradient, Pi.add_apply, adjointAction_add]
  abel

/-- Successive canonical averages on the actual changing-volume tori. Gauge corrections are accounted for separately. -/
def canonicalIterate (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    (j : ℕ) → (Link 4 (scaleIndex n j) → ℍ) → Link 4 n → ℍ
  | 0, A => A
  | j+1, A => canonicalIterate n B j (canonicalBlock (B (j+1)) A)

def siteIterate (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    (j : ℕ) → (Site 4 (scaleIndex n j) → ℍ) → Site 4 n → ℍ
  | 0, φ => φ
  | j+1, φ => siteIterate n B j (siteAverage (B (j+1)) φ)

lemma canonicalIterate_add (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    ∀ j (A D : Link 4 (scaleIndex n j) → ℍ),
      canonicalIterate n B j (A+D) = canonicalIterate n B j A + canonicalIterate n B j D := by
  intro j
  induction j with
  | zero => intro A D; rfl
  | succ j ih =>
    intro A D
    change canonicalIterate n B j (canonicalBlock _ (A+D)) = _
    rw [canonicalBlock_add, ih]
    rfl

lemma canonicalIterate_mass_le (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℍ),
      countingMass (canonicalIterate n B j A) ≤ (1/4 : ℝ)^j * countingMass A := by
  intro j
  induction j with
  | zero => intro A; simp only [canonicalIterate, pow_zero, one_mul]; exact le_rfl
  | succ j ih =>
    intro A
    calc
      _ ≤ (1/4 : ℝ)^j * countingMass (canonicalBlock (B (j+1)) A) := ih _
      _ ≤ (1/4 : ℝ)^j * ((1/4 : ℝ)*countingMass A) :=
        mul_le_mul_of_nonneg_left (countingMass_canonicalBlock_le _ _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

lemma canonicalIterate_re_zero (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℍ), (∀ e, (A e).re = 0) →
      ∀ e, (canonicalIterate n B j A e).re = 0 := by
  intro j
  induction j with
  | zero => intro A hA; exact hA
  | succ j ih =>
    intro A hA
    exact ih _ (canonicalBlock_re_zero _ _ hA)

lemma canonicalIterate_energy_le (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k))
    (hflat : ∀ k, SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k) = 0)
    (hscale : ∀ k, blockField (B (k+1)) = B k) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℍ), (∀ e, (A e).re = 0) →
      fieldEnergy (B 0) (canonicalIterate n B j A) ≤ fieldEnergy (B j) A := by
  intro j
  induction j with
  | zero => intro A _; exact le_rfl
  | succ j ih =>
    intro A hA
    calc
      _ ≤ fieldEnergy (B j) (canonicalBlock (B (j+1)) A) :=
        ih _ (canonicalBlock_re_zero _ _ hA)
      _ ≤ _ := by
        have h := fieldEnergy_canonicalBlock_le (B (j+1)) (hflat (j+1)) A hA
        rwa [hscale j] at h

lemma canonicalIterate_gaugeGradient (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k))
    (hflat : ∀ k, SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k) = 0)
    (hscale : ∀ k, blockField (B (k+1)) = B k) :
    ∀ j (φ : Site 4 (scaleIndex n j) → ℍ),
      canonicalIterate n B j (gaugeGradient (B j) φ) =
        gaugeGradient (n:=n) (B 0) (siteIterate n B j φ) := by
  intro j
  induction j with
  | zero => intro φ; rfl
  | succ j ih =>
    intro φ
    have hp (l : Link 4 (scaleIndex n j)) (ε : MaxwellAveragedBlock.Cell 4) :
        path (B (j+1)) l ε = B j l := by
      rw [path_flat _ (hflat (j+1)), hscale j]
    change canonicalIterate n B j (canonicalBlock (B (j+1)) (gaugeGradient (B (j+1)) φ)) = _
    rw [canonicalBlock_gaugeGradient _ _ hp, ih]
    rfl

lemma square_norm_sum_add_le {ι : Type*} [Fintype ι] (A D : ι → ℍ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : (∑ i, ‖A i‖^2)≤a*x) (hD : (∑ i, ‖D i‖^2)≤b*y) :
    (∑ i, ‖A i+D i‖^2)≤(a+b)*(x+y) := by
  calc
    _ ≤ ∑ i, (‖A i‖+‖D i‖)^2 := by
      apply sum_le_sum
      intro i _
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := MaxwellAveragedSoft.square_sum_add_le _ _ ha hb hx hy hA hD

lemma fieldEnergy_add_le {n : ℕ} (B : Field n) (A D : Link 4 n → ℍ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : fieldEnergy B A≤a*x) (hD : fieldEnergy B D≤b*y) :
    fieldEnergy B (A+D)≤(a+b)*(x+y) := by
  simp only [fieldEnergy, fieldCurl_add]
  exact square_norm_sum_add_le _ _ ha hb hx hy hA hD

/-- Derivative of the actual polar block along the stated Lie variation. -/
def blockDerivative {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) : Link 4 n → ℍ :=
  fun l => leftJet (fun t => SU2WilsonAveragedJets.block (leftVariation B A t) l)

/-- The site correction produced by differentiating the ordered endpoint connectors. -/
def connectorCorrection {n : ℕ} (B : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → ℍ) : Site 4 n → ℍ :=
  connectorJet (leftVariation B A)

theorem blockDerivative_eq {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (A : Link 4 (doubleIndex n) → ℍ) (hA : ∀ e, (A e).re = 0) :
    blockDerivative B A = canonicalBlock B A + gaugeGradient (blockField B) (connectorCorrection B A) := by
  have h := leftJet_block_decomposition (leftVariation B A) (contDiffAt_leftVariation B A)
    (by rw [leftVariation_zero]; exact hflat)
  simp only [leftVariation_zero, leftJet_leftVariation B A hA] at h
  funext l
  change leftJet (fun t => SU2WilsonAveragedJets.block (leftVariation B A t) l) = _
  convert congrFun h l using 1; rfl

/-- Coarse and all finer left-trivialized link tangents, with every intermediate parent retained. -/
def JetHistory (n : ℕ) : ℕ → Type
  | 0 => Link 4 n → ℍ
  | j+1 => (Link 4 (scaleIndex n (j+1)) → ℍ) × JetHistory n j

def jetFinest (n : ℕ) : (j : ℕ) → JetHistory n j → Link 4 (scaleIndex n j) → ℍ
  | 0, A => A
  | _+1, h => h.1

def jetCoarse (n : ℕ) : (j : ℕ) → JetHistory n j → Link 4 n → ℍ
  | 0, A => A
  | j+1, h => jetCoarse n j h.2

def PureHistory (n : ℕ) : (j : ℕ) → JetHistory n j → Prop
  | 0, A => ∀ e, (A e).re = 0
  | j+1, h => (∀ e, (h.1 e).re = 0) ∧ PureHistory n j h.2

lemma PureHistory.finest {n j : ℕ} {h : JetHistory n j} (hp : PureHistory n j h) :
    ∀ e, (jetFinest n j h e).re = 0 := by
  cases j with
  | zero => exact hp
  | succ j => exact hp.1

/-- Parent tangent minus the derivative of the actual polar block of its child. -/
def jetMismatch (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) (j : ℕ)
    (h : JetHistory n (j+1)) : Link 4 (scaleIndex n j) → ℍ :=
  jetFinest n j h.2 - blockDerivative (B (j+1)) h.1

/-- The sum of all actual derivative mismatch squared masses. -/
def jetPenalty (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    (j : ℕ) → JetHistory n j → ℝ
  | 0, _ => 0
  | j+1, h => jetPenalty n B j h.2 + countingMass (jetMismatch n B j h)

/-- Canonical propagation of the actual mismatches. The coarse reconstruction also retains an explicit gauge gradient. -/
def jetError (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    (j : ℕ) → JetHistory n j → Link 4 n → ℍ
  | 0, _ => 0
  | j+1, h => jetError n B j h.2 + canonicalIterate n B j (jetMismatch n B j h)

lemma jetPenalty_nonneg (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    ∀ j (h : JetHistory n j), 0 ≤ jetPenalty n B j h := by
  intro j
  induction j with
  | zero => intro h; exact le_rfl
  | succ j ih => intro h; exact add_nonneg (ih _) (countingMass_nonneg _)

theorem countingMass_jetError_le (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k)) :
    ∀ j (h : JetHistory n j),
      countingMass (jetError n B j h) ≤ geometricWeight j * jetPenalty n B j h := by
  intro j
  induction j with
  | zero =>
    intro h
    simp only [jetError, countingMass, Pi.zero_apply, norm_zero, zero_pow (by decide : 2≠0),
      sum_const_zero, jetPenalty, mul_zero]
    exact le_rfl
  | succ j ih =>
    intro h
    exact square_norm_sum_add_le _ _ (geometricWeight_nonneg j) (by positivity)
      (jetPenalty_nonneg n B j h.2) (countingMass_nonneg _) (ih _)
      (canonicalIterate_mass_le n B j _)

/-- The full coarse tangent is the propagated finest tangent plus every propagated mismatch and a proved gauge correction. -/
theorem jetCoarse_compensated (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k))
    (hflat : ∀ k, SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k) = 0)
    (hscale : ∀ k, blockField (B (k+1)) = B k) :
    ∀ j (h : JetHistory n j), PureHistory n j h → ∃ φ : Site 4 n → ℍ,
      jetCoarse n j h = canonicalIterate n B j (jetFinest n j h) + jetError n B j h +
        gaugeGradient (n:=n) (B 0) φ := by
  intro j
  induction j with
  | zero =>
    intro h _
    refine ⟨0, ?_⟩
    funext l
    simp only [jetCoarse, jetFinest, canonicalIterate, jetError, gaugeGradient,
      Pi.zero_apply, adjointAction, mul_zero, zero_mul, sub_zero, Pi.add_apply, add_zero]
  | succ j ih =>
    intro h hp
    obtain ⟨φ, hφ⟩ := ih h.2 hp.2
    let ψ := connectorCorrection (B (j+1)) h.1
    refine ⟨φ + siteIterate n B j ψ, ?_⟩
    have he : jetFinest n j h.2 = canonicalBlock (B (j+1)) h.1 + jetMismatch n B j h +
        gaugeGradient (B j) ψ := by
      rw [jetMismatch, blockDerivative_eq _ (hflat (j+1)) _ hp.1, hscale j]
      dsimp only [ψ]
      abel
    change jetCoarse n j h.2 = canonicalIterate n B j (canonicalBlock (B (j+1)) h.1) +
      (jetError n B j h.2 + canonicalIterate n B j (jetMismatch n B j h)) + gaugeGradient (n:=n) (B 0) _
    rw [hφ, he, canonicalIterate_add, canonicalIterate_add,
      canonicalIterate_gaugeGradient n B hflat hscale, gaugeGradient_add]
    abel

/-- Depth-uniform physical quadratic stiffness at arbitrary compatible flat backgrounds. The finest Wilson term and every actual soft mismatch remain. -/
theorem uniform_covariant_history_coercivity {α : ℝ} (hα : 0<α)
    (n : ℕ) (B : (k : ℕ) → Field (scaleIndex n k))
    (hflat : ∀ k, SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k) = 0)
    (hscale : ∀ k, blockField (B (k+1)) = B k)
    (j : ℕ) (h : JetHistory n j) (hp : PureHistory n j h) :
    softRate α * fieldEnergy (B 0) (jetCoarse n j h) ≤
      fieldEnergy (B j) (jetFinest n j h) + α * jetPenalty n B j h := by
  have hP := jetPenalty_nonneg n B j h
  have herror : fieldEnergy (B 0) (jetError n B j h) ≤ 32 * jetPenalty n B j h := by
    have hm := countingMass_jetError_le n B j h
    have hw := mul_le_mul_of_nonneg_right (geometricWeight_le j) hP
    have hc := fieldEnergy_le_countingMass (B 0) (jetError n B j h)
    nlinarith only [hm, hw, hc]
  have hnoise : fieldEnergy (B 0) (jetError n B j h) ≤ (32/α) * (α * jetPenalty n B j h) := by
    convert herror using 1
    field_simp
  have hf := canonicalIterate_energy_le n B hflat hscale j (jetFinest n j h) hp.finest
  have he := fieldEnergy_add_le (B 0) (canonicalIterate n B j (jetFinest n j h)) (jetError n B j h)
    (a:=1) (b:=32/α) (x:=fieldEnergy (B j) (jetFinest n j h)) (y:=α*jetPenalty n B j h)
    (by norm_num) (div_nonneg (by norm_num) hα.le) (fieldEnergy_nonneg _ _)
    (mul_nonneg hα.le hP) (by simpa only [one_mul] using hf) hnoise
  obtain ⟨φ, hφ⟩ := jetCoarse_compensated n B hflat hscale j h hp
  have hE : fieldEnergy (B 0) (jetCoarse n j h) =
      fieldEnergy (B 0) (canonicalIterate n B j (jetFinest n j h) + jetError n B j h) := by
    rw [hφ, fieldEnergy_add_gaugeGradient _ (hflat 0)]
  rw [←hE] at he
  have hi := mul_le_mul_of_nonneg_left he (softRate_pos hα).le
  have hc : softRate α*(1+32/α) = 1 := by unfold softRate; field_simp
  simpa only [←mul_assoc, hc, one_mul] using hi

lemma softJetEnergy_leftVariation {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (A : Link 4 n → ℍ) (hA : ∀ e, (A e).re = 0)
    (D : Link 4 (doubleIndex n) → ℍ) :
    SU2WilsonAveragedHaarQuadratic.softJetEnergy
      (leftVariation (blockField B) A) (leftVariation B D) =
      countingMass (A - blockDerivative B D) := by
  have hu : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (leftVariation B D 0) = 0 := by
    rwa [leftVariation_zero]
  have hb0 (l : Link 4 n) : SU2WilsonAveragedJets.block (leftVariation B D 0) l = blockField B l := by
    rw [leftVariation_zero, block_eq_blockField_of_flat B hflat]
  have ha (l : Link 4 n) : A l =
      deriv (fun t => quaternion (leftVariation (blockField B) A t l)) 0 *
        star (quaternion (blockField B l)) := by
    have h := leftJet_leftVariation (blockField B) A hA l
    unfold leftJet at h
    simpa only [leftVariation_zero] using h.symm
  have hd (l : Link 4 n) : blockDerivative B D l =
      deriv (fun t => mean (leftVariation B D t) l) 0 * star (quaternion (blockField B l)) := by
    unfold blockDerivative leftJet
    dsimp only
    rw [(block_hasDerivAt_of_flat (leftVariation B D) (contDiffAt_leftVariation B D) hu l).deriv,
      hb0 l]
  unfold SU2WilsonAveragedHaarQuadratic.softJetEnergy countingMass
  apply sum_congr rfl
  intro l _
  rw [Pi.sub_apply, ha l, hd l, ←sub_mul, norm_mul, norm_star, norm_quaternion, mul_one]

/-- The mismatch norm is exactly the second variation of the actual soft penalty. -/
theorem softPenalty_hessian_leftVariation {n : ℕ} (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (A : Link 4 n → ℍ) (hA : ∀ e, (A e).re = 0)
    (D : Link 4 (doubleIndex n) → ℍ) :
    HasDerivAt (deriv (fun t => softPenalty (leftVariation (blockField B) A t) (leftVariation B D t)))
      (countingMass (A-blockDerivative B D)) 0 := by
  have h := SU2WilsonAveragedHaarQuadratic.softPenalty_hessian_of_aligned_curve
    (leftVariation (blockField B) A) (leftVariation B D)
    (contDiff_leftVariation _ _) (contDiff_leftVariation _ _)
    (by intro l ε; rw [leftVariation_zero, leftVariation_zero, path_flat B hflat])
  change HasDerivAt _ (SU2WilsonAveragedHaarQuadratic.softJetEnergy
    (leftVariation (blockField B) A) (leftVariation B D)) 0 at h
  rwa [softJetEnergy_leftVariation B hflat A hA D] at h

/-- Actual one-step classical Wilson/soft Hessian, with the Taylor coefficient equal to half this second derivative. -/
theorem classicalAction_hessian_leftVariation {n : ℕ} (α : ℝ) (B : Field (doubleIndex n))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) B = 0)
    (A : Link 4 n → ℍ) (hA : ∀ e, (A e).re = 0)
    (D : Link 4 (doubleIndex n) → ℍ) (hD : ∀ e, (D e).re = 0) :
    HasDerivAt (deriv (fun t => classicalAction α
      (leftVariation (blockField B) A t) (leftVariation B D t)))
      (fieldEnergy B D+α*countingMass (A-blockDerivative B D)) 0 := by
  have hu : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (leftVariation B D 0) = 0 := by
    rwa [leftVariation_zero]
  have h := SU2WilsonAveragedHaarQuadratic.classical_hessian_of_flat_aligned_curve α
    (leftVariation (blockField B) A) (leftVariation B D)
    (contDiff_leftVariation _ _) (contDiff_leftVariation _ _) hu
    (by intro l ε; rw [leftVariation_zero, leftVariation_zero, path_flat B hflat])
  change HasDerivAt _ (curvatureJet (leftVariation B D)+
    α*SU2WilsonAveragedHaarQuadratic.softJetEnergy
      (leftVariation (blockField B) A) (leftVariation B D)) 0 at h
  rw [curvatureJet_eq_fieldEnergy _ (contDiffAt_leftVariation _ _) hu,
    leftVariation_zero, softJetEnergy_leftVariation B hflat A hA D] at h
  have he : (fun e => leftJet (fun t => leftVariation B D t e)) = D := by
    funext e
    exact leftJet_leftVariation B D hD e
  rwa [he] at h

/-- Concrete compatible histories exist over every flat retained field, using the existing rooted reference family. -/
theorem uniform_reference_history_coercivity {α : ℝ} (hα : 0<α)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (j : ℕ) (h : JetHistory n j) (hp : PureHistory n j h) :
    softRate α * fieldEnergy V (jetCoarse n j h) ≤
      fieldEnergy (SU2WilsonAveragedFixedRoot.referenceFamily n V j) (jetFinest n j h) +
        α * jetPenalty n (SU2WilsonAveragedFixedRoot.referenceFamily n V) j h := by
  let B := SU2WilsonAveragedFixedRoot.referenceFamily n V
  have hflat : ∀ k, SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k) = 0 := by
    intro k
    induction k with
    | zero => exact hV
    | succ k ih =>
      change SU2WilsonAssembly.ScaleTwo.totalAction _ (WilsonBlockGauge.referenceLift (B k)) = 0
      rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift, ih, mul_zero]
  have hscale (k : ℕ) : blockField (B (k+1)) = B k := by
    exact WilsonBlockGauge.blockField_referenceLift _
  exact uniform_covariant_history_coercivity hα n B hflat hscale j h hp

end Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison
