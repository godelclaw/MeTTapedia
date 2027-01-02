import Mettapedia.ProbabilityTheory.LocalConvexity
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalKinetic
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality

/-!
# The center of the actual Wilson conditional chart

The reference lift of a curved retained field need not be stationary for
the fine Wilson action. Its force is proportional to the retained
plaquette chords. The normalized kernel and logarithmic Haar Jacobian
remain part of the conditional Hamiltonian.

The full chart Hessian has interaction range four in the ancestor-cell
circle metric, and a counting-mass upper bound with coefficient
`beta * (2^30 + 64 exp 2)`. The local convexity estimate and a spatially
weighted inward direction locate every product-chart minimum within
`centerConstant * p / sqrt beta` at each independent root coordinate.
All constants precede volume, retained fields and tangent directions.

At the explicit `centerThreshold p`, an interior stationary minimum
exists within half the fixed chart radius, for every retained field with
plaquette chords at most `p / sqrt beta` and every `4 <= alpha <= 8`.
This locates the Lebesgue-coordinate Hamiltonian minimum with its Haar
Jacobian retained. It does not assert that the full Haar conditional law
is supported on the chart, or prove a normalized source estimate for
generated actions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedKernel SU2WilsonAveragedCurvature SU2WilsonAveragedEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional WilsonConditionalKinetic

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

lemma unit_first_inner {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    (hunit : ∀ t, ‖f t‖ = 1) : ⟪f 0, deriv f 0⟫_ℝ = 0 := by
  have hd := ((hf.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
  have hh := hd.norm_sq
  have he : (fun t => ‖f t‖ ^ 2) = (fun _ : ℝ => (1 : ℝ)) := by
    funext t; rw [hunit, one_pow]
  rw [he] at hh
  have hu := hh.unique (hasDerivAt_const 0 (1 : ℝ))
  linarith only [hu]

lemma potential_first_bound {f : ℝ → SU2} {a θ : ℝ}
    (hf : UnitCurveJet (fun t => quaternion (f t)) 0 a)
    (hθ : ‖quaternion (f 0) - 1‖ ≤ θ) :
    |deriv (fun t => potential (f t)) 0| ≤ θ * a := by
  have hu := unit_first_inner hf.smooth hf.unit
  have hd := (hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 0)
  have he := (hasDerivAt_const 0 (1 : ℝ)).sub (realCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hi := abs_real_inner_le_norm (quaternion (f 0) - 1)
    (deriv (fun t => quaternion (f t)) 0)
  rw [inner_sub_left, hu, inner_one, zero_sub] at hi
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hθ
  have hb := hi.trans (mul_le_mul hθ hf.speed (norm_nonneg _) hθ0)
  have he' : HasDerivAt (fun t => potential (f t))
      (-(deriv (fun t => quaternion (f t)) 0).re) 0 := by
    convert! he using 1
    · funext t
      simp only [Thermal.potential_eq, scalar_eq_quaternion_re, Pi.sub_apply,
        Function.comp_apply]
      rfl
    · simp only [zero_sub]
      rfl
  rw [he'.deriv]
  exact hb

lemma rootedAmplitude_sum (n : ℕ) (a : RootIndex n → ℝ) :
    (∑ e : Link 4 (doubleIndex n), rootedAmplitude n a e) = ∑ i, a i := by
  rw [← (blockIndexEquiv 4 n).sum_comp (fun e => rootedAmplitude n a e)]
  simp only [rootedAmplitude, Equiv.symm_apply_apply, Fintype.sum_sum_type,
    sum_const_zero, zero_add]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : UnusedLink 4 n => IsTree j.val)
    (fun j => if hj : IsTree j.val then (0 : ℝ) else a (.inr ⟨j, hj⟩))]
  have ht (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) :
      (if hj : IsTree j.val.val then (0 : ℝ) else a (.inr ⟨j.val, hj⟩)) = 0 := by
    rw [dite_eq_left j.property]
  have hc (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      (if hj : IsTree j.val.val then (0 : ℝ) else a (.inr ⟨j.val, hj⟩)) = a (.inr j) := by
    rw [dite_eq_right j.property]
  simp only [ht, hc, sum_const_zero, zero_add]

/-- Only fine reference plaquettes incident to the varied links enter
the bound on the actual Wilson force at alignment. -/
theorem action_force_bound_of_active_chord (n : ℕ) (V : Field n) {θ : ℝ}
    (A : Tangent n)
    (hV : ∀ p : Plaquette 4 (doubleIndex n),
      (∃ i : Fin 4, rootedAmplitude n (fun k => 3 * ‖A k‖) (linkAt p i) ≠ 0) →
      ‖quaternion (holonomy (fun i => referenceLift V (linkAt p i))) - 1‖ ≤ θ) :
    |fderiv ℝ (fun B : Tangent n =>
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0 A| ≤
      18 * θ * ∑ i, ‖A i‖ := by
  let U (t : ℝ) := rootedChart n V (t • A)
  let a := rootedAmplitude n (fun i => 3 * ‖A i‖)
  have hj (p : Plaquette 4 (doubleIndex n)) :=
    relativeUnitCurveJet_holonomy U U a (rootedRay_jet n V A) p
  have hf (p : Plaquette 4 (doubleIndex n)) :
      DifferentiableAt ℝ (fun t => potential (holonomy (fun i => U t (linkAt p i)))) 0 :=
    ((contDiff_potential _ (hj p).left.smooth).differentiable (by norm_num)).differentiableAt
  have hb (p : Plaquette 4 (doubleIndex n)) :
      |deriv (fun t => potential (holonomy (fun i => U t (linkAt p i)))) 0| ≤
        θ * ∑ i : Fin 4, a (linkAt p i) := by
    by_cases h : ∃ i : Fin 4, a (linkAt p i) ≠ 0
    · apply potential_first_bound (hj p).left
      simpa only [U, zero_smul, rootedChart_zero] using hV p h
    · have hsum : (∑ i : Fin 4, a (linkAt p i)) = 0 := by
        exact sum_eq_zero fun i _ => not_not.mp (fun hi => h ⟨i, hi⟩)
      have hd := potential_first_bound (hj p).left
        (le_rfl : ‖quaternion (holonomy (fun i => U 0 (linkAt p i))) - 1‖ ≤ _)
      simpa only [hsum, mul_zero] using hd
  have hd : deriv (fun t => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t)) 0 =
      fderiv ℝ (fun B : Tangent n =>
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0 A := by
    have h := (((contDiff_action_rootedChart n V).differentiable (by simp)).differentiableAt
      (x := 0)).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ => t • A) A 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const A
    have h' : HasFDerivAt (fun B : Tangent n =>
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B))
        (fderiv ℝ (fun B : Tangent n =>
          SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0)
        ((fun t : ℝ => t • A) 0) := by simpa only [zero_smul] using h
    exact (h'.comp_hasDerivAt (0 : ℝ) hc).deriv
  rw [← hd]
  simp_rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  change |deriv (fun t => ∑ p : Plaquette 4 (doubleIndex n),
    potential (holonomy (fun i => U t (linkAt p i)))) 0| ≤ _
  have hs : HasDerivAt (fun t => ∑ p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i => U t (linkAt p i))))
      (∑ p, deriv (fun t => potential (holonomy (fun i => U t (linkAt p i)))) 0) 0 := by
    exact HasDerivAt.fun_sum (fun p (_ : p ∈ (univ : Finset (Plaquette 4 (doubleIndex n)))) =>
      (hf p).hasDerivAt)
  rw [hs.deriv]
  calc
    _ ≤ ∑ p, |deriv (fun t => potential (holonomy (fun i => U t (linkAt p i)))) 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, θ * ∑ i : Fin 4, a (linkAt p i) := sum_le_sum (fun p _ => hb p)
    _ = _ := by
      rw [← mul_sum, sum_linkAt_total, rootedAmplitude_sum]
      simp only [← mul_sum]
      ring

/-- The Wilson force bound under a common retained curvature threshold. -/
theorem action_force_bound (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (A : Tangent n) :
    |fderiv ℝ (fun B : Tangent n =>
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0 A| ≤
      18 * θ * ∑ i, ‖A i‖ :=
  action_force_bound_of_active_chord n V A (fun p _ => fine_reference_chord V hθ hV p)

def hamiltonian (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) : ℝ :=
  fixedLogHamiltonian n 0 β α V B

def chartCorrection (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) : ℝ :=
  fixedLogHamiltonian n 0 β α V B -
    β * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)

lemma chartCorrection_eq (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) :
    chartCorrection n β α V B =
      β * α * softPenalty V (rootedChart n V B) +
      (∑ l : Link 4 n, radialRemainder (α * β) ‖mean (rootedChart n V B) l‖) +
      ∑ i : RootIndex n, haarPotential (B i) := by
  unfold chartCorrection fixedLogHamiltonian
  rw [fixedChartCost_eq_classical]
  change β * (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B) +
    α * softPenalty V (rootedChart n V B)) +
    (∑ l : Link 4 n, radialRemainder (α * β) ‖mean (rootedChart n V B) l‖) + _ - β * _ = _
  ring_nf
  rfl

/-- Both the exact normalized-kernel correction and Haar correction are
stationary at the reference lift, even when the retained field is curved. -/
lemma chartCorrection_localMin (n : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (V : Field n) : IsLocalMin (chartCorrection n β α V) 0 := by
  have he : chartCorrection n β α V 0 = ∑ _i : RootIndex n, haarPotential 0 := by
    rw [chartCorrection_eq, rootedChart_zero, softPenalty_referenceLift]
    simp only [mean_referenceLift, norm_quaternion, radialRemainder, mul_one, sub_self,
      sum_const_zero, mul_zero, zero_add, Pi.zero_apply]
  filter_upwards [Metric.ball_mem_nhds (0 : Tangent n) Real.pi_pos] with B hB
  rw [he, chartCorrection_eq]
  have hsoft := mul_nonneg (mul_nonneg hβ hα) (softPenalty_nonneg V (rootedChart n V B))
  have hnorm : 0 ≤ ∑ l : Link 4 n,
      radialRemainder (α * β) ‖mean (rootedChart n V B) l‖ :=
    sum_nonneg (fun l _ => radialRemainder_nonneg (mul_nonneg hα hβ) (norm_mean_le _ l))
  have hhaar : (∑ _i : RootIndex n, haarPotential 0) ≤ ∑ i, haarPotential (B i) := by
    apply sum_le_sum
    intro i _
    apply haarPotential_minimum
    exact (norm_le_pi_norm B i).trans_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hB)
  linarith only [hsoft, hnorm, hhaar]

lemma logHamiltonian_force_eq (n : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (V : Field n) (A : Tangent n) :
    fderiv ℝ (hamiltonian n β α V) 0 A =
      β * fderiv ℝ (fun B : Tangent n =>
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0 A := by
  have hlog := (contDiffAt_logHamiltonian n 0 β α V 0 (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 66) (by simp)).differentiableAt (by norm_num)
  have hact := ((contDiff_action_rootedChart n V).differentiable (by simp)).differentiableAt (x := 0)
  have hlog' : DifferentiableAt ℝ (fun B : Tangent n => fixedLogHamiltonian n 0 β α V B) 0 := hlog
  have hc := hlog'.hasFDerivAt.sub (hact.hasFDerivAt.const_mul β)
  have hc' : HasFDerivAt (chartCorrection n β α V)
      (fderiv ℝ (fun B : Tangent n => fixedLogHamiltonian n 0 β α V B) 0 -
        β • fderiv ℝ (fun B : Tangent n =>
          SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V B)) 0) 0 := hc
  have hz := congrArg (fun L : (Tangent n) →L[ℝ] ℝ => L A)
    ((chartCorrection_localMin n hβ hα V).hasFDerivAt_eq_zero hc')
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply] at hz
  have he := sub_eq_zero.mp hz
  exact he

theorem logHamiltonian_force_bound (n : ℕ) {β α θ : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (V : Field n)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (A : Tangent n) :
    |fderiv ℝ (hamiltonian n β α V) 0 A| ≤
      (18 * β * θ) * ∑ i, ‖A i‖ := by
  rw [logHamiltonian_force_eq n hβ hα V A, abs_mul, abs_of_nonneg hβ]
  exact (mul_le_mul_of_nonneg_left (action_force_bound n V hθ hV A) hβ).trans_eq (by ring)

lemma potential_second_bound {f : ℝ → SU2} {a : ℝ}
    (hf : UnitCurveJet (fun t => quaternion (f t)) 0 a) :
    |deriv (deriv (fun t => potential (f t))) 0| ≤ a ^ 2 := by
  have he : (fun t => potential (f t)) = (fun t => 1 - (quaternion (f t)).re) := by
    funext t; simp only [Thermal.potential_eq, scalar_eq_quaternion_re]
  rw [he, deriv2_oneMinusReal hf.smooth, abs_neg]
  have hi := abs_real_inner_le_norm (1 : ℍ) (deriv (deriv (fun t => quaternion (f t))) 0)
  rw [inner_one, norm_one, one_mul] at hi
  exact hi.trans hf.acceleration

lemma action_second_bound (n : ℕ) (V : Field n) (A : Tangent n) :
    |deriv (deriv (fun t : ℝ =>
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V (t • A)))) 0| ≤
      216 * SU2HaarLaplace.coordinateMass A := by
  let U (t : ℝ) := rootedChart n V (t • A)
  let a := rootedAmplitude n (fun i => 3 * ‖A i‖)
  have hj (p : Plaquette 4 (doubleIndex n)) :=
    relativeUnitCurveJet_holonomy U U a (rootedRay_jet n V A) p
  let f (p : Plaquette 4 (doubleIndex n)) (t : ℝ) :=
    potential (holonomy (fun i => U t (linkAt p i)))
  have he : (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t)) =
      (fun t => ∑ p, f p t) := by
    funext t; exact SU2WilsonAssembly.ScaleTwo.totalAction_apply _ _
  rw [he, deriv2_sum f (fun p => (contDiff_potential _ (hj p).left.smooth).contDiffAt)]
  calc
    _ ≤ ∑ p, |deriv (deriv (f p)) 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, (∑ i : Fin 4, a (linkAt p i)) ^ 2 :=
      sum_le_sum (fun p _ => potential_second_bound (hj p).left)
    _ ≤ ∑ p, 4 * ∑ i : Fin 4, (a (linkAt p i)) ^ 2 := by
      apply sum_le_sum
      intro p _
      simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 4 => a (linkAt p i))
    _ = _ := by
      rw [← mul_sum, sum_linkAt_total (fun e => (a e) ^ 2)]
      change 4 * (6 * MaxwellAveragedGap.mass a) = _
      rw [rootedAmplitude_mass]
      simp only [mul_pow, ← mul_sum, SU2HaarLaplace.coordinateMass]
      ring

lemma centered_soft_second (P : SU2WilsonAveragedHessian.PathIndex → ℝ → ℍ) (a : SU2WilsonAveragedHessian.PathIndex → ℝ)
    (hP : ∀ ε, UnitCurveJet (P ε) 0 (a ε)) (h0 : ∀ ε, P ε 0 = 1) :
    |deriv (deriv (fun t => ‖meanCurve P t‖ - (meanCurve P t).re)) 0| ≤
      (1 / 16 : ℝ) * ∑ ε, (a ε) ^ 2 := by
  have hr := meanCurve_tangent_re P (fun ε => (hP ε).smooth) (fun ε => (hP ε).unit) h0
  rw [deriv2_normMinusReal (contDiff_meanCurve P (fun ε => (hP ε).smooth))
    (by rw [meanCurve_zero P h0]; exact one_ne_zero), meanCurve_zero P h0]
  simp only [normRealSecond, norm_one, inner_one, hr, zero_pow (by decide : 2 ≠ 0),
    sub_zero, div_one, inv_one, one_smul, sub_self, inner_zero_left, add_zero]
  rw [abs_of_nonneg (sq_nonneg ‖deriv (meanCurve P) 0‖)]
  exact (meanCurve_jet_bounds P a 0 hP).1

lemma softPenalty_second_bound (n : ℕ) (V : Field n) (A : Tangent n) :
    |deriv (deriv (fun t : ℝ => softPenalty V (rootedChart n V (t • A)))) 0| ≤
      2313 * SU2HaarLaplace.coordinateMass A := by
  let U (t : ℝ) := rootedChart n V (t • A)
  let a := rootedAmplitude n (fun i => 3 * ‖A i‖)
  let P (l : Link 4 n) (ε : SU2WilsonAveragedHessian.PathIndex) (t : ℝ) := quaternion ((V l)⁻¹ * path (U t) l ε)
  have hj (l : Link 4 n) (ε : SU2WilsonAveragedHessian.PathIndex) :
      UnitCurveJet (P l ε) 0 (pathBudget a l ε) := by
    have h := (UnitCurveJet.const (V l)⁻¹ 0).mul
      (unitCurveJet_path U a 0 (fun e => (rootedRay_jet n V A e).left) l ε)
    simpa only [P, zero_add, quaternion_mul] using h
  have h0 (l : Link 4 n) (ε : SU2WilsonAveragedHessian.PathIndex) : P l ε 0 = 1 := by
    dsimp only [P, U]
    rw [zero_smul, rootedChart_zero, path_referenceLift, inv_mul_cancel, quaternion_one]
  let f (l : Link 4 n) (t : ℝ) := ‖meanCurve (P l) t‖ - (meanCurve (P l) t).re
  have hf (l : Link 4 n) : ContDiffAt ℝ 2 (f l) 0 := by
    exact contDiffAt_normMinusReal (P l) (fun ε => (hj l ε).smooth)
      (by rw [meanCurve_zero _ (h0 l)]; exact one_ne_zero)
  have he : (fun t : ℝ => softPenalty V (U t)) = (fun t => ∑ l, f l t) := by
    funext t
    exact sum_congr rfl (fun l _ => (centered_mean_soft U (fun _ => V) l t).symm)
  rw [he, deriv2_sum f hf]
  calc
    _ ≤ ∑ l, |deriv (deriv (f l)) 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Link 4 n, (1 / 16 : ℝ) * ∑ ε, (pathBudget a l ε) ^ 2 :=
      sum_le_sum (fun l _ => centered_soft_second (P l) _ (hj l) (h0 l))
    _ = (1 / 16 : ℝ) * (∑ l : Link 4 n, ∑ ε, (0 + pathBudget a l ε) ^ 2) := by
      simp only [zero_add, ← mul_sum]
    _ ≤ (1 / 16 : ℝ) * (4112 * MaxwellAveragedGap.mass a +
        32 * MaxwellAveragedGap.mass (fun _ : Link 4 n => (0 : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_parent_pathBudget_sq_le a (fun _ => 0)) (by norm_num)
    _ = _ := by
      rw [rootedAmplitude_mass]
      simp only [MaxwellAveragedGap.mass, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
        mul_zero, add_zero, mul_pow, ← mul_sum, SU2HaarLaplace.coordinateMass]
      ring

def hessianUpper : ℝ := 1073741824 + 64 * Real.exp 2

lemma hessianUpper_pos : 0 < hessianUpper := by unfold hessianUpper; positivity

theorem logHamiltonian_second_bound (n : ℕ) {α β r : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (V : Field n) (B A : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ r) :
    |deriv (deriv (fun t : ℝ => fixedLogHamiltonian n 0 β α V (B + t • A))) 0| ≤
      β * hessianUpper * SU2HaarLaplace.coordinateMass A := by
  have hW := action_second_bound n V A
  have hP := softPenalty_second_bound n V A
  have hclass : |deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (t • A))) 0| ≤
      (216 + 2313 * α) * SU2HaarLaplace.coordinateMass A := by
    have he : (fun t : ℝ => fixedChartAction n 0 α V (t • A)) =
        (fun t => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V (t • A)) +
          α * softPenalty V (rootedChart n V (t • A))) := rfl
    have hc : ContDiffAt ℝ 2
        (fun B : Tangent n => softPenalty V (rootedChart n V B)) 0 :=
      (contDiffAt_penalty n 0 V 0 (wellCentered_fixedChart n 0 V 0
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 66) (by simp))).of_le (by simp)
    have hs : ContDiffAt ℝ 2
        (fun t : ℝ => α * softPenalty V (rootedChart n V (t • A))) 0 := by
      have hh : ContDiffAt ℝ 2 (fun B : Tangent n => softPenalty V (rootedChart n V B))
          ((fun t : ℝ => t • A) 0) := by simpa only [zero_smul] using hc
      have hs0 : ContDiffAt ℝ 2 (fun t : ℝ => softPenalty V (rootedChart n V (t • A))) 0 :=
        ContDiffAt.comp (g := fun B : Tangent n => softPenalty V (rootedChart n V B))
          (f := fun t : ℝ => t • A) (0 : ℝ) hh (by fun_prop)
      exact contDiffAt_const.mul hs0
    have hw : ContDiffAt ℝ 2
        (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
          (rootedChart n V (t • A))) 0 :=
      ((contDiff_action_rootedChart n V).of_le (by simp)).contDiffAt.comp 0 (by fun_prop)
    rw [he, deriv_deriv_add_of_contDiffAt hw hs]
    rw [deriv2_const_mul]
    have hαP : |α * deriv (deriv (fun t : ℝ => softPenalty V (rootedChart n V (t • A)))) 0| ≤
        α * (2313 * SU2HaarLaplace.coordinateMass A) := by
      rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hP hα
    exact (abs_add_le _ _).trans ((add_le_add hW hαP).trans_eq (by ring))
  have hvar := fixedChartAction_hessian_variation hα n 0 V B A hr hrsmall hB
  have herr := fixedLogHamiltonian_second_error n 0
    (mul_nonneg hα (by linarith : 0 ≤ β)) V B A hr hrsmall hB
  have hmass : 0 ≤ SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcur := (abs_le.mp hvar)
  have hcl := (abs_le.mp hclass)
  have htotal := (abs_le.mp herr)
  have hc : (216 + 2313 * α) + 16777216 * (1 + α) * r ≤ 268435456 := by
    have hr1 : r ≤ 1 := by linarith
    nlinarith only [hα, hα8, hr1, mul_nonneg (sub_nonneg.mpr hr1) (add_nonneg zero_le_one hα)]
  have hp := mul_le_mul_of_nonneg_right hc hmass
  have hcb : |deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (B + t • A))) 0| ≤
      268435456 * SU2HaarLaplace.coordinateMass A := by
    rw [abs_le]
    constructor <;> linarith only [hcur.1, hcur.2, hcl.1, hcl.2, hp]
  have hbabs : |β * deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (B + t • A))) 0| ≤
      β * (268435456 * SU2HaarLaplace.coordinateMass A) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ β by linarith)]
    exact mul_le_mul_of_nonneg_left hcb (by linarith)
  have hbc := abs_le.mp hbabs
  have hd := mul_le_mul_of_nonneg_right hβ
    (mul_nonneg (show 0 ≤ 4194304 + 64 * Real.exp 2 by positivity) hmass)
  have hβmass : 0 ≤ β * SU2HaarLaplace.coordinateMass A := mul_nonneg (by linarith) hmass
  rw [abs_le]
  constructor <;> unfold hessianUpper <;> nlinarith only [hbc.1, hbc.2,
    htotal.1, htotal.2, hd, hβmass]

open SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames
open Mettapedia.ProbabilityTheory.LocalConvexity

lemma rootLink_eq_freeEdge (n : ℕ) (i : RootIndex n) : rootLink n i = freeEdge n i := by
  cases i with
  | inl l => exact blockIndexEquiv_second l
  | inr c => exact blockIndexEquiv_unused c.val

def factorOrigin (n : ℕ) : FactorIndex n 0 → Link 4 n
  | .inl p => projectLink n 1 (p.1, 0)
  | .inr l => l

lemma root_factor_distance (n : ℕ) (f : FactorIndex n 0) (i : RootIndex n)
    (hi : i ∈ factorSupport n 0 f) : dist (origin n 0 i) (factorOrigin n f) ≤ 2 := by
  cases f with
  | inl p =>
    simp only [factorSupport, fineSupport, finestSupport, Finset.mem_biUnion] at hi
    obtain ⟨e, he, hi⟩ := hi
    have hie : rootLink n i = e := (mem_rootSupport n e i).mp hi
    have hds : dist e (p.1, 0) ≤ 1 := by
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      have hp : dist (linkAt p a) (linkAt p 0) ≤ 1 := by
        rw [dist_link_eq]
        apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro k
        exact dist_coordinateCircle_le_one (linkAt_coordinate p a k) (linkAt_coordinate p 0 k)
      have hd : dist (linkAt p 0) ((p.1, 0) : Link 4 (doubleIndex n)) = 0 := by
        rw [dist_link_eq_zero_iff]; rfl
      exact (dist_triangle _ (linkAt p 0) _).trans (by linarith only [hp, hd])
    change dist (projectLink n 1 (freeEdge n i)) (projectLink n 1 (p.1, 0)) ≤ 2
    rw [← rootLink_eq_freeEdge, hie]
    exact ((projectLink_dist_le n 1 e (p.1, 0)).trans hds).trans (by norm_num)
  | inr l =>
    have hie := (meanSupport_iff n l i).mp hi
    obtain ⟨ε, _, he⟩ := mem_biUnion.mp hie
    rcases (show rootLink n i = (MaxwellAveragedBlock.cellPoint l.1 ε, l.2) ∨
        rootLink n i = (MaxwellAveragedBlock.cellPoint l.1 ε + step l.2, l.2) by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using he) with h | h
    · change dist (projectLink n 1 (freeEdge n i)) l ≤ 2
      rw [← rootLink_eq_freeEdge, h]
      exact (cell_project_dist n 0 l ε).trans (by norm_num)
    · change dist (projectLink n 1 (freeEdge n i)) l ≤ 2
      rw [← rootLink_eq_freeEdge, h]
      exact cell_next_project_dist n 0 l ε

lemma factor_separates (n : ℕ) (i k : RootIndex n)
    (hd : 4 < dist (origin n 0 i) (origin n 0 k)) (f : FactorIndex n 0) :
    i ∉ factorSupport n 0 f ∨ k ∉ factorSupport n 0 f := by
  by_cases hi : i ∈ factorSupport n 0 f
  · right
    intro hk
    have hi' := root_factor_distance n f i hi
    have hk' := root_factor_distance n f k hk
    have ht := dist_triangle (origin n 0 i) (factorOrigin n f) (origin n 0 k)
    rw [dist_comm (factorOrigin n f)] at ht
    linarith only [hi', hk', ht, hd]
  · exact Or.inl hi

def logFactor (n : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n 0)
    (B : Tangent n) : ℝ := factorValue n 0 β α V f (fun i => expChart (B i))

lemma logFactor_finePlaquetteMark (n : ℕ) (α : ℝ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) :
    logFactor n 1 α V (.inl p) = finePlaquetteMark n 0 V p := by
  funext B
  change (1:ℝ)*groupFinePlaquetteMark n 0 V p (fun i => expChart (B i)) = _
  rw [one_mul,groupFinePlaquetteMark_expChart]

lemma logFactor_depends (n : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n 0) :
    _root_.DependsOn (logFactor n β α V f) {i : RootIndex n | i ∈ factorSupport n 0 f} := by
  intro B C h
  exact factorValue_depends n 0 β α V f _ _ (fun i hi => congrArg expChart (h i hi))

lemma contDiff_logFactor (n : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n 0) :
    ContDiff ℝ 2 (logFactor n β α V f) := by
  cases f with
  | inl p =>
    have he : logFactor n β α V (.inl p) = (fun B : Tangent n => β *
        potential (holonomy (fun i => rootedChart n V B (linkAt p i)))) := by
      funext B
      simp only [logFactor, factorValue, groupFinePlaquetteMark, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      rfl
    rw [he]
    have hq (i : Fin 4) := (contDiff_quaternion_rootedChart n V (linkAt p i)).of_le (by simp : (2 : ℕ∞ω) ≤ ω)
    apply ContDiff.mul contDiff_const
    have h2 : ContDiff ℝ 2 (fun B : Tangent n => star (quaternion (rootedChart n V B (linkAt p 2)))) :=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hq 2)
    have h3 : ContDiff ℝ 2 (fun B : Tangent n => star (quaternion (rootedChart n V B (linkAt p 3)))) :=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hq 3)
    have h : ContDiff ℝ 2 (fun B : Tangent n => quaternion
        (holonomy (fun i => rootedChart n V B (linkAt p i)))) := by
      simpa only [holonomy, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star] using
        (((hq 0).mul (hq 1)).mul h2).mul h3
    have hp : ContDiff ℝ 2 (fun B : Tangent n =>
        1 - realCLM (quaternion (holonomy (fun i => rootedChart n V B (linkAt p i))))) :=
      contDiff_const.sub (realCLM.contDiff.comp h)
    simpa only [Thermal.potential_eq, scalar_eq_quaternion_re, realCLM_apply] using hp
  | inr l =>
    change ContDiff ℝ 2 (fun B : Tangent n =>
      relativeKernelCost (α * β) (mean (rootedChart n V B) l) (V l))
    exact SU2WilsonAveragedStein.contDiff_relativeKernelCost (α * β) _ _
      ((contDiff_mean_rootedChart n V l).of_le (by simp)) contDiff_const

lemma hamiltonian_eq_factors (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n) :
    hamiltonian n β α V B = (∑ f : FactorIndex n 0, logFactor n β α V f B) +
      ∑ i : RootIndex n, haarPotential (B i) := by
  have hf := fixedCost_eq_sum_factorValue n 0 β α V (fun i => expChart (B i))
  change fixedCost n 0 β α V (fun i => expChart (B i)) + _ = _
  exact congrArg (fun x => x + ∑ i : RootIndex n, haarPotential (B i)) hf

lemma contDiffAt_hamiltonian (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n)
    {r : ℝ} (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (hB : ∀ i, ‖B i‖ ≤ r) :
    ContDiffAt ℝ 2 (hamiltonian n β α V) B :=
  contDiffAt_logHamiltonian n 0 β α V B hr hrsmall hB

theorem hamiltonian_hessian_range (n : ℕ) (β α : ℝ) (V : Field n) (B : Tangent n)
    {r : ℝ} (_hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (hB : ∀ i, ‖B i‖ ≤ r)
    (i k : RootIndex n) (hd : 4 < dist (origin n 0 i) (origin n 0 k)) (u v : Vector) :
    fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B (Pi.single i u) (Pi.single k v) = 0 := by
  let fs : FactorIndex n 0 ⊕ RootIndex n → Tangent n → ℝ :=
    Sum.elim (logFactor n β α V) (fun l A => haarPotential (A l))
  have hc (f : FactorIndex n 0 ⊕ RootIndex n) : ContDiffAt ℝ 2 (fs f) B := by
    cases f with
    | inl f => exact (contDiff_logFactor n β α V f).contDiffAt
    | inr l =>
      have hb : ‖B l‖ < Real.pi := (hB l).trans_lt (hrsmall.trans_lt (by linarith [Real.two_le_pi]))
      exact ((contDiffAt_haarPotential hb).of_le (by simp)).comp B (by fun_prop)
  have he : hamiltonian n β α V = (fun A => ∑ f, fs f A) := by
    funext A
    rw [Fintype.sum_sum_type, hamiltonian_eq_factors]
    rfl
  have hz (f : FactorIndex n 0 ⊕ RootIndex n) :
      fderiv ℝ (fderiv ℝ (fs f)) B (Pi.single i u) (Pi.single k v) = 0 := by
    cases f with
    | inl f =>
      rcases factor_separates n i k hd f with hi | hk
      · rw [((hc (.inl f)).isSymmSndFDerivAt (by norm_num)).eq]
        exact hessian_single_eq_zero_of_dependsOn (logFactor_depends n β α V f) hi u B
          (Pi.single k v) (hc (.inl f))
      · exact hessian_single_eq_zero_of_dependsOn (logFactor_depends n β α V f) hk v B
          (Pi.single i u) (hc (.inl f))
    | inr l =>
      have hdep : _root_.DependsOn (fs (.inr l)) ({l} : Set (RootIndex n)) := by
        intro A C h; exact congrArg haarPotential (h l (by simp))
      by_cases hkl : k = l
      · have hil : i ≠ l := by
          intro hi
          rw [hi, hkl, dist_self] at hd
          norm_num at hd
        rw [((hc (.inr l)).isSymmSndFDerivAt (by norm_num)).eq]
        exact hessian_single_eq_zero_of_dependsOn hdep (by simpa using hil) u B
          (Pi.single k v) (hc (.inr l))
      · exact hessian_single_eq_zero_of_dependsOn hdep (by simpa using hkl) v B
          (Pi.single i u) (hc (.inr l))
  have ht := iteratedFDeriv_fun_sum_apply (fun f (_ : f ∈ (univ : Finset
    (FactorIndex n 0 ⊕ RootIndex n))) => hc f)
  have hh := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ =>
    L ![Pi.single i u, Pi.single k v]) ht
  have hh' : fderiv ℝ (fderiv ℝ (fun A => ∑ f, fs f A)) B
      (Pi.single i u) (Pi.single k v) =
      ∑ f, fderiv ℝ (fderiv ℝ (fs f)) B (Pi.single i u) (Pi.single k v) := by
    simpa only [_root_.sum_apply, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hh
  rw [he, hh']
  exact sum_eq_zero (fun f _ => hz f)

def neighborBudget : ℝ := 49 * Real.exp 4 * exponentialVolumeBound 4 1
def rowBudget : ℝ := 2 * hessianUpper * neighborBudget
def centerGap : ℝ := kineticRate 4 / 4
def centerRate : ℝ := min (1 / 16) (centerGap / (16 * rowBudget))
def centerWeightMass : ℝ := 49 * exponentialVolumeBound 4 (2 * centerRate)
def centerConstant : ℝ := (36 / centerGap) * Real.sqrt centerWeightMass

lemma centerGap_pos : 0 < centerGap := div_pos (kineticRate_pos (by norm_num)) (by norm_num)

lemma neighborBudget_pos : 0 < neighborBudget := by
  unfold neighborBudget exponentialVolumeBound
  have h : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  push_cast
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr h)) _))

lemma rowBudget_pos : 0 < rowBudget := by
  unfold rowBudget
  exact mul_pos (mul_pos (by norm_num) hessianUpper_pos) neighborBudget_pos

lemma centerRate_pos : 0 < centerRate := by
  exact lt_min (by norm_num) (div_pos centerGap_pos (mul_pos (by norm_num) rowBudget_pos))

lemma centerRate_le : centerRate ≤ 1 / 16 := min_le_left _ _

lemma centerRate_budget : (8 * centerRate) * rowBudget ≤ centerGap / 2 := by
  have h := min_le_right (1 / 16 : ℝ) (centerGap / (16 * rowBudget))
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) rowBudget_pos)).mp h
  change centerRate * (16 * rowBudget) ≤ centerGap at hh
  linarith only [hh]

lemma centerWeightMass_pos : 0 < centerWeightMass := by
  unfold centerWeightMass exponentialVolumeBound
  have h : 0 < 1 - Real.exp (-(2 * centerRate / 4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [centerRate_pos]))
  push_cast
  exact mul_pos (by norm_num)
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr h)) _))

lemma centerConstant_pos : 0 < centerConstant :=
  mul_pos (div_pos (by norm_num) centerGap_pos) (Real.sqrt_pos.mpr centerWeightMass_pos)

lemma root_weight_sum (n : ℕ) (o : RootIndex n) {a : ℝ} (ha : 0 < a) :
    (∑ i : RootIndex n, Real.exp (-a * dist (origin n 0 o) (origin n 0 i))) ≤ 49 * exponentialVolumeBound 4 a := by
  have h := SU2WilsonAveragedEntropyLocality.sum_exp_origins ha n 0 (origin n 0 o)
  simpa only [SU2WilsonAveragedPressure.noiseMultiplicity, Nat.cast_ofNat,
    noiseIndexFintype, NoiseIndex] using h

lemma neighbor_sum_le (n : ℕ) (o : RootIndex n) :
    (∑ i : RootIndex n, if dist (origin n 0 o) (origin n 0 i) ≤ 4 then (1 : ℝ) else 0) ≤ neighborBudget := by
  calc
    _ ≤ ∑ i : RootIndex n, Real.exp 4 * Real.exp (-dist (origin n 0 o) (origin n 0 i)) := by
      apply sum_le_sum
      intro i _
      split_ifs with hd
      · rw [← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith only [hd])
      · positivity
    _ = Real.exp 4 * ∑ i : RootIndex n, Real.exp (-dist (origin n 0 o) (origin n 0 i)) := (mul_sum ..).symm
    _ ≤ Real.exp 4 * (49 * exponentialVolumeBound 4 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 4).le
      simpa only [neg_mul, one_mul] using root_weight_sum n o (by norm_num : (0 : ℝ) < 1)
    _ = _ := by unfold neighborBudget; ring

def hessianMajorant (n : ℕ) (β : ℝ) (i k : RootIndex n) : ℝ :=
  if dist (origin n 0 i) (origin n 0 k) ≤ 4 then 2 * β * hessianUpper else 0

lemma hessianMajorant_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (i k : RootIndex n) :
    0 ≤ hessianMajorant n β i k := by
  unfold hessianMajorant
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) hβ) hessianUpper_pos.le
  · rfl

lemma hessianMajorant_row (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (i : RootIndex n) :
    (∑ k, hessianMajorant n β i k) ≤ β * rowBudget := by
  have he : (∑ k, hessianMajorant n β i k) =
      (2 * β * hessianUpper) * ∑ k : RootIndex n, if dist (origin n 0 i) (origin n 0 k) ≤ 4 then (1 : ℝ) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [hessianMajorant]
    split_ifs <;> ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (neighbor_sum_le n i)
    (mul_nonneg (mul_nonneg (by norm_num) hβ) hessianUpper_pos.le)).trans_eq (by
      unfold rowBudget; ring)

lemma hessianMajorant_column (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (k : RootIndex n) :
    (∑ i, hessianMajorant n β i k) ≤ β * rowBudget := by
  simpa only [hessianMajorant, dist_comm] using hessianMajorant_row n hβ k

def weight (n : ℕ) (o i : RootIndex n) : ℝ :=
  Real.exp (-centerRate * dist (origin n 0 o) (origin n 0 i))

lemma centerWeight_mass_le (n : ℕ) (o : RootIndex n) :
    (∑ i, (weight n o i) ^ 2) ≤ centerWeightMass := by
  have he (i : RootIndex n) : (weight n o i) ^ 2 =
      Real.exp (-(2 * centerRate) * dist (origin n 0 o) (origin n 0 i)) := by
    rw [weight, sq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact root_weight_sum n o (mul_pos (by norm_num) centerRate_pos)

lemma hamiltonian_hessian_upper (n : ℕ) {α β r : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (V : Field n) (B A : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ r) :
    |fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A A| ≤
      β * hessianUpper * mass A := by
  have h := logHamiltonian_second_bound n hα hα8 hβ hr hrsmall V B A hB
  have he := deriv2_ray_at (contDiffAt_hamiltonian n β α V B hr hrsmall hB) A
  change |deriv (deriv (fun t : ℝ => hamiltonian n β α V (B + t • A))) 0| ≤ _ at h
  rw [he] at h
  exact h

lemma hamiltonian_hessian_lower (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 0 < β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n) (B A : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β) :
    (β * centerGap) * mass A ≤
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A A := by
  have h := calibrated_logHamiltonian_gap hα4 hα8 hp hβ hlarge n V B A hB hV
  have he := deriv2_ray_at (contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le
    (min_le_left _ _) hB) A
  change _ ≤ deriv (deriv (fun t : ℝ => hamiltonian n β α V (B + t • A))) 0 at h
  rw [he] at h
  simpa only [centerGap, mul_div_assoc, mass, SU2HaarLaplace.coordinateMass,
    noiseIndexFintype, NoiseIndex] using h

lemma hamiltonian_hessian_entry (n : ℕ) {α β r : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (V : Field n) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ r) (i k : RootIndex n) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B (Pi.single i u) (Pi.single k v)| ≤
      hessianMajorant n β i k * ‖u‖ * ‖v‖ := by
  by_cases hd : dist (origin n 0 i) (origin n 0 k) ≤ 4
  · have hc := contDiffAt_hamiltonian n β α V B hr hrsmall hB
    have h := bilinear_single_bound (fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B)
      (mul_nonneg (show 0 ≤ β by linarith) hessianUpper_pos.le)
      (fun A C => (hc.isSymmSndFDerivAt (by norm_num)).eq A C)
      (hamiltonian_hessian_upper n hα hα8 hβ hr hrsmall V B · hB) i k u v
    simpa only [hessianMajorant, ite_eq_left hd, mul_assoc, mul_left_comm, mul_comm] using h
  · rw [hessianMajorant, ite_eq_right hd, zero_mul, zero_mul,
      hamiltonian_hessian_range n β α V B hr hrsmall hB i k (lt_of_not_ge hd) u v, abs_zero]

lemma weight_oscillation (n : ℕ) (o i k : RootIndex n)
    (hd : dist (origin n 0 i) (origin n 0 k) ≤ 4) :
    |weight n o i - weight n o k| ≤ (8 * centerRate) * weight n o k := by
  have h := localWeight_oscillation centerRate_pos.le
    (show centerRate * (4 : ℝ) ≤ 1 by linarith only [centerRate_le])
    (origin n 0 o) (origin n 0 i) (origin n 0 k) hd
  change |weight n o i - weight n o k| ≤ (2 * centerRate * 4) * weight n o k at h
  convert! h using 1
  ring

theorem hamiltonian_mixed_hessian (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy
        (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (s : RootIndex n → ℝ) (hs : ∀ i,0 ≤ s i)
    (hosc : ∀ i k,dist (SU2WilsonAveragedResolvent.origin n 0 i)
      (SU2WilsonAveragedResolvent.origin n 0 k) ≤ 4 → |s i-s k| ≤ (8*centerRate)*s k) :
    (β*centerGap/2)*mass (scale s A) ≤
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A (scale (fun i => (s i)^2) A) := by
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have ho (i k : RootIndex n) (ha : hessianMajorant n β i k ≠ 0) :
      |s i-s k| ≤ (8*centerRate)*s k := by
    apply hosc
    by_contra hn
    exact ha (ite_eq_right hn)
  have hh := weighted_coercivity (fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B)
    (hessianMajorant n β) s A (hessianMajorant_nonneg n hβ0) hs
    (mul_nonneg (by norm_num) centerRate_pos.le)
    (hessianMajorant_row n hβ0) (hessianMajorant_column n hβ0)
    (fun i k => hamiltonian_hessian_entry n (by linarith only [hα4]) hα8 hβ calibratedRadius_pos.le
      (min_le_left _ _) V B hB i k (A i) (A k)) ho
    (hamiltonian_hessian_lower n hα4 hα8 hp (by linarith only [hβ]) hlarge V B (scale s A) hB hV)
  have hc := (contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le
    (min_le_left _ _) hB).isSymmSndFDerivAt (by norm_num)
  rw [hc.eq] at hh
  have hb := mul_le_mul_of_nonneg_left centerRate_budget hβ0
  have hg : β*centerGap/2 ≤ β*centerGap-(8*centerRate)*(β*rowBudget) := by nlinarith only [hb]
  exact (mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hh


theorem hamiltonian_weighted_hessian (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n) (B A : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β)
    (o : RootIndex n) :
    (β * centerGap / 2) * mass (scale (weight n o) A) ≤
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A
        (scale (fun i => (weight n o i) ^ 2) A) := by
  exact hamiltonian_mixed_hessian n hα4 hα8 hp hβ hlarge V B A hB hV (weight n o)
    (fun i => (Real.exp_pos _).le) (fun i k hd => weight_oscillation n o i k hd)

/-- Every minimum of the actual conditional Hamiltonian on the fixed
product chart lies within `centerConstant * p / sqrt beta` at each link.
All constants are chosen before the volume and the retained field. -/
theorem chart_minimum_bound (n : ℕ) {α β p : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β)
    (B : Tangent n) (hB : B ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) B)
    (o : RootIndex n) : ‖B o‖ ≤ centerConstant * (p / Real.sqrt β) := by
  have hβ0 : 0 < β := by linarith
  have hθ : 0 ≤ p / Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hBB (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius :=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB)
  have htB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : RootIndex n) :
      ‖(t • B) i‖ ≤ calibratedRadius := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hBB i)
  have hw (i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hw1 (i : RootIndex n) : weight n o i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hgrad := weighted_gradient_lower (hamiltonian n β α V) (weight n o) B
    (fun t ht => contDiffAt_hamiltonian n β α V (t • B) calibratedRadius_pos.le
      (min_le_left _ _) (htB t ht))
    (fun t ht => hamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge V (t • B) B
      (htB t ht) hV o)
  have hforce : |fderiv ℝ (hamiltonian n β α V) 0
      (scale (fun i => (weight n o i) ^ 2) B)| ≤
      (18 * β * (p / Real.sqrt β)) * ∑ i, (weight n o i) ^ 2 * ‖B i‖ := by
    have h := logHamiltonian_force_bound n (α := α) hβ0.le (by linarith) hθ V hV
      (scale (fun i => (weight n o i) ^ 2) B)
    simpa only [scale, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (weight n o _))] using h
  have hstat := weighted_stationary_of_isMinOn_closedBall (hamiltonian n β α V)
    (weight n o) B calibratedRadius_pos.le hw hw1 hB hmin
    ((contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hBB).differentiableAt (by norm_num))
  have hmass := mass_le_of_weighted_stationary (hamiltonian n β α V) (weight n o) B
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) hw hgrad hforce hstat
  have hsingle : ‖B o‖ ^ 2 ≤ mass (scale (weight n o) B) := by
    have h := single_le_sum (fun i (_ : i ∈ (univ : Finset (RootIndex n))) =>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass, scale, weight, dist_self, mul_zero, Real.exp_zero, one_smul] using h
  have hlo := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (β * centerGap / 2))
  have hhi := mul_le_mul_of_nonneg_left (centerWeight_mass_le n o)
    (sq_nonneg (18 * β * (p / Real.sqrt β)))
  have hboth : (β * centerGap / 2) ^ 2 * ‖B o‖ ^ 2 ≤
      (18 * β * (p / Real.sqrt β)) ^ 2 * centerWeightMass := hlo.trans (hmass.trans hhi)
  have hcancel : centerGap ^ 2 * ‖B o‖ ^ 2 ≤
      (36 * (p / Real.sqrt β)) ^ 2 * centerWeightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hboth]
  have hC : (centerGap * (centerConstant * (p / Real.sqrt β))) ^ 2 =
      (36 * (p / Real.sqrt β)) ^ 2 * centerWeightMass := by
    unfold centerConstant
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt centerWeightMass_pos.le]
    ring
  have hh : (centerGap * ‖B o‖) ^ 2 ≤
      (centerGap * (centerConstant * (p / Real.sqrt β))) ^ 2 := by
    rw [hC, mul_pow]
    exact hcancel
  have hh' := (sq_le_sq₀ (mul_nonneg centerGap_pos.le (norm_nonneg _))
    (mul_nonneg centerGap_pos.le (mul_nonneg centerConstant_pos.le hθ))).mp hh
  exact (mul_le_mul_iff_right₀ centerGap_pos).mp hh'

def centerThreshold (p : ℝ) : ℝ :=
  max 1 (max (thermalThreshold 4 p) ((2 * centerConstant * p / calibratedRadius) ^ 2))

lemma centerThreshold_margin {p β : ℝ} (hp : 0 ≤ p) (hβ : centerThreshold p ≤ β) :
    centerConstant * (p / Real.sqrt β) ≤ calibratedRadius / 2 := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hCpos := centerConstant_pos
  have hrpos := calibratedRadius_pos
  have hs : (2 * centerConstant * p / calibratedRadius) ^ 2 ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hroot : 2 * centerConstant * p / calibratedRadius ≤ Real.sqrt β :=
    (Real.le_sqrt (by positivity) hβ0.le).mpr hs
  have hh := (div_le_iff₀ calibratedRadius_pos).mp hroot
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = (2 * centerConstant * p) / Real.sqrt β := by ring
    _ ≤ calibratedRadius :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr (by nlinarith only [hh])

/-- On every torus and every retained field with the stated small
plaquette chords, the actual normalized-kernel/Haar chart Hamiltonian
has an interior stationary minimum. Its displacement is uniform in volume.
This is a primitive Wilson conditional statement, with no generated-law or
chart-complement hypothesis silently supplied. -/
theorem exists_interior_center (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β) :
    ∃ B : Tangent n,
      (∀ i, ‖B i‖ ≤ centerConstant * (p / Real.sqrt β)) ∧
      (∀ i, ‖B i‖ ≤ calibratedRadius / 2) ∧
      fderiv ℝ (hamiltonian n β α V) B = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) B := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hrpos := calibratedRadius_pos
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hc : ContinuousOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) := by
    intro B hB
    apply (contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
    intro i
    exact (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB)
  obtain ⟨B, hB, hmin⟩ := (isCompact_closedBall (0 : Tangent n) calibratedRadius).exists_isMinOn
    ⟨0, by simpa only [Metric.mem_closedBall, dist_self] using calibratedRadius_pos.le⟩ hc
  have hb (i : RootIndex n) := chart_minimum_bound n hα4 hα8 hp hβ1 hlarge V hV B hB hmin i
  have hb2 (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius / 2 :=
    (hb i).trans (centerThreshold_margin hp hβ)
  have hn : ‖B‖ < calibratedRadius :=
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ calibratedRadius / 2)).mpr hb2).trans_lt
      (by linarith only [calibratedRadius_pos])
  have hnhds : Metric.closedBall (0 : Tangent n) calibratedRadius ∈ 𝓝 B :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using hn))
      Metric.ball_subset_closedBall
  exact ⟨B, hb, hb2, (hmin.isLocalMin hnhds).fderiv_eq_zero, hmin⟩

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter
