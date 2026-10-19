import MettapediaNS.CIVCirculationBarrier
import MettapediaNS.CIVScalarSourceLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vanishing circulation with fixed-cylinder order of limits

The finite barrier is used with its remote time and quadratic closing
parameter fixed before the rescaling limit. Only afterward are the
closing term and remote-past term removed. Earlier rescalings need not
solve an equation on an expanding ancient cylinder.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCirculationLimit

open Set Filter Function MeasureTheory
open CIVCirculation CIVCirculationComparison CIVCirculationBarrier
open CIVPotentialRescaling
open _root_.NavierStokes.AxisymmetricFields (Profile)
open _root_.NavierStokes.AxisymmetricResidual (velocity pressure)
open _root_.NavierStokes.ProblemStatement (navierStokesResidual)
open scoped Topology ContDiff NNReal

/-- Eventual finite barriers imply pointwise decay. The two remote-past
limits are taken only after the finite-cylinder estimates have been
established for every fixed time depth and positive closing parameter. -/
theorem tendsto_zero_of_eventual_barriers {J : ℕ → ℝ × Plane → ℝ} {a : ℝ → ℝ}
    (Cv k t : ℝ) (x : Plane) (hCv : 0 ≤ Cv)
    (ha : ∀ T, 1 ≤ T → 0 ≤ a T)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hasqrt : Tendsto (fun T => a T * Real.sqrt T) atTop (𝓝 0))
    (hbarrier : ∀ T, 1 ≤ T → -T ≤ t → ∀ α, 0 < α →
      ∀ᶠ n in atTop, |J n (t, x)| ≤ barrier (a T) Cv T α k (t, x)) :
    Tendsto (fun n => J n (t, x)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hremote : Tendsto (fun T => a T * x.1 + 2 * Cv * (a T * Real.sqrt T))
      atTop (𝓝 0) := by
    simpa using (ha0.mul_const x.1).add (hasqrt.const_mul (2 * Cv))
  have hsmall : ∀ᶠ T in atTop, a T * x.1 + 2 * Cv * (a T * Real.sqrt T) < ε / 2 :=
    hremote.eventually (gt_mem_nhds (by linarith))
  obtain ⟨T, hT, hTt, hTs⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (-t)).and hsmall)).exists
  have hq : 0 < quadratic x := by dsimp [quadratic]; positivity
  let D := Real.exp (k * (t + T)) * quadratic x
  have hD : 0 < D := mul_pos (Real.exp_pos _) hq
  let α := ε / (4 * D)
  have hα : 0 < α := div_pos hε (by positivity)
  have hclosing : α * Real.exp (k * (t + T)) * quadratic x = ε / 4 := by
    dsimp [α, D]
    field_simp
  have hlinear : a T * (x.1 + 2 * Cv * (Real.sqrt T - Real.sqrt (-t))) ≤
      a T * x.1 + 2 * Cv * (a T * Real.sqrt T) := by
    nlinarith [mul_nonneg (ha T hT) (mul_nonneg hCv (Real.sqrt_nonneg (-t)))]
  filter_upwards [hbarrier T hT (by linarith) α hα] with n hn
  rw [Real.dist_eq, sub_zero]
  dsimp [barrier] at hn
  rw [hclosing] at hn
  linarith

/-- The coefficient inherited from the full CIV swirl bound at a fixed
remote time. -/
def initialCoefficient (C h T : ℝ) : ℝ := C * T ^ (-(1 / 2 + h))

theorem initialCoefficient_nonneg {C h T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) :
    0 ≤ initialCoefficient C h T := mul_nonneg hC (Real.rpow_nonneg hT _)

theorem initialCoefficient_tendsto_zero (C : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (initialCoefficient C h) atTop (𝓝 0) := by
  change Tendsto (fun T : ℝ => C * T ^ (-(1 / 2 + h))) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (by linarith : 0 < (1 / 2 : ℝ) + h)).const_mul C

/-- The decisive remote-past gain is exactly `T^(-h)`; this is where
strict positivity of the anisotropy exponent is used. -/
theorem initialCoefficient_mul_sqrt (C h T : ℝ) (hT : 0 < T) :
    initialCoefficient C h T * Real.sqrt T = C * T ^ (-h) := by
  unfold initialCoefficient
  rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hT]
  congr 2
  ring

theorem initialCoefficient_sqrt_tendsto_zero (C : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun T => initialCoefficient C h T * Real.sqrt T) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => C * T ^ (-h)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hh).const_mul C
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (initialCoefficient_mul_sqrt C h T hT).symm

/-- Actual Cartesian momentum, the inherited full swirl bound and the
normalized force amplitude on each eventual sampled rectangle imply
vanishing circulation. Each fixed rectangle may discard its own finite
prefix. No equation is assumed on an entire ancient domain at finite
index, and no force derivative enters the conclusion. -/
theorem circulation_tendsto_zero_of_cartesian_family
    {B F U P : ℕ → Profile} (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hP : ∀ n, ContDiff ℝ ∞ (P n)) (Bf Ff Uf : ℕ → Profile)
    (ℓ δ c : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (C h Cv MV MW K Db b : ℝ) (hC : 0 ≤ C) (hh : 0 < h) (hCv : 0 ≤ Cv)
    (hDb : 0 ≤ Db) (hb : 0 < b)
    (hrect : ∀ T, 1 ≤ T → ∀ L, 0 < L → ∀ᶠ n in atTop,
      (∀ x ∈ box L,
        |circulation (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) (F n)) (-T, x)| ≤
          initialCoefficient C h T * x.1) ∧
      (∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        |circulation (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) (F n)) (t, x)| ≤ Db * x.1) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        -Cv / Real.sqrt (-t) ≤ radialVelocity (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2) (B n)) (t, x) ∧
        |radialVelocity (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2) (B n)) (t, x)| ≤ MV ∧
        |axialVelocity (scaledProfile (ℓ n) (δ n) (c n) (ℓ n * δ n) (U n)) (t, x)| ≤ MW) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        navierStokesResidual (velocity (B n) (F n) (U n)) (pressure (P n))
          ((ℓ n) ^ 2 * t) (physicalSample (ℓ n) (δ n) (c n) x) =
        velocity (Bf n) (Ff n) (Uf n) ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        (ℓ n) ^ 3 * ‖velocity (Bf n) (Ff n) (Uf n)
          ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)‖ ≤ K))
    (t : ℝ) (ht : t ≤ -b) (x : Plane) (hx : 0 ≤ x.1) :
    Tendsto (fun n => circulation
      (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) (F n)) (t, x)) atTop (𝓝 0) := by
  apply tendsto_zero_of_eventual_barriers (Cv := Cv) (k := MV ^ 2 + MW ^ 2 + 4)
    (a := initialCoefficient C h) t x hCv
    (fun T hT => initialCoefficient_nonneg hC (by linarith))
    (initialCoefficient_tendsto_zero C hh) (initialCoefficient_sqrt_tendsto_zero C hh)
  intro T hT hTt α hα
  let L := |x.1| + |x.2| + Db / α + 1
  have hdiv : 0 ≤ Db / α := div_nonneg hDb hα.le
  have hL0 : 0 < L := by dsimp [L]; positivity
  have hcover : x ∈ box L := by
    have hR := le_abs_self x.1
    have hZ := abs_le.mp (le_refl |x.2|)
    exact ⟨⟨hx, by dsimp [L]; linarith [abs_nonneg x.2]⟩,
      ⟨by dsimp [L]; linarith [abs_nonneg x.1], by dsimp [L]; linarith [abs_nonneg x.1]⟩⟩
  have hL : Db ≤ α * L := by
    have hd : α * (Db / α) = Db := by field_simp
    dsimp [L]
    nlinarith [mul_nonneg hα.le (abs_nonneg x.1), mul_nonneg hα.le (abs_nonneg x.2)]
  have hδ1 : ∀ᶠ n in atTop, δ n < 1 := hδ0.eventually (gt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ n in atTop, δ n * K < α := by
    have hlim : Tendsto (fun n => δ n * K) atTop (𝓝 0) := by simpa using hδ0.mul_const K
    exact hlim.eventually (gt_mem_nhds hα)
  filter_upwards [hrect T hT L hL0, hδ1, hsmall] with n hn hnδ hnα
  have hδsq : (δ n) ^ 2 ≤ 1 := by nlinarith [hδ n]
  have hcomp := abs_rescaled_circulation_le_barrier_of_cartesian
    (hB n) (hF n) (hU n) (hP n) (Bf n) (Ff n) (Uf n)
    (ℓ n) (δ n) (c n) (initialCoefficient C h T) Cv T α MV MW b L Db (hℓ n) (hδ n)
    (initialCoefficient_nonneg hC (by linarith)) hCv hα.le hb hDb hL hδsq
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (fun s hs y hy => (mul_le_mul_of_nonneg_left (hn.2.2.2.2 s hs y hy) (hδ n).le).trans hnα.le)
  exact hcomp t ⟨hTt, ht⟩ x hcover

/-- Fixed global profiles are a special case. For a local fluid whose terminal
regularity is unknown, use the indexed-family consumer: its smooth extensions
may depend on the finite rescaling and need not cross the terminal time. -/
theorem circulation_tendsto_zero_of_cartesian_rectangles
    {B F U P : Profile} (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (Bf Ff Uf : Profile)
    (ℓ δ c : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (C h Cv MV MW K Db b : ℝ) (hC : 0 ≤ C) (hh : 0 < h) (hCv : 0 ≤ Cv)
    (hDb : 0 ≤ Db) (hb : 0 < b)
    (hrect : ∀ T, 1 ≤ T → ∀ L, 0 < L → ∀ᶠ n in atTop,
      (∀ x ∈ box L,
        |circulation (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) F) (-T, x)| ≤
          initialCoefficient C h T * x.1) ∧
      (∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        |circulation (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) F) (t, x)| ≤ Db * x.1) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        -Cv / Real.sqrt (-t) ≤ radialVelocity (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2) B) (t, x) ∧
        |radialVelocity (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2) B) (t, x)| ≤ MV ∧
        |axialVelocity (scaledProfile (ℓ n) (δ n) (c n) (ℓ n * δ n) U) (t, x)| ≤ MW) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        navierStokesResidual (velocity B F U) (pressure P)
          ((ℓ n) ^ 2 * t) (physicalSample (ℓ n) (δ n) (c n) x) =
        velocity Bf Ff Uf ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)) ∧
      (∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
        (ℓ n) ^ 3 * ‖velocity Bf Ff Uf
          ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)‖ ≤ K))
    (t : ℝ) (ht : t ≤ -b) (x : Plane) (hx : 0 ≤ x.1) :
    Tendsto (fun n => circulation
      (scaledProfile (ℓ n) (δ n) (c n) ((ℓ n) ^ 2 * δ n) F) (t, x)) atTop (𝓝 0) := by
  exact circulation_tendsto_zero_of_cartesian_family
    (B := fun _ => B) (F := fun _ => F) (U := fun _ => U) (P := fun _ => P)
    (fun _ => hB) (fun _ => hF) (fun _ => hU) (fun _ => hP)
    (fun _ => Bf) (fun _ => Ff) (fun _ => Uf) ℓ δ c hℓ hδ hδ0
    C h Cv MV MW K Db b hC hh hCv hDb hb hrect t ht x hx

/-- The plane circulation and the actual four-dimensional lifted
circulation use the same profile and radial weight, including the axis. -/
theorem circulation_eq_lifted (F : Profile) (t : ℝ) (y : CIVPotentialLift.LiftSpace) :
    circulation F (t, (‖y.1‖, y.2)) = ‖y.1‖ ^ 2 * CIVPotentialLift.lift F t y := rfl

/-- Pointwise decay from the finite-cylinder producer supplies exactly
the lifted circulation input used to remove the swirl source. -/
theorem lifted_circulation_tendsto_zero {F : ℕ → Profile} {b : ℝ}
    (hpoint : ∀ t, t ≤ -b → ∀ x : Plane, 0 ≤ x.1 →
      Tendsto (fun n => circulation (F n) (t, x)) atTop (𝓝 0))
    (t : ℝ) (ht : t ≤ -b) (y : CIVPotentialLift.LiftSpace) :
    Tendsto (fun n => ‖y.1‖ ^ 2 * CIVPotentialLift.lift (F n) t y) atTop (𝓝 0) :=
  hpoint t ht (‖y.1‖, y.2) (norm_nonneg y.1)

/-- The circulation producer is consumed by the existing quadratic
swirl-flux limit, on the same compact support and with its explicit
local swirl bound. Both integrability and the vanishing integral follow. -/
theorem swirl_pairing_tendsto_zero_of_plane_circulation {F : ℕ → Profile}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) {b : ℝ}
    (hpoint : ∀ t, t ≤ -b → ∀ x : Plane, 0 ≤ x.1 →
      Tendsto (fun n => circulation (F n) (t, x)) atTop (𝓝 0))
    {K : Set (ℝ × CIVPotentialLift.LiftSpace)} (hK : IsCompact K)
    (hKt : ∀ p ∈ K, p.1 ≤ -b) (S : ℝ≥0)
    (hb : ∀ n p, p ∈ K → (CIVPotentialLift.lift (F n) p.1 p.2) ^ 2 ≤ S)
    {Φ : ℝ × CIVPotentialLift.LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (CIVScalarSourceLimit.swirlPairing (F n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, CIVScalarSourceLimit.swirlPairing (F n) Φ p) atTop (𝓝 0) := by
  apply CIVScalarSourceLimit.swirl_pairing_tendsto_zero_of_circulation hF hK S hb _ hΦ
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact lifted_circulation_tendsto_zero hpoint p.1 (hKt p hp) p.2

end Mettapedia.FluidDynamics.NavierStokes.CIVCirculationLimit
