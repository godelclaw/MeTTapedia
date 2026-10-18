import MettapediaNS.CIVCurlForceObservations
import MettapediaNS.CIVScalarCompactness

/-!+# Scalar compactness with the actual amplitude-priced curl force

The rescaled scalar's observation increments are controlled by the full
equation and the weak force price. Uniform force amplitudes suffice;
neither a pointwise bound on the curled residual nor uniform derivatives
of the force profiles are required. Existing normalized mollifiers and
compact-open extraction then give one actual scalar subsequence.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceCompactness

open Set Function Filter Metric MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation
open CIVObservationCost CIVPrelimitContinuity CIVMollifier CIVScalarCompactness
open CIVCurlForcePairing CIVCurlForceObservations
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

/-- A bounded anisotropy parameter gives one force-inclusive observation
cost. The inverse-radius test costs keep their actual center. -/
def uniformCost (ψ : LiftSpace → ℝ) (M L D A S K : ℝ≥0) : ℝ :=
  observationCost volume ψ M L D A S 0 +
    K * ((A : ℝ) * axialCost ψ + ((A : ℝ) + 1) * radialCost ψ)

theorem uniformCost_nonneg (ψ : LiftSpace → ℝ) (M L D A S K : ℝ≥0) :
    0 ≤ uniformCost ψ M L D A S K := by
  unfold uniformCost
  exact add_nonneg (observationCost_nonneg _ _ _ _ _ _ _ _)
    (mul_nonneg K.coe_nonneg (add_nonneg
      (mul_nonneg A.coe_nonneg (axialCost_nonneg ψ))
      (mul_nonneg (by positivity) (radialCost_nonneg ψ))))

theorem cost_le_uniformCost (ψ : LiftSpace → ℝ) (M L D A S K : ℝ≥0)
    {δ : ℝ} (hδ : δ ^ 2 ≤ A) :
    cost ψ δ M L D A S K ≤ uniformCost ψ M L D A S K := by
  have hδ' : δ ≤ (A : ℝ) + 1 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  unfold cost uniformCost
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  exact add_le_add
    (mul_le_mul_of_nonneg_right hδ (axialCost_nonneg ψ))
    (mul_le_mul_of_nonneg_right hδ' (radialCost_nonneg ψ))

/-- A compact observation controls the original scalar's time increment,
retaining the spatial error and the actual weak-force cost. -/
theorem lifted_time_increment_of_force {B F U Q Bf Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hBf : ContDiff ℝ ∞ Bf) (hUf : ContDiff ℝ ∞ Uf)
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : ∀ y, 0 ≤ ψ y) (h1 : (∫ y, ψ y) = 1)
    {J : Set ℝ} (hJ : Convex ℝ J) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (M L D A S K Lq : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (x : LiftSpace) {r : ℝ} (hr : 0 ≤ r) (hsupp : tsupport ψ ⊆ closedBall x r)
    (hlip : ∀ t ∈ J, LipschitzOnWith Lq (lift Q t) (closedBall x r))
    (hq : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hfr : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖y.1‖ * |lift Bf t y| ≤ K)
    (hfz : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Uf t y| ≤ δ * K)
    (hforce : ∀ t ∈ J, ∀ᵐ y : LiftSpace, y ∈ tsupport ψ →
      lift (anisotropicResidual δ B F U Q) t y = normalizedForceSource δ Bf Uf t y)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |lift Q t x - lift Q s x| ≤
      2 * Lq * r + uniformCost ψ M L D A S K * |t - s| := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have herr (a : ℝ) (ha : a ∈ J) :
      |(∫ y, ψ y * lift Q a y) - lift Q a x| ≤ Lq * r := by
    apply average_error hψ.continuous hc (lift_slice_smooth hQ a).continuous hn h1
    intro y hy
    have hp := (hlip a ha).dist_le_mul y (hsupp hy) x (mem_closedBall_self hr)
    calc
      _ ≤ Lq * dist y x := by simpa only [Real.dist_eq] using hp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsupp hy) Lq.coe_nonneg
  have hi := observation_increment_of_force hB hF hU hQ hBf hUf hψ hc hJ hδ0
    M L D A S K hδ hq hb hd hH hfr hfz hforce hs ht
  have hi' := hi.trans (mul_le_mul_of_nonneg_right
    (cost_le_uniformCost ψ M L D A S K hδ) (abs_nonneg (t - s)))
  have hs' := herr s hs
  have ht' := herr t ht
  rw [abs_sub_comm] at ht'
  calc
    _ ≤ |lift Q t x - (∫ y, ψ y * lift Q t y)| +
        |(∫ y, ψ y * lift Q t y) - (∫ y, ψ y * lift Q s y)| +
        |(∫ y, ψ y * lift Q s y) - lift Q s x| :=
      (abs_sub_le _ _ _).trans (by
        linarith [abs_sub_le (∫ y, ψ y * lift Q t y)
          (∫ y, ψ y * lift Q s y) (lift Q s x)])
    _ ≤ Lq * r + uniformCost ψ M L D A S K * |t - s| + Lq * r :=
      add_le_add (add_le_add ht' hi') hs'
    _ = _ := by ring

/-- At each fixed spatial center, one time modulus works for the whole
profile family. The force weights are not treated as translation
invariant; the chosen test and its finite costs remain fixed. -/
theorem time_equicontinuity_at {B F U Q Bf Uf : ℕ → Profile} {δ : ℕ → ℝ}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ0 : ∀ n, 0 ≤ δ n) {J : Set ℝ} (hJ : Convex ℝ J)
    (M L D A S K Lq : ℝ≥0) (hδ : ∀ n, δ n ^ 2 ≤ A)
    (x : LiftSpace) {ρ : ℝ} (hρ : 0 < ρ)
    (hlip : ∀ n t, t ∈ J → LipschitzOnWith Lq (lift (Q n) t) (closedBall x ρ))
    (hq : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, |lift (Q n) t y| ≤ M)
    (hb : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, ‖drift (B n) (U n) t y‖ ≤ L)
    (hd : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, |liftedDivergence (B n) (U n) t y| ≤ D)
    (hH : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, |(lift (F n) t y) ^ 2| ≤ S)
    (hfr : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, ‖y.1‖ * |lift (Bf n) t y| ≤ K)
    (hfz : ∀ n t, t ∈ J → ∀ y ∈ closedBall x ρ, |lift (Uf n) t y| ≤ δ n * K)
    (hforce : ∀ n t, t ∈ J → ∀ᵐ y : LiftSpace, y ∈ closedBall x ρ →
      lift (anisotropicResidual (δ n) (B n) (F n) (U n) (Q n)) t y =
        normalizedForceSource (δ n) (Bf n) (Uf n) t y) :
    ∀ ε > 0, ∃ γ > 0, ∀ n s, s ∈ J → ∀ t, t ∈ J →
      |t - s| < γ → |lift (Q n) t x - lift (Q n) s x| < ε := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  intro ε hε
  let r := min (ρ / 4) (ε / (16 * ((Lq : ℝ) + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : 2 * r ≤ ρ := by
    have hh : r ≤ ρ / 4 := min_le_left _ _
    linarith
  have hre : 4 * (Lq : ℝ) * r ≤ ε / 4 := by
    have hh : r ≤ ε / (16 * ((Lq : ℝ) + 1)) := min_le_right _ _
    have hp := (le_div_iff₀ (by positivity : 0 < 16 * ((Lq : ℝ) + 1))).mp hh
    nlinarith [Lq.coe_nonneg]
  let ψ : LiftSpace → ℝ := fun y => kernel volume r hr (y - x)
  have hψ : ContDiff ℝ ∞ ψ := (kernel_smooth r hr).comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport ψ :=
    (bump r hr).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight x)
  have hsup : tsupport ψ ⊆ closedBall x (2 * r) := translated_kernel_support r hr x
  have hball : closedBall x (2 * r) ⊆ closedBall x ρ := closedBall_subset_closedBall hrρ
  have hsupρ := hsup.trans hball
  have hint : (∫ y, ψ y) = 1 := by
    change (∫ y, kernel volume r hr (y - x)) = 1
    rw [integral_sub_right_eq_self, kernel_integral]
  let C := uniformCost ψ M L D A S K
  have hC : 0 ≤ C := uniformCost_nonneg ψ M L D A S K
  refine ⟨ε / (2 * (C + 1)), by positivity, ?_⟩
  intro n s hs t ht hst
  have hi := lifted_time_increment_of_force (hB n) (hF n) (hU n) (hQ n) (hBf n) (hUf n)
    hψ hc (fun y => kernel_nonneg r hr (y - x)) hint hJ (hδ0 n)
    M L D A S K Lq (hδ n) x (by positivity : 0 ≤ 2 * r) hsup
    (fun a ha => (hlip n a ha).mono hball)
    (fun a ha y hy => hq n a ha y (hsupρ hy))
    (fun a ha y hy => hb n a ha y (hsupρ hy))
    (fun a ha y hy => hd n a ha y (hsupρ hy))
    (fun a ha y hy => hH n a ha y (hsupρ hy))
    (fun a ha y hy => hfr n a ha y (hsupρ hy))
    (fun a ha y hy => hfz n a ha y (hsupρ hy))
    (fun a ha => (hforce n a ha).mono fun y hy hys => hy (hsupρ hys)) hs ht
  change |lift (Q n) t x - lift (Q n) s x| ≤ 2 * Lq * (2 * r) + C * |t - s| at hi
  have hp := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hst
  nlinarith [abs_nonneg (t - s)]

/-- Cylinder bounds retain the computed scalar residual's identification
with the same force profiles. Force derivatives are not bounded. -/
def LocalForceBounds (B F U Q Bf Uf : ℕ → Profile) (δ : ℕ → ℝ)
    (J : Set ℝ) (W : Set LiftSpace) : Prop :=
  ∃ M L D A S K Lq : ℝ≥0,
    (∀ n, δ n ^ 2 ≤ A) ∧
    (∀ n t, t ∈ J → LipschitzOnWith Lq (lift (Q n) t) W) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |lift (Q n) t y| ≤ M) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, ‖drift (B n) (U n) t y‖ ≤ L) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |liftedDivergence (B n) (U n) t y| ≤ D) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |(lift (F n) t y) ^ 2| ≤ S) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, ‖y.1‖ * |lift (Bf n) t y| ≤ K) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |lift (Uf n) t y| ≤ δ n * K) ∧
    (∀ n t, t ∈ J → ∀ᵐ y : LiftSpace, y ∈ W →
      lift (anisotropicResidual (δ n) (B n) (F n) (U n) (Q n)) t y =
        normalizedForceSource (δ n) (Bf n) (Uf n) t y)

private theorem equicontinuousAt_nat_of_tail {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → C(X, ℝ)) (N : ℕ) {p : X}
    (htail : EquicontinuousAt (fun n x => f (N + n) x) p) :
    EquicontinuousAt (fun n x => f n x) p := by
  have hhead : EquicontinuousAt (fun n : Fin N => (f n : X → ℝ)) p :=
    equicontinuousAt_finite.2 (fun n => (f n).continuous.continuousAt)
  rw [Metric.equicontinuousAt_iff] at htail hhead ⊢
  intro ε hε
  obtain ⟨a, ha, hta⟩ := htail ε hε
  obtain ⟨b, hb, hhb⟩ := hhead ε hε
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro z hz n
  by_cases hn : n < N
  · exact hhb z (lt_of_lt_of_le hz (min_le_right _ _)) ⟨n, hn⟩
  · have hh := hta z (lt_of_lt_of_le hz (min_le_left _ _)) (n - N)
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hn)] using hh

/-- The same scalar profiles admit one compact-uniform subsequence on
the entire off-axis ancient domain, including its terminal time. The
full residual is priced weakly from force amplitudes; it need not be
pointwise bounded along the family. Each cylinder may discard its own
finite initial prefix; the earlier smooth fields need not solve an
ancient equation. -/
theorem exists_lifted_subsequence_of_eventual_force {B F U Q Bf Uf : ℕ → Profile}
    {δ : ℕ → ℝ} (T : ℝ)
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ0 : ∀ n, 0 ≤ δ n)
    (hlocal : ∀ p : AncientDomain T, ∃ N : ℕ, ∃ ρ > 0,
      LocalForceBounds (fun n => B (N + n)) (fun n => F (N + n))
        (fun n => U (N + n)) (fun n => Q (N + n))
        (fun n => Bf (N + n)) (fun n => Uf (N + n)) (fun n => δ (N + n))
        (Icc (p.1.1 - 1) T) (closedBall p.1.2 ρ)) :
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K →
        TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K := by
  let f : ℕ → C(AncientDomain T, ℝ) := fun n =>
    ⟨fun p => lift (Q n) p.1.1 p.1.2,
      (lift_smooth (hQ n)).continuous.comp continuous_subtype_val⟩
  apply exists_common_subsequence f
  · intro p
    obtain ⟨N, ρ, hρ, M, L, D, A, S, K, Lq, hδ, hlip, hq, hb, hd, hH, hfr, hfz, hforce⟩ := hlocal p
    apply equicontinuousAt_nat_of_tail f N
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hpJ : p.1.1 ∈ Icc (p.1.1 - 1) T := ⟨by linarith, p.2.1⟩
    have hpx : p.1.2 ∈ closedBall p.1.2 ρ := mem_closedBall_self hρ.le
    obtain ⟨γ, hγ, htime⟩ := time_equicontinuity_at
      (fun n => hB (N + n)) (fun n => hF (N + n))
      (fun n => hU (N + n)) (fun n => hQ (N + n))
      (fun n => hBf (N + n)) (fun n => hUf (N + n)) (fun n => hδ0 (N + n))
      (convex_Icc _ _) M L D A S K Lq hδ p.1.2 hρ hlip hq hb hd hH hfr hfz hforce
      (ε / 2) (by positivity)
    let e := ε / (2 * ((Lq : ℝ) + 1))
    have he : 0 < e := by dsimp [e]; positivity
    refine ⟨min (min 1 ρ) (min γ e), by positivity, ?_⟩
    intro z hz n
    change max (dist z.1.1 p.1.1) (dist z.1.2 p.1.2) < min (min 1 ρ) (min γ e) at hz
    have ht := lt_of_le_of_lt (le_max_left (dist z.1.1 p.1.1) (dist z.1.2 p.1.2)) hz
    have hx := lt_of_le_of_lt (le_max_right (dist z.1.1 p.1.1) (dist z.1.2 p.1.2)) hz
    have ht1 : |z.1.1 - p.1.1| < 1 :=
      lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have htγ : |z.1.1 - p.1.1| < γ :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have hxρ : dist z.1.2 p.1.2 < ρ :=
      lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
    have hxe : dist p.1.2 z.1.2 < e := by
      rw [dist_comm]
      exact lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
    have hzJ : z.1.1 ∈ Icc (p.1.1 - 1) T :=
      ⟨by have hh := (abs_lt.mp ht1).1; linarith, z.2.1⟩
    have hs := (hlip n z.1.1 hzJ).dist_le_mul p.1.2 hpx z.1.2 hxρ.le
    have hsmall : (Lq : ℝ) * dist p.1.2 z.1.2 < ε / 2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * ((Lq : ℝ) + 1))).mp hxe
      nlinarith [dist_nonneg (x := p.1.2) (y := z.1.2)]
    calc
      dist (f (N + n) p) (f (N + n) z) ≤
          dist (lift (Q (N + n)) p.1.1 p.1.2) (lift (Q (N + n)) z.1.1 p.1.2) +
          dist (lift (Q (N + n)) z.1.1 p.1.2) (lift (Q (N + n)) z.1.1 z.1.2) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa only [Real.dist_eq, abs_sub_comm] using
          htime n p.1.1 hpJ z.1.1 hzJ htγ)
        (hs.trans_lt hsmall)
      _ = ε := by ring
  · intro p
    classical
    obtain ⟨N, ρ, hρ, M, L, D, A, S, K, Lq, hδ, hlip, hq, hb, hd, hH, hfr, hfz, hforce⟩ := hlocal p
    let C : ℝ := M + ∑ i : Fin N, |f i p|
    have hsum : 0 ≤ ∑ i : Fin N, |f i p| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨C, fun n => ?_⟩
    by_cases hn : n < N
    · have hh : |f n p| ≤ ∑ i : Fin N, |f i p| :=
        Finset.single_le_sum (f := fun i : Fin N => |f i p|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨n, hn⟩ : Fin N))
      dsimp only [C]
      linarith [M.coe_nonneg]
    · have hh := hq (n - N) p.1.1 ⟨by linarith, p.2.1⟩ p.1.2
        (mem_closedBall_self hρ.le)
      dsimp only at hh
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hn)] at hh
      change |f n p| ≤ (M : ℝ) at hh
      dsimp only [C]
      linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceCompactness
