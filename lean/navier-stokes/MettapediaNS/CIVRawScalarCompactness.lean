import MettapediaNS.CIVRawScalarLipschitz
import MettapediaNS.CIVCurlForceCompactness
import MettapediaNS.CIVWeakFieldLimit
import MettapediaNS.CIVRawCurlForce

/-!
# Compactness of actual raw scalars from local coordinate extensions

The scalar sequence is observed in its actual raw-radius coordinates.
For each off-axis observation ball a constructed common energy extension
supplies the existing amplitude-priced time estimate. That extension may
depend on the ball; no single global energy-profile representation of the
original velocity is postulated. A finite early prefix is retained using
its actual continuity, and one compact-open subsequence works on every
compact set of the off-axis ancient domain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawScalarSources CIVOffAxisProfiles CIVScalarCompactness
open CIVCurlForceCompactness CIVWeakFieldLimit CIVRawLiftEquation CIVOffAxisTransport
open CIVRawCurlForce CIVRawPotentialRescaling CIVLiftedWeakEquation
open scoped Topology ContDiff NNReal

/-- One constructed threshold transports the complete raw local bounds
and raw force equation into the existing time-control interface. Every
field uses the same threshold; no extension derivative is bounded. -/
theorem local_force_bounds_of_raw_fields
    {B A W Q Bf Uf : ℕ → Profile} {δ : ℕ → ℝ}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hA : ∀ n, ContDiff ℝ ∞ (A n))
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    {a : ℝ} (ha : 0 < a) {J : Set ℝ} {S : Set LiftSpace}
    (hsep : ∀ y ∈ S, a < ‖y.1‖ ^ 2 / 2)
    (M L D E H K Lq : ℝ≥0) (hδ : ∀ n, δ n ^ 2 ≤ E)
    (hlip : ∀ n t, t ∈ J → LipschitzOnWith Lq (fun y => rawLift (Q n) (t, y)) S)
    (hq : ∀ n t, t ∈ J → ∀ y ∈ S, |rawLift (Q n) (t, y)| ≤ M)
    (hb : ∀ n t, t ∈ J → ∀ y ∈ S, ‖rawDrift (B n) (W n) (t, y)‖ ≤ L)
    (hd : ∀ n t, t ∈ J → ∀ y ∈ S, |rawDivergence (B n) (W n) (t, y)| ≤ D)
    (hH : ∀ n t, t ∈ J → ∀ y ∈ S, |rawLift (A n) (t, y) ^ 2| ≤ H)
    (hfr : ∀ n t, t ∈ J → ∀ y ∈ S, ‖y.1‖ * |rawLift (Bf n) (t, y)| ≤ K)
    (hfz : ∀ n t, t ∈ J → ∀ y ∈ S, |rawLift (Uf n) (t, y)| ≤ δ n * K)
    (hforce : ∀ n t, t ∈ J → ∀ y ∈ S,
      potentialOperator (δ n) (fun p => -p.2.1 * B n p) (W n) (A n) (Q n)
        (t, (‖y.1‖, y.2)) = rawSource (δ n) (Bf n) (Uf n) (t, (‖y.1‖, y.2))) :
    LocalForceBounds (fun n => energyExtension a (B n)) (fun n => energyExtension a (A n))
      (fun n => energyExtension a (W n)) (fun n => energyExtension a (Q n))
      (fun n => energyExtension a (Bf n)) (fun n => energyExtension a (Uf n)) δ J S := by
  have he (f : Profile) (t : ℝ) (y : LiftSpace) (hy : y ∈ S) :
      lift (energyExtension a f) t y = rawLift f (t, y) :=
    (lift_energyExtension_eventuallyEq ha f (p := (t, y)) (hsep y hy)).eq_of_nhds
  have hR (y : LiftSpace) (hy : y ∈ S) : 0 < ‖y.1‖ := by
    have hh := hsep y hy
    nlinarith [norm_nonneg y.1]
  refine ⟨M, L, D, E, H, K, Lq, hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [he (Q n) t x hx, he (Q n) t y hy]
    exact (hlip n t ht).dist_le_mul x hx y hy
  · intro n t ht y hy
    rw [he (Q n) t y hy]
    exact hq n t ht y hy
  · intro n t ht y hy
    have hb' : drift (energyExtension a (B n)) (energyExtension a (W n)) t y =
        rawDrift (B n) (W n) (t, y) :=
      (drift_energyExtension_eventuallyEq ha (B n) (W n) (p := (t, y)) (hsep y hy)).eq_of_nhds
    rw [hb']
    exact hb n t ht y hy
  · intro n t ht y hy
    rw [divergence_energyExtension_eq ha (hB n) (hW n) (p := (t, y)) (hsep y hy)]
    exact hd n t ht y hy
  · intro n t ht y hy
    rw [he (A n) t y hy]
    exact hH n t ht y hy
  · intro n t ht y hy
    rw [he (Bf n) t y hy]
    exact hfr n t ht y hy
  · intro n t ht y hy
    rw [he (Uf n) t y hy]
    exact hfz n t ht y hy
  · intro n t ht
    exact Eventually.of_forall fun y hy =>
      (energyExtension_operator ha (hA n) (hQ n) (δ n)
        (p := (t, (‖y.1‖, y.2))) (hR y hy) (hsep y hy)).trans
          ((hforce n t ht y hy).trans (energyExtension_source ha (hBf n) (hUf n)
            (δ n) (p := (t, y)) (hsep y hy)).symm)

/-- Local, constructed coordinate extensions provide one common scalar
subsequence. The observed scalar remains Q_n(t,|X|,Z), including for the
finite early indices; the extension is only a local proof device. -/
theorem exists_raw_subsequence_of_local_extensions
    {B A W Q Bf Uf : ℕ → Profile} {δ : ℕ → ℝ} (T : ℝ)
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hA : ∀ n, ContDiff ℝ ∞ (A n))
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ : ∀ n, 0 ≤ δ n)
    (hlocal : ∀ p : AncientDomain T, ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℝ, 0 < ρ ∧
      (∀ y ∈ closedBall p.1.2 ρ, a < ‖y.1‖ ^ 2 / 2) ∧
      LocalForceBounds
        (fun n => energyExtension a (B (N + n)))
        (fun n => energyExtension a (A (N + n)))
        (fun n => energyExtension a (W (N + n)))
        (fun n => energyExtension a (Q (N + n)))
        (fun n => energyExtension a (Bf (N + n)))
        (fun n => energyExtension a (Uf (N + n)))
        (fun n => δ (N + n)) (Icc (p.1.1 - 1) T) (closedBall p.1.2 ρ)) :
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K →
        TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop K := by
  let f : ℕ → C(AncientDomain T, ℝ) := fun n =>
    ⟨fun p => rawLift (Q n) p.1,
      (rawLift_continuous (hQ n).continuous).comp continuous_subtype_val⟩
  apply exists_common_subsequence f
  · intro p
    obtain ⟨N, a, ha, ρ, hρ, hsep, M, L, D, E, S, K, Lq,
      hδ2, hlip, hq, hb, hd, hH, hfr, hfz, hforce⟩ := hlocal p
    have he (n : ℕ) (t : ℝ) (y : LiftSpace) (hy : y ∈ closedBall p.1.2 ρ) :
        lift (energyExtension a (Q (N + n))) t y = rawLift (Q (N + n)) (t, y) :=
      (lift_energyExtension_eventuallyEq ha (Q (N + n)) (p := (t, y)) (hsep y hy)).eq_of_nhds
    apply equicontinuousAt_nat_of_tail f N
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hpJ : p.1.1 ∈ Icc (p.1.1 - 1) T := ⟨by linarith, p.2.1⟩
    have hpx : p.1.2 ∈ closedBall p.1.2 ρ := mem_closedBall_self hρ.le
    obtain ⟨γ, hγ, htime⟩ := time_equicontinuity_at
      (fun n => energyExtension_smooth ha (hB (N + n)))
      (fun n => energyExtension_smooth ha (hA (N + n)))
      (fun n => energyExtension_smooth ha (hW (N + n)))
      (fun n => energyExtension_smooth ha (hQ (N + n)))
      (fun n => energyExtension_smooth ha (hBf (N + n)))
      (fun n => energyExtension_smooth ha (hUf (N + n)))
      (fun n => hδ (N + n)) (convex_Icc _ _) M L D E S K Lq hδ2 p.1.2 hρ
      hlip hq hb hd hH hfr hfz hforce (ε / 2) (by positivity)
    let e := ε / (2 * ((Lq : ℝ) + 1))
    have he0 : 0 < e := by dsimp [e]; positivity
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
    have hep : f (N + n) p = lift (energyExtension a (Q (N + n))) p.1.1 p.1.2 :=
      (he n p.1.1 p.1.2 hpx).symm
    have hez : f (N + n) z = lift (energyExtension a (Q (N + n))) z.1.1 z.1.2 :=
      (he n z.1.1 z.1.2 hxρ.le).symm
    rw [hep, hez]
    calc
      _ ≤ dist (lift (energyExtension a (Q (N + n))) p.1.1 p.1.2)
          (lift (energyExtension a (Q (N + n))) z.1.1 p.1.2) +
          dist (lift (energyExtension a (Q (N + n))) z.1.1 p.1.2)
            (lift (energyExtension a (Q (N + n))) z.1.1 z.1.2) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa only [Real.dist_eq, abs_sub_comm] using htime n p.1.1 hpJ z.1.1 hzJ htγ)
        (hs.trans_lt hsmall)
      _ = ε := by ring
  · intro p
    obtain ⟨N, a, ha, ρ, hρ, hsep, M, L, D, E, S, K, Lq,
      _hδ2, _hlip, hq, _hb, _hd, _hH, _hfr, _hfz, _hforce⟩ := hlocal p
    have hpx : p.1.2 ∈ closedBall p.1.2 ρ := mem_closedBall_self hρ.le
    have htail : ∀ᶠ n in atTop, ∀ z ∈ ({p} : Set (AncientDomain T)), |f n z| ≤ M := by
      refine eventually_atTop.2 ⟨N, ?_⟩
      intro n hn z hz
      have hzp : z = p := mem_singleton_iff.mp hz
      subst z
      have hh : |lift (energyExtension a (Q n)) p.1.1 p.1.2| ≤ M := by
        simpa only [Nat.add_sub_of_le hn] using
          hq (n - N) p.1.1 ⟨by linarith, p.2.1⟩ p.1.2 hpx
      have he : lift (energyExtension a (Q n)) p.1.1 p.1.2 = rawLift (Q n) p.1 :=
        (lift_energyExtension_eventuallyEq ha (Q n) (p := p.1) (hsep p.1.2 hpx)).eq_of_nhds
      change |rawLift (Q n) p.1| ≤ M
      rw [← he]
      exact hh
    obtain ⟨P, hP⟩ := exists_uniform_bound_of_eventual isCompact_singleton
      (fun n => (f n).continuous.continuousOn) M htail
    exact ⟨P, fun n => hP n p (mem_singleton p)⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarCompactness
