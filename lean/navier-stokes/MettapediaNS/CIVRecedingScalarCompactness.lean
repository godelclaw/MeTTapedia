import MettapediaNS.CIVRecedingContinuity
import MettapediaNS.CIVScalarCompactness
import MettapediaNS.CIVCurlForceCompactness
import MettapediaNS.CIVWeakFieldLimit

/-!
# One scalar subsequence for the actual receding-axis source

Actual observation rates and spatial C2 give local joint equicontinuity.
The smooth finite prefixes need not satisfy the physical equation there.
Compact-open extraction retains every spatial point and the closed
terminal time. No velocity limit or transport-product limit is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion
open CIVRecedingGeometry CIVRecedingActual CIVRecedingObservations CIVRecedingContinuity
open CIVRecedingPrices
open CIVActualScalarLipschitz
open scoped Topology ContDiff NNReal

/-- The spatial axis recedes; only the upper time boundary remains. -/
abbrev AncientDomain (T : ℝ) := {p : ProfilePoint // p.1 ≤ T}

instance ancientDomain_locallyCompact (T : ℝ) : LocallyCompactSpace (AncientDomain T) := by
  have hc : IsClosed {p : ProfilePoint | p.1 ≤ T} := isClosed_le continuous_fst continuous_const
  exact hc.locallyCompactSpace

private theorem window_of_norm {x : Plane} {L : ℝ} (hx : ‖x‖ ≤ L) : x ∈ window L := by
  have h1 : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  exact ⟨abs_le.mp (h1.trans hx), abs_le.mp (h2.trans hx)⟩

private theorem closedBall_window (x : Plane) {ρ L : ℝ} (hb : ‖x‖ + ρ ≤ L) :
    closedBall x ρ ⊆ window L := by
  intro y hy
  have hh : ‖y‖ ≤ dist y x + ‖x‖ := by
    simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (y - x) x
  have hd : dist y x ≤ ρ := hy
  apply window_of_norm
  linarith

/-- Compactness is obtained from one supplied actual source family.
Its full component jets, equation germs and internal force are retained;
no additional scalar PDE or time-derivative estimate is supplied. -/
theorem exists_scalar_limit_of_actual_source
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (hℓ0 : Tendsto ℓ atTop (𝓝 0)) (ha : Tendsto a atTop atTop)
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hC : 0 ≤ C) (hT : T < 0)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x) :
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K → TendstoUniformlyOn
        (fun n p => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
          (a (σ n)) (c (σ n)) p.1) q atTop K := by
  let f : ℕ → C(AncientDomain T, ℝ) := fun n =>
    ⟨fun p => actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) p.1,
      (actual_fields_smooth (δ := (ℓ n) ^ (2 * h)) (a := a n) (c := c n)
        (hG n) (hℓ n).ne').1.continuous.comp continuous_subtype_val⟩
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hd2 : Tendsto (fun n => ((ℓ n) ^ (2 * h)) ^ 2) atTop (𝓝 0) := by
    simpa using hδ0.pow 2
  have hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 :=
    (hd2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  apply CIVScalarCompactness.exists_common_subsequence f
  · intro p
    let L := ‖p.1.2‖ + 2
    let A := 1 - p.1.1
    have hb : 0 < -T := neg_pos.mpr hT
    have hK := jetConstant_nonneg hC hb
    have hball : closedBall p.1.2 1 ⊆ window L := closedBall_window p.1.2 (by dsimp [L]; linarith)
    have hall : ∀ᶠ n in atTop,
        (∀ t ∈ Icc (p.1.1 - 1) T, ∀ x ∈ window L,
          SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h (-T) ε t x) ∧
        ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 ∧ 1 ≤ a n - L := by
      filter_upwards [hsource A L (-T) hb, hsmall,
        ha.eventually (eventually_ge_atTop (L + 1))] with n hn hd hg
      refine ⟨?_, hd, by linarith⟩
      intro t ht x hx
      exact hn t (by simpa only [A, neg_sub, neg_neg] using ht) x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    have htail (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
    apply CIVCurlForceCompactness.equicontinuousAt_nat_of_tail f N
    rw [Metric.equicontinuousAt_iff]
    intro e he
    have hpJ : p.1.1 ∈ Icc (p.1.1 - 1) T := ⟨by linarith, p.2⟩
    have hpx : p.1.2 ∈ window L := hball (mem_closedBall_self zero_le_one)
    obtain ⟨γ, hγ, htime⟩ := time_equicontinuity_at
      (fun n => hG (N + n)) (fun n => hℓ (N + n)) (fun n => (htail n).2.1) hC hb
      (fun n => (htail n).2.2) (convex_Icc _ _) (fun n => (htail n).1)
      p.1.2 zero_lt_one hball (e / 2) (by positivity)
    let Lq := 4 * jetConstant C (-T)
    have hLq : 0 ≤ Lq := by dsimp [Lq]; positivity
    let d := e / (2 * (Lq + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    refine ⟨min 1 (min γ d), by positivity, ?_⟩
    intro z hz n
    change max (dist z.1.1 p.1.1) (dist z.1.2 p.1.2) < min 1 (min γ d) at hz
    have ht := lt_of_le_of_lt (le_max_left (dist z.1.1 p.1.1) (dist z.1.2 p.1.2)) hz
    have hx := lt_of_le_of_lt (le_max_right (dist z.1.1 p.1.1) (dist z.1.2 p.1.2)) hz
    have ht1 : |z.1.1 - p.1.1| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have htγ : |z.1.1 - p.1.1| < γ :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have hx1 : dist z.1.2 p.1.2 < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hxd : dist p.1.2 z.1.2 < d := by
      rw [dist_comm]
      exact lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
    have hzJ : z.1.1 ∈ Icc (p.1.1 - 1) T :=
      ⟨by have hh := (abs_lt.mp ht1).1; linarith, z.2⟩
    have hsp := (actual_spatial_lipschitz (hG (N + n)) (hℓ (N + n)) (htail n).2.1 hC hb
      ((htail n).1 z.1.1 hzJ)).dist_le_mul p.1.2 hpx z.1.2 (hball hx1.le)
    rw [Real.coe_toNNReal _ hLq] at hsp
    have hs : Lq * dist p.1.2 z.1.2 < e / 2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (Lq + 1))).mp hxd
      nlinarith [dist_nonneg (x := p.1.2) (y := z.1.2)]
    change dist (actualScalar (G (N + n)) (ℓ (N + n)) ((ℓ (N + n)) ^ (2 * h))
      (a (N + n)) (c (N + n)) p.1) (actualScalar (G (N + n)) (ℓ (N + n))
      ((ℓ (N + n)) ^ (2 * h)) (a (N + n)) (c (N + n)) z.1) < e
    calc
      _ ≤ dist (actualScalar (G (N + n)) (ℓ (N + n)) ((ℓ (N + n)) ^ (2 * h))
          (a (N + n)) (c (N + n)) p.1)
          (actualScalar (G (N + n)) (ℓ (N + n)) ((ℓ (N + n)) ^ (2 * h))
            (a (N + n)) (c (N + n)) (z.1.1, p.1.2)) +
        dist (actualScalar (G (N + n)) (ℓ (N + n)) ((ℓ (N + n)) ^ (2 * h))
          (a (N + n)) (c (N + n)) (z.1.1, p.1.2))
          (actualScalar (G (N + n)) (ℓ (N + n)) ((ℓ (N + n)) ^ (2 * h))
            (a (N + n)) (c (N + n)) z.1) := dist_triangle _ _ _
      _ < e / 2 + e / 2 := add_lt_add
        (by simpa only [Real.dist_eq, abs_sub_comm] using htime n p.1.1 hpJ z.1.1 hzJ htγ)
        (hsp.trans_lt hs)
      _ = e := by ring
  · intro p
    have hp : 0 < -p.1.1 := neg_pos.mpr (p.2.trans_lt hT)
    let L := ‖p.1.2‖ + 1
    let M : ℝ≥0 := (2 * jetConstant C (-p.1.1)).toNNReal
    have hx : p.1.2 ∈ window L := window_of_norm (by dsimp [L]; linarith)
    have htail : ∀ᶠ n in atTop, ∀ z ∈ ({p} : Set (AncientDomain T)), |f n z| ≤ M := by
      filter_upwards [hsource (-p.1.1) L (-p.1.1) hp, hsmall] with n hn hd z hz
      have hz' : z = p := mem_singleton_iff.mp hz
      subst z
      have D := hn p.1.1 (by simp) p.1.2 hx
      exact (scalar_first_jet_of_source (hG n) (hℓ n) hd D).1.trans (Real.le_coe_toNNReal _)
    obtain ⟨P, hP⟩ := CIVWeakFieldLimit.exists_uniform_bound_of_eventual isCompact_singleton
      (fun n => (f n).continuous.continuousOn) M htail
    exact ⟨P, fun n => hP n p (mem_singleton p)⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarCompactness
