import MettapediaNS.CIVPrelimitContinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# A common scalar limit for the CIV rescalings

Compact-open Arzela--Ascoli extracts one subsequence for every compact
subset of the off-axis ancient domain, including its terminal time.
The physical input is the local observation estimate for the complete
prelimit equation, together with local spatial Lipschitz control.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScalarCompactness

open Set Function Filter Metric MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation CIVPrelimitContinuity
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

/-- The terminal time is retained; only the spatial axis is removed. -/
abbrev AncientDomain (T : ℝ) := {p : ℝ × LiftSpace // p.1 ≤ T ∧ p.2.1 ≠ 0}

instance (T : ℝ) : LocallyCompactSpace (AncientDomain T) := by
  refine IsLocallyClosed.locallyCompactSpace (s := {p : ℝ × LiftSpace | p.1 ≤ T ∧ p.2.1 ≠ 0}) ?_
  exact ⟨{p : ℝ × LiftSpace | p.2.1 ≠ 0}, {p : ℝ × LiftSpace | p.1 ≤ T},
    isOpen_ne_fun continuous_snd.fst continuous_const,
    isClosed_le continuous_fst continuous_const, by
      ext p
      change (p.1 ≤ T ∧ p.2.1 ≠ 0) ↔ (p.2.1 ≠ 0 ∧ p.1 ≤ T)
      exact and_comm⟩

/-- Compact-open extraction uses a single subsequence on all compact sets.
The bound may depend on the observation point. -/
theorem exists_common_subsequence {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (f : ℕ → C(X, ℝ)) (heq : Equicontinuous (fun n x => f n x))
    (hb : ∀ x, ∃ M : ℝ, ∀ n, |f n x| ≤ M) :
    ∃ g : C(X, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K → TendstoUniformlyOn (fun n x => f (σ n) x) g atTop K := by
  classical
  let : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_iff_forall.mpr
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have heq' : Equicontinuous (fun f : range f => (f.1 : X → ℝ)) := by
    have h := heq.comp (fun g : range f => g.property.choose)
    convert h using 1
    funext g x
    exact congrArg (fun k : C(X, ℝ) => k x) g.property.choose_spec.symm
  have hc : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(X, ℝ) => (g : X → ℝ)) (𝔖 := {K | IsCompact K})
      (fun _ hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => heq'.equicontinuousOn K) (by
        intro K _ x _
        obtain ⟨M, hM⟩ := hb x
        refine ⟨Icc (-M) M, isCompact_Icc, ?_⟩
        rintro g ⟨n, rfl⟩
        exact abs_le.mp (hM n))
  obtain ⟨g, _, σ, hσ, hg⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨g, σ, hσ,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg⟩

/-- The local quantities appearing in the complete observation estimate.
All constants are uniform in the sequence index and on this cylinder;
they may vary between cylinders. -/
def LocalBounds (B F U Q : ℕ → Profile) (δ : ℕ → ℝ)
    (J : Set ℝ) (W : Set LiftSpace) : Prop :=
  ∃ M L D A S G Lq : ℝ≥0,
    (∀ n, δ n ^ 2 ≤ A) ∧
    (∀ n t, t ∈ J → LipschitzOnWith Lq (lift (Q n) t) W) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |lift (Q n) t y| ≤ M) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, ‖drift (B n) (U n) t y‖ ≤ L) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |liftedDivergence (B n) (U n) t y| ≤ D) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W, |(lift (F n) t y) ^ 2| ≤ S) ∧
    (∀ n t, t ∈ J → ∀ y ∈ W,
      |lift (anisotropicResidual (δ n) (B n) (F n) (U n) (Q n)) t y| ≤ G)

/-- The actual prelimit equation and local spatial bounds produce one
continuous off-axis ancient scalar limit. The terminal time belongs to
the domain, and the same strict subsequence works on every compact set. -/
theorem exists_lifted_subsequence {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : ℕ → Profile} {δ : ℕ → ℝ} (T : ℝ)
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hlocal : ∀ p : AncientDomain T, ∃ ρ > 0,
      LocalBounds B F U Q δ (Icc (p.1.1 - 1) T) (closedBall p.1.2 ρ)) :
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K →
        TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K := by
  let f : ℕ → C(AncientDomain T, ℝ) := fun n =>
    ⟨fun p => lift (Q n) p.1.1 p.1.2,
      (lift_smooth (hQ n)).continuous.comp continuous_subtype_val⟩
  apply exists_common_subsequence f
  · intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨ρ, hρ, M, L, D, A, S, G, Lq, hδ, hlip, hq, hb, hd, hH, hR⟩ := hlocal p
    have hpJ : p.1.1 ∈ Icc (p.1.1 - 1) T := ⟨by linarith, p.2.1⟩
    have hpx : p.1.2 ∈ closedBall p.1.2 ρ := mem_closedBall_self hρ.le
    obtain ⟨γ, hγ, htime⟩ := uniform_time_equicontinuity (μ := μ)
      hB hF hU hQ (convex_Icc _ _) M L D A S G Lq hδ hlip hq hb hd hH hR
      (K := {p.1.2}) hρ (by intro x hx; rw [mem_singleton_iff.mp hx])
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
      ⟨by have h := (abs_lt.mp ht1).1; linarith, z.2.1⟩
    have hs := (hlip n z.1.1 hzJ).dist_le_mul p.1.2 hpx z.1.2 hxρ.le
    have hsmall : (Lq : ℝ) * dist p.1.2 z.1.2 < ε / 2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * ((Lq : ℝ) + 1))).mp hxe
      nlinarith [dist_nonneg (x := p.1.2) (y := z.1.2)]
    calc
      dist (f n p) (f n z) ≤
          dist (lift (Q n) p.1.1 p.1.2) (lift (Q n) z.1.1 p.1.2) +
          dist (lift (Q n) z.1.1 p.1.2) (lift (Q n) z.1.1 z.1.2) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa only [Real.dist_eq, abs_sub_comm] using
          htime n p.1.1 hpJ z.1.1 hzJ p.1.2 (mem_singleton _) htγ)
        (hs.trans_lt hsmall)
      _ = ε := by ring
  · intro p
    obtain ⟨ρ, hρ, M, L, D, A, S, G, Lq, hδ, hlip, hq, hb, hd, hH, hR⟩ := hlocal p
    exact ⟨M, fun n => hq n p.1.1 ⟨by linarith, p.2.1⟩ p.1.2
      (mem_closedBall_self hρ.le)⟩

/-- Any pointwise uniform bound survives the common compact-uniform limit. -/
theorem limit_abs_le {T : ℝ} {Q : ℕ → Profile} {q : C(AncientDomain T, ℝ)}
    {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    (p : AncientDomain T) {M : ℝ}
    (hb : ∀ n, |lift (Q n) p.1.1 p.1.2| ≤ M) : |q p| ≤ M := by
  have hp := (hlim {p} isCompact_singleton).tendsto_at (mem_singleton p)
  exact le_of_tendsto hp.abs (Eventually.of_forall fun n => hb (σ n))

end Mettapedia.FluidDynamics.NavierStokes.CIVScalarCompactness
