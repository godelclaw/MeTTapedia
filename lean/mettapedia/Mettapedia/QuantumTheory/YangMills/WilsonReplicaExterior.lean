/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaDisintegration
import Mettapedia.ProbabilityTheory.ReplicaSwitchingMeasure

/-!
# Exterior shells in the original Wilson replica law

After integrating the good interior of a realized mask, the two
regional partitions give the orientation-dependent factors. The
exterior-only costs and the partition at the original pins give the
invariant part of the reference weight.

Above the connection threshold the same activation charge controls the
product of the exterior tail and the quadratic thermal prefactor.
Fourth moments and spatial covariance for bounded clipped marks then
give a summable covariance bound for the original marks, at fixed
history depth. Neither argument changes the pinned law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Finset MeasureTheory
open scoped Classical Topology

namespace Mettapedia.ProbabilityTheory

open _root_.ProbabilityTheory
  (covariance variance variance_nonneg variance_le_expectation_sq covariance_fun_sub_left
    covariance_fun_sub_right)
open ConditionalMoments (covariance_sq_le_variance_mul)
open Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel (integrable_continuous_fun)

def clip (L x : ℝ) : ℝ := max (-L) (min L x)

private theorem clip_properties {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    |clip L x| ≤ L ∧ |clip L x| ≤ |x| ∧ |x-clip L x| ≤ |x| := by
  by_cases hl : x ≤ -L
  · have hx : x ≤ 0 := hl.trans (neg_nonpos.mpr hL)
    have he : clip L x = -L := by
      unfold clip
      rw [min_eq_right (hx.trans hL),max_eq_left hl]
    rw [he,abs_neg,abs_of_nonneg hL,abs_of_nonpos hx,abs_of_nonpos (sub_nonpos.mpr hl)]
    exact ⟨le_rfl,by linarith,by linarith⟩
  · by_cases hu : L ≤ x
    · have hx := hL.trans hu
      have he : clip L x = L := by
        unfold clip
        rw [min_eq_left hu,max_eq_right ((neg_nonpos.mpr hL).trans hL)]
      rw [he,abs_of_nonneg hL,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact ⟨le_rfl,hu,by linarith⟩
    · have he : clip L x = x := by
        unfold clip
        rw [min_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hl)]
      rw [he,sub_self,abs_zero]
      exact ⟨abs_le.mpr ⟨le_of_not_ge hl,le_of_not_ge hu⟩,le_rfl,abs_nonneg _⟩

private theorem clip_squared_tail {L : ℝ} (hL : 0<L) (x : ℝ) :
    (x-clip L x)^2 ≤ x^4/L^2 := by
  by_cases hx : |x|≤L
  · have h := abs_le.mp hx
    have he : clip L x=x := by rw [clip,min_eq_right h.2,max_eq_right h.1]
    rw [he,sub_self,zero_pow (by decide : 2≠0)]
    positivity
  · have he := (clip_properties hL.le x).2.2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) he 2
    have h2 := pow_le_pow_left₀ hL.le (le_of_not_ge hx) 2
    rw [sq_abs,sq_abs] at h1
    rw [sq_abs] at h2
    apply h1.trans
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg x)).trans_eq (by ring)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem memLp_two_continuous (F : C(Ω,ℝ)) : MemLp F 2 μ :=
  MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (Filter.Eventually.of_forall F.norm_coe_le_norm)

private theorem variance_le_fourthMoment_add_one (F : C(Ω,ℝ)) {M : ℝ}
    (hM : (∫ x, (F x)^4 ∂μ) ≤ M) : variance F μ ≤ 1+M := by
  refine (variance_le_expectation_sq F.continuous.aestronglyMeasurable).trans ?_
  have hi := integral_mono (integrable_continuous_fun μ (F.continuous.pow 2))
    (integrable_continuous_fun μ ((F.continuous.pow 4).const_add 1))
    (fun x => show F x^2≤1+F x^4 by nlinarith only [sq_nonneg (F x^2-1/2)])
  rw [integral_add (integrable_const _) (integrable_continuous_fun μ (F.continuous.pow 4))] at hi
  simp only [Pi.pow_apply,integral_const,probReal_univ,smul_eq_mul,one_mul] at hi
  exact hi.trans (by linarith only [hM])

/-- Fourth moments let a bounded-mark spatial covariance estimate act on
the original marks. Clipping needs only the same mark supports. -/
theorem abs_covariance_le_of_fourthMoment (F G : C(Ω,ℝ)) {M C k d : ℝ}
    (hM : 0≤M)
    (hF : (∫ x, (F x)^4 ∂μ) ≤ M) (hG : (∫ x, (G x)^4 ∂μ) ≤ M)
    (hclip : ∀ L : ℝ, 0<L →
      |covariance (fun x => clip L (F x)) (fun x => clip L (G x)) μ| ≤
        L^2*C*Real.exp (-k*d)) :
    |covariance F G μ| ≤ (C+2*(1+M))*Real.exp (-(k/3)*d) := by
  let L := Real.exp (k*d/3)
  have hL : 0<L := Real.exp_pos _
  let F' : C(Ω,ℝ) := ⟨fun x=>clip L (F x),
    continuous_const.max (continuous_const.min F.continuous)⟩
  let G' : C(Ω,ℝ) := ⟨fun x=>clip L (G x),
    continuous_const.max (continuous_const.min G.continuous)⟩
  let I : ℝ := 1+M
  have hI : 0≤I := by dsimp [I]; positivity
  have htail (U U' : C(Ω,ℝ)) (he : ∀x, U' x=clip L (U x))
      (hU : (∫ x, (U x)^4 ∂μ) ≤ M) :
      variance (fun x=>U x-U' x) μ ≤ M/L^2 := by
    apply (variance_le_expectation_sq (U.continuous.sub U'.continuous).aestronglyMeasurable).trans
    have hi := integral_mono (integrable_continuous_fun μ ((U.continuous.sub U'.continuous).pow 2))
      (integrable_continuous_fun μ ((U.continuous.pow 4).div_const (L^2)))
      (fun x=>by
        change (U x-U' x)^2≤(U x)^4/L^2
        rw [he]
        exact clip_squared_tail hL (U x))
    rw [integral_div] at hi
    exact hi.trans (div_le_div_of_nonneg_right hU (sq_nonneg _))
  have hF' : (∫ x, (F' x)^4 ∂μ) ≤ M := by
    apply (integral_mono (integrable_continuous_fun μ (F'.continuous.pow 4))
      (integrable_continuous_fun μ (F.continuous.pow 4)) (fun x => ?_)).trans hF
    have hh := pow_le_pow_left₀ (abs_nonneg _) (clip_properties hL.le (F x)).2.1 4
    change (clip L (F x))^4 ≤ (F x)^4
    simpa only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using hh
  have hbound {U V : Ω→ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
      (hUv : variance U μ ≤ M/L^2) (hVv : variance V μ ≤ I) :
      |covariance U V μ| ≤ I/L := by
    apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg hI hL.le)).mp
    rw [sq_abs]
    have h := (covariance_sq_le_variance_mul hU hV).trans
      (mul_le_mul hUv hVv (variance_nonneg _ _) (div_nonneg hM (sq_nonneg _)))
    refine h.trans ?_
    rw [div_mul_eq_mul_div,div_pow]
    exact div_le_div_of_nonneg_right (by dsimp only [I]; nlinarith) (sq_nonneg _)
  have hCov1 := hbound ((memLp_two_continuous μ F).sub (memLp_two_continuous μ F'))
    (memLp_two_continuous μ G) (htail F F' (fun _=>rfl) hF)
    (variance_le_fourthMoment_add_one μ G hG)
  have hCov2 := hbound ((memLp_two_continuous μ G).sub (memLp_two_continuous μ G'))
    (memLp_two_continuous μ F') (htail G G' (fun _=>rfl) hG)
    (variance_le_fourthMoment_add_one μ F' hF')
  have hc1 := covariance_fun_sub_left (memLp_two_continuous μ F) (memLp_two_continuous μ F')
    (memLp_two_continuous μ G)
  have hc2 := covariance_fun_sub_right (memLp_two_continuous μ F') (memLp_two_continuous μ G)
    (memLp_two_continuous μ G')
  change |covariance (fun x => F x-F' x) G μ| ≤ I/L at hCov1
  change |covariance (fun x => G x-G' x) F' μ| ≤ I/L at hCov2
  rw [hc1] at hCov1
  rw [_root_.ProbabilityTheory.covariance_comm,hc2] at hCov2
  calc
    _ = |(covariance F G μ-covariance F' G μ)+(covariance F' G μ-covariance F' G' μ)+
        covariance F' G' μ| := by ring_nf
    _ ≤ |covariance F G μ-covariance F' G μ|+|covariance F' G μ-covariance F' G' μ|+
        |covariance F' G' μ| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ I/L+I/L+L^2*C*Real.exp (-k*d) :=
      add_le_add (add_le_add hCov1 hCov2) (hclip L hL)
    _ = _ := by
      have hi : 1/L = Real.exp (-(k/3)*d) := by
        dsimp only [L]
        rw [one_div,←Real.exp_neg]
        congr 1
        ring
      have hh : L^2*Real.exp (-k*d)=Real.exp (-(k/3)*d) := by
        dsimp only [L]
        rw [←Real.exp_nat_mul,←Real.exp_add]
        congr 1
        push_cast
        ring
      rw [show L^2*C*Real.exp (-k*d)=C*(L^2*Real.exp (-k*d)) by ring,hh]
      rw [show I/L=I*(1/L) by ring,hi]
      dsimp [I]
      ring

end Mettapedia.ProbabilityTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonReplicaExterior

open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedRegional (collar regionLaw regionLaw_probability regionLaw_collar)
open SU2WilsonCoordinates (chartBall smallHaar smallHaar_probability logChart expChart quaternion
  expChart_zero logChart_expChart norm_logChart_lt_of_mem_chartBall)
open SU2WilsonBlockIntegration (potential)
open StrongCouplingCrossing (Link Plaquette holonomy linkAt)
open WilsonCollarNormalization (chartBall_eq_potential_lt chartTail)
open WilsonCollarPartition (exteriorCost regionalLogPartition continuous_regionalLogPartition
  interactingCost continuous_interactingCost fixedCost_eq_interacting_add_exterior
  interactingWeight_eq_of_collar)
open WilsonCollarSpatial (Chart HistoryBounds)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedRegularRadius)
open WilsonWeightedHistoryHessian (rowBudget curvedRegularRadius_le)
open WilsonHistoryCollarConcentration (pinnedLaw curvedNoiseSourceRate)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonReplicaPartition
open WilsonReplicaChart
open WilsonReplicaPaths (Flag shortGraph rootBall mem_rootBall flagSupport flagBound flagBound_nonneg
  volumeFactor volumeFactor_pos volumeFactor_nonneg failedUnion failedRoots mem_failedRoots measurable_failedUnion connectionEvent
  region_flag_connection_le stepBudget connectionThreshold chartTail_budget_le_half one_le_connectionThreshold)
open WilsonReplicaDisintegration
open Mettapedia.ProbabilityTheory.ReplicaSwitching (orient connects abs_integral_mul_le_connected)
open Mettapedia.ProbabilityTheory.FiniteWitnesses (activationEventWeight measurable_activationEventWeight
  activationEventWeight_mem_Icc activationWeight activationWeight_nonneg activationLaw measureReal_activationLaw
  activeWalkConnection_of_sign_connection measurableSet_activeWalkConnection measurableSet_combinedActivation_event)

variable {n j : ℕ}

private theorem link_dist_le_side (l k : Link 4 n) : dist l k ≤ ((n+3 : ℕ) : ℝ) := by
  rw [StrongCouplingCrossing.dist_link_eq]
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ ((n+3 : ℕ) : ℝ))).mpr
  intro i
  apply (WilsonDyadicLocality.coordinate_dist_le _ _).trans
  have hl : ((l.1 i).val : ℝ) < ((n+3 : ℕ) : ℝ) := by exact_mod_cast (l.1 i).val_lt
  have hk : ((k.1 i).val : ℝ) < ((n+3 : ℕ) : ℝ) := by exact_mod_cast (k.1 i).val_lt
  have hl₀ : 0 ≤ ((l.1 i).val : ℝ) := Nat.cast_nonneg _
  have hk₀ : 0 ≤ ((k.1 i).val : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith only [hk,hl₀], by linarith only [hl,hk₀]⟩

/-- All unpinned exterior roots may enter an observable. Only the ones
in the interacting collar enter the regional partition. -/
def freeExterior (P B : Finset (NoiseIndex n j)) : Finset (NoiseIndex n j) :=
  (P ∪ goodInterior P B)ᶜ

@[simp] theorem mem_freeExterior {P B : Finset (NoiseIndex n j)} {i : NoiseIndex n j} :
    i ∈ freeExterior P B ↔ i ∉ P ∧ i ∉ goodInterior P B := by
  simp [freeExterior]

private def boundary (P B : Finset (NoiseIndex n j)) : Finset (NoiseIndex n j) :=
  (freeExterior P B).filter (· ∈ collar n j (goodInterior P B))

private def boundaryOrder (P B : Finset (NoiseIndex n j)) :
    Fin (boundary P B).card ↪ NoiseIndex n j :=
  (boundary P B).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_boundaryOrder (P B : Finset (NoiseIndex n j)) :
    univ.map (boundaryOrder P B) = boundary P B := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    exact ((boundary P B).equivFin.symm k).property
  · intro hi
    refine mem_map.mpr ⟨(boundary P B).equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
    simp [boundaryOrder]

private theorem boundaryOrder_mem (P B : Finset (NoiseIndex n j)) (a : Fin (boundary P B).card) :
    boundaryOrder P B a ∈ freeExterior P B :=
  (mem_filter.mp ((boundary P B).equivFin.symm a).property).1

private theorem shellSupport_le_ball (P B : Finset (NoiseIndex n j))
    (a : Fin (boundary P B).card) (s : ℕ) :
    insert (boundaryOrder P B a) (earlierBall (boundaryOrder P B) a s) ⊆
      exteriorBall (freeExterior P B) (origin n j (boundaryOrder P B a)) s := by
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_exteriorBall.mpr ⟨boundaryOrder_mem P B a, by simp⟩
  · obtain ⟨hp, hd⟩ := mem_filter.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hp
    exact mem_exteriorBall.mpr ⟨boundaryOrder_mem P B b, hd⟩

/-- The pins are kept even when all the other exterior coordinates are
set to the identity. -/
def pinExterior (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : NoiseConfig n j :=
  patchedExterior P 1 ξ

private theorem exteriorFields_at (D : Finset (NoiseIndex n j)) (b : Exterior D)
    (i : NoiseIndex n j) (hi : i ∉ D) :
    ((exteriorFields D b).1 i, (exteriorFields D b).2 i) = b ⟨i,hi⟩ := by
  simp only [exteriorFields, WilsonPinnedIntegral.fill, dite_eq_right hi, Prod.eta]

private theorem exteriorFields_at_inside (D : Finset (NoiseIndex n j)) (b : Exterior D)
    (i : NoiseIndex n j) (hi : i ∈ D) :
    ((exteriorFields D b).1 i, (exteriorFields D b).2 i) = (1,1) := by
  simp only [exteriorFields, WilsonPinnedIntegral.fill, dite_eq_left hi, Pi.one_apply]

private theorem exteriorFields_orient_complement (P B : Finset (NoiseIndex n j))
    (b : Exterior (goodInterior P B)) (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    exteriorFields (goodInterior P B) (orient (exteriorComponent P B) (fun i => !(σ i)) b) =
    (exteriorFields (goodInterior P B) (orient (exteriorComponent P B) σ b)).swap := by
  apply Prod.ext <;> funext i
  all_goals
    by_cases hi : i ∈ goodInterior P B
    · simp [exteriorFields, WilsonPinnedIntegral.fill, hi]
    · cases h : σ (exteriorComponent P B ⟨i,hi⟩) <;>
        simp [exteriorFields, WilsonPinnedIntegral.fill, hi, orient, h]

/-- Sign support attached to a patch of exterior roots. Pinned roots
make no contribution to the sign support. -/
def signSupport (P B : Finset (NoiseIndex n j)) (S : Finset (NoiseIndex n j)) :
    Finset (Option (shortGraph B).ConnectedComponent) :=
  (univ.filter (fun i : {i // i ∉ goodInterior P B} => i.val ∉ P ∧ i.val ∈ S)).image
    (exteriorComponent P B)

private theorem exteriorFields_orient_eqOn (P B : Finset (NoiseIndex n j))
    (S : Finset (NoiseIndex n j)) (hS : S ⊆ freeExterior P B) (b : Exterior (goodInterior P B))
    {σ τ : Option (shortGraph B).ConnectedComponent → Bool}
    (hστ : ∀ c ∈ signSupport P B S, σ c = τ c) (i : NoiseIndex n j) (hi : i ∈ S) :
    let x := exteriorFields (goodInterior P B) (orient (exteriorComponent P B) σ b)
    let y := exteriorFields (goodInterior P B) (orient (exteriorComponent P B) τ b)
    (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
  let c := exteriorComponent P B
  have hfree := mem_freeExterior.mp (hS hi)
  dsimp only
  rw [exteriorFields_at _ _ i hfree.2, exteriorFields_at _ _ i hfree.2]
  simp only [orient]
  rw [hστ (c ⟨i,hfree.2⟩) (mem_image.mpr
    ⟨⟨i,hfree.2⟩,mem_filter.mpr ⟨mem_univ _,hfree.1,hi⟩,rfl⟩)]

private theorem signSupport_witness (P B : Finset (NoiseIndex n j))
    (l : Link 4 n) (s : ℕ) {c : Option (shortGraph B).ConnectedComponent}
    (hc : c ∈ signSupport P B (exteriorBall (freeExterior P B) l s)) :
    ∃ b : B, dist l (origin n j b.val) ≤ (s:ℝ)+4 ∧
      c = some ((shortGraph B).connectedComponentMk b) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hp,hi⟩ := (mem_filter.mp hi).2
  refine ⟨exteriorAnchor P B i hp, ?_, by simp [exteriorComponent, hp]⟩
  exact (dist_triangle _ (origin n j i.val) _).trans
    (add_le_add (mem_exteriorBall.mp hi).2 (exteriorAnchor_distance P B i hp))

private theorem measurableSet_exteriorMask (P B D : Finset (NoiseIndex n j))
    {r : ℝ} (hrπ : r ≤ Real.pi) : MeasurableSet {b | exteriorBadMask P D r b = B} :=
  (measurableSet_badMask (P := P ∪ D) (B := B) hrπ).preimage (continuous_exteriorFields D).measurable

private theorem measurePreserving_orient_mask (P B : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) {r : ℝ} (hrπ : r ≤ Real.pi)
    (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    let D := goodInterior P B
    let ν := (exteriorReference P D ξ).restrict {b | exteriorBadMask P D r b = B}
    MeasurePreserving (orient (exteriorComponent P B) σ) ν ν := by
  intro D ν
  let S : Set (Exterior D) := {b | exteriorBadMask P D r b = B}
  let o : Exterior D → Exterior D := orient (exteriorComponent P B) σ
  have hm := measurePreserving_exterior_orient P D ξ (exteriorComponent P B) σ
  have hp : o ⁻¹' S = S := by
    ext b
    simp only [S, o, Set.mem_preimage, Set.mem_ofPred_eq, exteriorBadMask_orient]
  refine ⟨hm.measurable, ?_⟩
  change Measure.map o ((exteriorReference P D ξ).restrict S) = _
  rw [← hp, ← Measure.restrict_map hm.measurable (measurableSet_exteriorMask P B D hrπ), hm.map_eq]

private def shellFlagEmbedding (P B : Finset (NoiseIndex n j)) :
    (Fin (boundary P B).card × Fin (n+4)) ↪ Flag Pᶜ (n+4) where
  toFun a := (⟨boundaryOrder P B a.1, mem_compl.mpr (mem_freeExterior.mp (boundaryOrder_mem P B a.1)).1⟩,a.2)
  inj' := by
    intro a b h
    exact Prod.ext ((boundaryOrder P B).injective (congrArg (fun i => i.1.val) h))
      (congrArg (fun i : Flag Pᶜ (n+4) => i.2) h)

private def extendShell (P B : Finset (NoiseIndex n j)) {X : Type*}
    (f : (Fin (boundary P B).card × Fin (n+4)) → X) (base : X) : Flag Pᶜ (n+4) → X :=
  Function.extend (shellFlagEmbedding P B) f (fun _ => base)

@[simp] private theorem extendShell_apply (P B : Finset (NoiseIndex n j)) {X : Type*}
    (f : (Fin (boundary P B).card × Fin (n+4)) → X) (base : X) (a : Fin (boundary P B).card × Fin (n+4)) :
    extendShell P B f base (shellFlagEmbedding P B a) = f a :=
  (shellFlagEmbedding P B).injective.extend_apply _ _ _

private theorem extendShell_of_notMem_range (P B : Finset (NoiseIndex n j)) {X : Type*}
    (f : (Fin (boundary P B).card × Fin (n+4)) → X) (base : X) (a : Flag Pᶜ (n+4))
    (ha : a ∉ Set.range (shellFlagEmbedding P B)) : extendShell P B f base a = base :=
  Function.extend_apply' _ _ _ ha

private theorem prod_extendShell (P B : Finset (NoiseIndex n j))
    (w : Fin (boundary P B).card × Fin (n+4) → ℝ) :
    (∏ a, extendShell P B w 1 a) = ∏ a, w a := by
  let e := shellFlagEmbedding P B
  calc
    _ = ∏ a ∈ univ.map e, extendShell P B w 1 a := by
      symm
      apply prod_subset (subset_univ _)
      intro a _ ha
      exact extendShell_of_notMem_range P B w 1 a (by simpa [e] using ha)
    _ = _ := by rw [prod_map]; simp only [e, extendShell_apply]

section ShellWeights

variable (β α : ℝ) (V : Field n) (P B : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (r : ℝ)
local notation "D" => goodInterior P B
local notation "L" => regionalLogPartition β α V D (Measure.pi (fun _ : D => smallHaar r))
local notation "E" => Exterior D
local notation "W" => Flag Pᶜ (n+4)

private def shellFactor (a : W) (b : E) : ℝ :=
  extendShell P B (fun u : Fin (boundary P B).card × Fin (n+4) =>
    let x := exteriorFields D b
    Real.exp (shellIncrement L (boundaryOrder P B) (pinExterior P ξ) x.1 u.1 u.2.val +
      shellIncrement L (boundaryOrder P B) (pinExterior P ξ) x.2 u.1 u.2.val)) 1 a

private def shellBaseline (rate cap uV : ℝ) (a : W) : ℝ :=
  extendShell P B (fun u : Fin (boundary P B).card × Fin (n+4) =>
    Real.exp (-(2*thermalShellBound α j rate cap uV u.2.val))) 1 a

private def rawShellActivation (rate cap uV : ℝ) (a : W) (b : E) : ℝ :=
  extendShell P B (fun u : Fin (boundary P B).card × Fin (n+4) =>
    shellActivation L (boundaryOrder P B) (pinExterior P ξ) u.1 u.2.val
      (thermalShellBound α j rate cap uV u.2.val) (exteriorFields D b)) 0 a

/-- The shell label uses its exact probability on regular exteriors.
Clipping extends the function to a measurable probability on all inputs. -/
def exteriorActivation (rate cap uV : ℝ) (a : W) (b : E) : ℝ :=
  max 0 (min 1 (rawShellActivation β α V P B ξ r rate cap uV a b))

theorem exteriorActivation_mem_Icc (rate cap uV : ℝ) (a : W) (b : E) :
    exteriorActivation β α V P B ξ r rate cap uV a b ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem exteriorActivation_eq_raw (rate cap uV : ℝ) (a : W) (b : E)
    (h : rawShellActivation β α V P B ξ r rate cap uV a b ∈ Set.Icc 0 1) :
    exteriorActivation β α V P B ξ r rate cap uV a b = rawShellActivation β α V P B ξ r rate cap uV a b := by
  rw [exteriorActivation, min_eq_right h.2, max_eq_right h.1]

private theorem continuous_logPartition (hr : 0 < r) (hrπ : r ≤ Real.pi) : Continuous L := by
  let _ := smallHaar_probability hr hrπ
  exact continuous_regionalLogPartition _ _ _ _ _

private theorem continuous_shellFactor (hr : 0 < r) (hrπ : r ≤ Real.pi) (a : W) :
    Continuous (shellFactor β α V P B ξ r a) := by
  change Continuous (fun b : E => shellFactor β α V P B ξ r a b)
  by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
  · obtain ⟨u,rfl⟩ := ha
    simp only [shellFactor, extendShell_apply]
    have h := continuous_shellIncrement (continuous_logPartition β α V P B r hr hrπ)
      (boundaryOrder P B) (pinExterior P ξ) u.1 u.2.val
    exact ((h.comp (continuous_exteriorFields D).fst).add
      (h.comp (continuous_exteriorFields D).snd)).rexp
  · simpa only [shellFactor, extendShell_of_notMem_range _ _ _ _ _ ha] using
      (continuous_const : Continuous fun _ : E => (1:ℝ))

theorem measurable_exteriorActivation (hr : 0 < r) (hrπ : r ≤ Real.pi) (rate cap uV : ℝ) (a : W) :
    Measurable (exteriorActivation β α V P B ξ r rate cap uV a) := by
  have h : Measurable (rawShellActivation β α V P B ξ r rate cap uV a) := by
    change Measurable (fun b : E => rawShellActivation β α V P B ξ r rate cap uV a b)
    by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
    · obtain ⟨u,rfl⟩ := ha
      simp only [rawShellActivation, extendShell_apply]
      exact (measurable_shellActivation (continuous_logPartition β α V P B r hr hrπ)
        (boundaryOrder P B) (pinExterior P ξ) u.1 u.2.val _).comp (continuous_exteriorFields D).measurable
    · simpa only [rawShellActivation, extendShell_of_notMem_range _ _ _ _ _ ha] using
        (measurable_const : Measurable fun _ : E => (0:ℝ))
  exact measurable_const.max (measurable_const.min h)

private def referenceWeight (b : E) : ℝ :=
  let x := exteriorFields D b
  Real.exp (-exteriorCost β α V D x.1 - exteriorCost β α V D x.2 + 2*L (pinExterior P ξ))

private theorem continuous_referenceWeight : Continuous (referenceWeight β α V P B ξ r) := by
  have he : Continuous (exteriorCost β α V D) := by
    have h (x : NoiseConfig n j) : exteriorCost β α V D x =
        SU2WilsonAveragedFixedRoot.fixedCost n j β α V x - interactingCost β α V D x := by
      linarith only [fixedCost_eq_interacting_add_exterior β α V D x]
    rw [show exteriorCost β α V D = _ from funext h]
    exact (SU2WilsonAveragedFixedRoot.fixedCost n j β α V).continuous.sub
      (continuous_interactingCost β α V D)
  have hx := continuous_exteriorFields D
  exact (((he.comp hx.fst).neg.sub (he.comp hx.snd)).add continuous_const).rexp

private theorem referenceWeight_orient (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    ∀ᵐ b ∂exteriorReference P D ξ,
      referenceWeight β α V P B ξ r (orient (exteriorComponent P B) σ b) =
        referenceWeight β α V P B ξ r b := by
  filter_upwards [ae_goodInterior_exteriorCost_orient β α V P B ξ σ] with x hx
  simp only [referenceWeight]
  congr 1
  linarith only [hx]

private theorem exteriorWeight_eq_shellProduct (b : E)
    (hb : ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val)) :
    exteriorWeight β α V D r b = referenceWeight β α V P B ξ r b *
      ∏ a, shellFactor β α V P B ξ r a b := by
  let x := exteriorFields D b
  let f := pinExterior P ξ
  let e := boundaryOrder P B
  have he (i : NoiseIndex n j) (hi : i ∈ collar n j D) (hD : i ∉ D) :
      x.1 i = patchedExterior (boundary P B) f x.1 i ∧ x.2 i = patchedExterior (boundary P B) f x.2 i := by
    by_cases hp : i ∈ P
    · have hn : i ∉ boundary P B := fun h => (mem_freeExterior.mp (mem_filter.mp h).1).1 hp
      have h := (exteriorFields_at D b i hD).trans (hb ⟨i,hD⟩ hp)
      simpa only [patchedExterior_apply, hn, ite_false, f, pinExterior, hp, ite_true] using
        And.intro (congrArg Prod.fst h) (congrArg Prod.snd h)
    · have h : i ∈ boundary P B := mem_filter.mpr ⟨mem_freeExterior.mpr ⟨hp,hD⟩,hi⟩
      simp only [patchedExterior_apply, h, ite_true, and_self]
  have hL (ζ ζ' : NoiseConfig n j) (h : ∀ i ∈ collar n j D, i ∉ D → ζ i = ζ' i) :
      L ζ = L ζ' := by
    simp only [regionalLogPartition, interactingWeight_eq_of_collar β α V D ζ ζ' h]
  have hx := hL x.1 _ (fun i hi hD => (he i hi hD).1)
  have hy := hL x.2 _ (fun i hi hD => (he i hi hD).2)
  have hp := pairedExterior_eq_product_shell L e f x.1 x.2 (n+3)
    (fun a c => link_dist_le_side (origin n j (e a)) (origin n j (e c)))
  rw [map_boundaryOrder P B, ← hx, ← hy] at hp
  have hprod : (∏ a, shellFactor β α V P B ξ r a b) = ∏ a : Fin (boundary P B).card,
      ∏ s ∈ range (n+3+1), Real.exp (shellIncrement L e f x.1 a s + shellIncrement L e f x.2 a s) := by
    unfold shellFactor
    rw [prod_extendShell, Fintype.prod_prod_type]
    apply prod_congr rfl
    intro a _
    exact Fin.prod_univ_eq_prod_range (fun s => Real.exp
      (shellIncrement L e f x.1 a s + shellIncrement L e f x.2 a s)) (n+4)
  change Real.exp (-exteriorCost β α V D x.1 - exteriorCost β α V D x.2 + L x.1 + L x.2) = _
  rw [hprod, referenceWeight]
  rw [show -exteriorCost β α V D x.1 - exteriorCost β α V D x.2 + L x.1 + L x.2 =
    (-exteriorCost β α V D x.1 - exteriorCost β α V D x.2) + (L x.1 + L x.2) by ring,
    Real.exp_add, Real.exp_add (L x.1), hp, ← mul_assoc, ← Real.exp_add]

private def shellSignSupport (a : W) : Finset (Option (shortGraph B).ConnectedComponent) :=
  signSupport P B (exteriorBall (freeExterior P B) (origin n j a.1.val) a.2.val)

private theorem shellFactor_depends (a : W) (b : E) :
    DependsOn (fun σ => shellFactor β α V P B ξ r a (orient (exteriorComponent P B) σ b))
      (shellSignSupport P B a : Set (Option (shortGraph B).ConnectedComponent)) := by
  intro σ τ hστ
  by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
  · obtain ⟨u,rfl⟩ := ha
    have h (i : NoiseIndex n j)
        (hi : i ∈ insert (boundaryOrder P B u.1) (earlierBall (boundaryOrder P B) u.1 u.2.val)) :=
      exteriorFields_orient_eqOn P B _ (fun _ h => (mem_exteriorBall.mp h).1) b hστ i
        (shellSupport_le_ball P B u.1 u.2.val hi)
    simp only [shellFactor, extendShell_apply]
    refine congrArg Real.exp (congrArg₂ (fun x y : ℝ => x + y) ?_ ?_)
    · exact shellIncrement_depends _ _ _ _ _ (fun i hi => congrArg Prod.fst (h i hi))
    · exact shellIncrement_depends _ _ _ _ _ (fun i hi => congrArg Prod.snd (h i hi))
  · simp only [shellFactor, extendShell_of_notMem_range _ _ _ _ _ ha]

private theorem shellFactor_even (a : W) (b : E) (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    shellFactor β α V P B ξ r a (orient (exteriorComponent P B) (fun i => !(σ i)) b) =
      shellFactor β α V P B ξ r a (orient (exteriorComponent P B) σ b) := by
  by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
  · obtain ⟨u,rfl⟩ := ha
    simp only [shellFactor, extendShell_apply, exteriorFields_orient_complement, Prod.swap, add_comm]
  · simp only [shellFactor, extendShell_of_notMem_range _ _ _ _ _ ha]

end ShellWeights

section RegularBounds

variable {β α : ℝ} {V : Field n} {P B : Finset (NoiseIndex n j)} {ξ : NoiseConfig n j} {r : ℝ}
local notation "D" => goodInterior P B
local notation "E" => Exterior D

def chartRate (bounds : HistoryBounds n j α β V) : ℝ :=
  1/(4096*(3+2*bounds.upperRate/bounds.lowerRate)^12)

theorem chartRate_pos (bounds : HistoryBounds n j α β V) : 0 < chartRate bounds := by
  unfold chartRate
  positivity [bounds.upperRate_pos, bounds.lowerRate_pos]

private theorem radius_le_pi (bounds : HistoryBounds n j α β V) (hrbound : 3*r ≤ bounds.radius) :
    r ≤ Real.pi := by linarith only [hrbound.trans bounds.radius_le, Real.two_le_pi]

private theorem one_mem_chartBall (hr : 0 < r) : (1:SU2) ∈ chartBall r := by
  exact ⟨0, by simpa only [Metric.mem_ball,dist_self] using hr, expChart_zero⟩

private theorem expChart_logChart_of_mem (hrπ : r ≤ Real.pi) {u : SU2} (hu : u ∈ chartBall r) :
    expChart (logChart u) = u := by
  obtain ⟨v,hv,rfl⟩ := hu
  rw [logChart_expChart ((by simpa only [Metric.mem_ball, dist_zero_right] using hv : ‖v‖ < r).trans_le hrπ)]

private def exteriorChart (bounds : HistoryBounds n j α β V) (hα : 0 < α)
    (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius) (U : Finset (NoiseIndex n j))
    {κ : Type*} [Fintype κ] (a : κ) (X : κ → NoiseConfig n j)
    (hX : ∀ c i, X c i ∈ chartBall r) : Chart κ where
  n := n
  j := j
  α := α
  width_pos := hα
  β := β
  retained := V
  region := U
  bounds := bounds.restrict (Finset.subset_univ U)
  r := r
  radius_pos := hr
  radius_le := hrbound
  exterior := fun c i => logChart (X c i)
  exterior_le := fun c i _ => (norm_logChart_lt_of_mem_chartBall (radius_le_pi bounds hrbound) (hX c i)).le.trans
    (by
      change r ≤ bounds.radius
      linarith only [hrbound,hr])
  coefficient := fun c => if c = a then 1 else 0
  coefficient_nonneg := fun c => by split_ifs <;> norm_num
  coefficient_sum := by simp

private theorem exteriorGroup_exteriorChart (bounds : HistoryBounds n j α β V) (hα : 0 < α)
    (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius) (U : Finset (NoiseIndex n j))
    {κ : Type*} [Fintype κ] (a : κ) (X : κ → NoiseConfig n j) (hX : ∀ c i, X c i ∈ chartBall r)
    (c : κ) : exteriorGroup (exteriorChart bounds hα hr hrbound U a X hX) c = X c :=
  funext (fun i => expChart_logChart_of_mem (radius_le_pi bounds hrbound) (hX c i))

private theorem potential_le_cap (hβ : 0 ≤ β) (hr : 0 < r) (hrπ : r ≤ Real.pi)
    {u : SU2} (hu : u ∈ chartBall r) : β * potential u ≤ β*r^2/2 := by
  have hp : potential u < 1-Real.cos r := by
    rwa [chartBall_eq_potential_lt hr hrπ] at hu
  have hc : 1-Real.cos r ≤ r^2/2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x := r)]
  exact (mul_le_mul_of_nonneg_left (hp.le.trans hc) hβ).trans_eq (by ring)

/-- The actual exteriors and their chart representatives agree at every
root used by the regular conditional law. The raw values away from this
collar can still enter the observable. -/
private def exteriorData (P B : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (b : Exterior (goodInterior P B)) :
    Bool × Bool → NoiseConfig n j :=
  fun c => if c.1 then (exteriorFields (goodInterior P B) b).2 else
    if c.2 then (exteriorFields (goodInterior P B) b).1 else pinExterior P ξ

private def exteriorClip (U : Finset (NoiseIndex n j)) (x : NoiseConfig n j) : NoiseConfig n j :=
  patchedExterior (collar n j U \ U) 1 x

private theorem exteriorClip_eq (x : NoiseConfig n j) {i : NoiseIndex n j}
    (hi : i ∈ collar n j D) (hd : i ∉ D) : exteriorClip D x i = x i := by
  simp only [exteriorClip, patchedExterior_apply, mem_sdiff.mpr ⟨hi,hd⟩, ite_true]

private theorem exteriorData_regular (hr : 0 < r) (b : E)
    (hb : ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val))
    (hm : exteriorBadMask P D r b = B) (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (c : Bool × Bool) (i : NoiseIndex n j) : exteriorClip D (exteriorData P B ξ b c) i ∈ chartBall r := by
  have h := regularExterior_of_mask P B r ξ b hm hb hpin
  simp only [exteriorClip, patchedExterior_apply]
  split_ifs with hi
  · obtain ⟨hi,hd⟩ := mem_sdiff.mp hi
    have hs := h i hi hd
    rcases c with ⟨(_|_),(_|_)⟩
    · simp only [exteriorData, Bool.false_eq_true, ite_false, pinExterior, patchedExterior_apply]
      split_ifs with hp
      · exact hpin i hp
      · exact one_mem_chartBall hr
    · exact hs.1
    · exact hs.2
    · exact hs.2
  · exact one_mem_chartBall hr

private theorem shellIncrement_clip (b : E) (c : Bool × Bool) (a : Fin (boundary P B).card) (s : ℕ)
    (L : NoiseConfig n j → ℝ) (hL : ∀ x y, (∀ i ∈ collar n j D, i ∉ D → x i = y i) → L x = L y) :
    shellIncrement L (boundaryOrder P B) (pinExterior P ξ) (exteriorData P B ξ b c) a s =
    shellIncrement L (boundaryOrder P B) (exteriorClip D (pinExterior P ξ))
      (exteriorClip D (exteriorData P B ξ b c)) a s :=
  shellIncrement_eq_of_collar D L hL (boundaryOrder P B) a s
    (fun _ hi hd => (exteriorClip_eq _ hi hd).symm) (fun _ hi hd => (exteriorClip_eq _ hi hd).symm)

/-- On a realized regular exterior the flags are the exact baseline
splits, and their probabilities obey the volume-independent row envelope. -/
private theorem exteriorActivation_spec (bounds : HistoryBounds n j α β V) (hα : 0 < α) (hβ : 1 ≤ β)
    (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius) (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (huV : bounds.retainedBudget ≤ β*u₀) (b : E)
    (hb : ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val))
    (hm : exteriorBadMask P D r b = B) (a : Flag Pᶜ (n+4)) :
    let rate := chartRate bounds
    let cap := β*r^2/2
    let q := exteriorActivation β α V P B ξ r rate cap bounds.retainedBudget a b
    let w := shellFactor β α V P B ξ r a b
    let c := shellBaseline α P B rate cap bounds.retainedBudget a
    w*q+c = w ∧ c ≤ w ∧ q ≤ flagBound (rate/32) β (pathFlagBudget α j rate (r^2/2) u₀) j a.2.val := by
  intro rate cap q w c
  have hrate : 0 < rate := chartRate_pos bounds
  by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
  · obtain ⟨u,rfl⟩ := ha
    let X := fun d : Bool × Bool => exteriorClip D (exteriorData P B ξ b d)
    let hX := exteriorData_regular hr b hb hm hpin
    let R := exteriorChart bounds hα hr hrbound D (false,false) X hX
    have hX' (d : Bool × Bool) : exteriorGroup R d = X d :=
      exteriorGroup_exteriorChart bounds hα hr hrbound D _ X hX d
    have htherm (d : Bool × Bool) (i : NoiseIndex n j) (_ : i ∉ D) :
        β*potential (exteriorGroup R d i) ≤ cap := by
      rw [hX']
      exact potential_le_cap bounds.coupling_pos.le hr (radius_le_pi bounds hrbound) (hX d i)
    let L := regionalLogPartition β α V D (Measure.pi (fun _ : D => smallHaar r))
    have hL (x y : NoiseConfig n j) (h : ∀ i ∈ collar n j D, i ∉ D → x i = y i) : L x = L y := by
      simp only [L,regionalLogPartition,interactingWeight_eq_of_collar β α V D x y h]
    let e := boundaryOrder P B
    let T := thermalShellBound α j rate cap bounds.retainedBudget u.2.val
    let x := exteriorFields D b
    let J (y : NoiseConfig n j) := shellIncrement L e (pinExterior P ξ) y u.1 u.2.val
    let K (d : Bool × Bool) := shellIncrement L e (exteriorGroup R (false,false)) (exteriorGroup R d) u.1 u.2.val
    let q' := shellActivation L e (exteriorGroup R (false,false)) u.1 u.2.val T
      (exteriorGroup R (false,true), exteriorGroup R (true,false))
    let q₀ := shellActivation L e (pinExterior P ξ) u.1 u.2.val T x
    have hK (d : Bool × Bool) : K d = J (exteriorData P B ξ b d) := by
      dsimp only [K,J]
      rw [hX' (false,false),hX' d]
      exact (shellIncrement_clip (ξ := ξ) b d u.1 u.2.val L hL).symm
    have hq' : q' = q₀ := by
      unfold q' q₀ shellActivation
      change 1-Real.exp (-(K (false,true)+K (true,false)+2*T)) = 1-Real.exp (-(J x.1+J x.2+2*T))
      rw [hK,hK]
      rfl
    have h : q' ∈ Set.Icc 0 1 ∧ q' ≤ 4*T ∧
        Real.exp (K (false,true)+K (true,false))*q'+Real.exp (-(2*T)) = Real.exp (K (false,true)+K (true,false)) :=
      thermal_shellActivation_spec R (false,false) (false,true) (true,false) e u.1 u.2.val (P := cap) le_rfl htherm
    have hscale : cap ≤ β*(r^2/2) := le_of_eq (by dsimp [cap]; ring)
    have hf : q' ≤ flagBound (rate/32) β (pathFlagBudget α j rate (r^2/2) u₀) j u.2.val :=
      thermal_shellActivation_le_flagBound R (false,false) (false,true) (true,false) e u.1 u.2.val
        (P := cap) (P₀ := r^2/2) (u₀ := u₀) hβ le_rfl (by positivity) hu₀ hscale huV htherm
    rw [hq',hK,hK] at h
    rw [hq'] at hf
    change q₀ ∈ Set.Icc 0 1 ∧ q₀ ≤ 4*T ∧
      Real.exp (J x.1+J x.2)*q₀+Real.exp (-(2*T)) = Real.exp (J x.1+J x.2) at h
    have hq : rawShellActivation β α V P B ξ r rate cap bounds.retainedBudget
        (shellFlagEmbedding P B u) b ∈ Set.Icc 0 1 := by
      simpa only [rawShellActivation,extendShell_apply] using h.1
    have hqr := exteriorActivation_eq_raw β α V P B ξ r rate cap bounds.retainedBudget _ b hq
    dsimp only [q,w,c]
    rw [hqr]
    simp only [rawShellActivation,shellFactor,shellBaseline,extendShell_apply]
    refine ⟨h.2.2, ?_, hf⟩
    have hp : 0 ≤ Real.exp (J x.1+J x.2)*q₀ := mul_nonneg (Real.exp_nonneg _) h.1.1
    exact (le_add_of_nonneg_left hp).trans_eq h.2.2
  · dsimp only [q,w,c]
    simp only [shellFactor,shellBaseline,exteriorActivation,rawShellActivation,
      extendShell_of_notMem_range _ _ _ _ _ ha, min_eq_right zero_le_one,max_self,mul_zero,zero_add,le_refl,true_and]
    exact flagBound_nonneg (by positivity : 0 < rate/32)
      (pathFlagBudget_nonneg j hα.le hrate (by positivity) hu₀) j a.2.val

end RegularBounds

section Marks

variable (β α : ℝ) (V : Field n) (P B : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (r : ℝ)
local notation "D" => goodInterior P B
local notation "E" => Exterior D

private def capMean (F : NoiseConfig n j → ℝ) (x : NoiseConfig n j) : ℝ :=
  ∫ u, F (Function.updateFinset x D u) ∂regionLaw n j β α (smallHaar r) V D x

private theorem abs_capMean_le (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F : NoiseConfig n j → ℝ) {A : ℝ} (hA : ∀ x, |F x| ≤ A) (x : NoiseConfig n j) :
    |capMean β α V P B r F x| ≤ A := by
  let _ := smallHaar_probability hr hrπ
  let μ := regionLaw n j β α (smallHaar r) V D x
  let _ : IsProbabilityMeasure μ := regionLaw_probability n j β α _ V D x
  simpa only [capMean,Real.norm_eq_abs,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (C := A) (f := fun u => F (Function.updateFinset x D u))
      (ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs] using hA (Function.updateFinset x D u))))

/-- Shells of the difference of the two normalized interior means.
Their values use the actual exterior configurations. -/
def exteriorMeanShell (l : Link 4 n) (F : NoiseConfig n j → ℝ) (s : ℕ) (b : E) : ℝ :=
  let x := exteriorFields D b
  pairedMeanShell (freeExterior P B) l (capMean β α V P B r F) (pinExterior P ξ) x.1 x.2 s

theorem measurable_exteriorMeanShell (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (l : Link 4 n) (F : NoiseConfig n j → ℝ) (hF : Measurable F) (s : ℕ) :
    Measurable (exteriorMeanShell β α V P B ξ r l F s) := by
  let _ := smallHaar_probability hr hrπ
  exact (measurable_pairedMeanShell _ _ _ _
    (measurable_regionLaw_updateMean β α V D (smallHaar r) F hF) s).comp
    (continuous_exteriorFields D).measurable

private theorem abs_exteriorMeanShell_le_global (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (l : Link 4 n) (F : NoiseConfig n j → ℝ) {A : ℝ} (hA : ∀ x, |F x| ≤ A) (s : ℕ) (b : E) :
    |exteriorMeanShell β α V P B ξ r l F s b| ≤ 4*A := by
  let x := exteriorFields D b
  let f := maskedMean (freeExterior P B) l (capMean β α V P B r F) (pinExterior P ξ)
  have hb (y : NoiseConfig n j) (t : ℕ) : |f y t| ≤ A :=
    abs_capMean_le β α V P B r hr hrπ F hA _
  cases s with
  | zero =>
    change |f x.1 4 - f x.2 4| ≤ _
    exact (abs_sub _ _).trans (by linarith only [hb x.1 4,hb x.2 4,(abs_nonneg _).trans (hA 1)])
  | succ s =>
    change |(f x.1 (4+s+1)-f x.1 (4+s)) - (f x.2 (4+s+1)-f x.2 (4+s))| ≤ _
    apply (abs_sub _ _).trans
    linarith only [(abs_sub (f x.1 (4+s+1)) (f x.1 (4+s))).trans
      (add_le_add (hb x.1 (4+s+1)) (hb x.1 (4+s))), (abs_sub (f x.2 (4+s+1)) (f x.2 (4+s))).trans
      (add_le_add (hb x.2 (4+s+1)) (hb x.2 (4+s)))]

private def markSignSupport (l : Link 4 n) (s : ℕ) : Finset (Option (shortGraph B).ConnectedComponent) :=
  signSupport P B (exteriorBall (freeExterior P B) l (4+s))

private theorem exteriorMeanShell_depends (l : Link 4 n) (F : NoiseConfig n j → ℝ) (s : ℕ) (b : E) :
    DependsOn (fun σ => exteriorMeanShell β α V P B ξ r l F s (orient (exteriorComponent P B) σ b))
      (markSignSupport P B l s : Set (Option (shortGraph B).ConnectedComponent)) := by
  intro σ τ hστ
  have h (i) (hi : i ∈ exteriorBall (freeExterior P B) l (4+s)) :=
    exteriorFields_orient_eqOn P B _ (fun _ h => (mem_exteriorBall.mp h).1) b hστ i hi
  exact pairedMeanShell_congr _ _ _ _ _ _ _ _ s
    (fun i hi => congrArg Prod.fst (h i hi)) (fun i hi => congrArg Prod.snd (h i hi))

private theorem exteriorMeanShell_odd (l : Link 4 n) (F : NoiseConfig n j → ℝ) (s : ℕ) (b : E)
    (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    exteriorMeanShell β α V P B ξ r l F s (orient (exteriorComponent P B) (fun i => !(σ i)) b) =
      -exteriorMeanShell β α V P B ξ r l F s (orient (exteriorComponent P B) σ b) := by
  unfold exteriorMeanShell
  rw [exteriorFields_orient_complement]
  exact pairedMeanShell_swap _ _ _ _ _ _ s

private theorem patched_freeExterior_pair (b : E)
    (hb : ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val)) (i : NoiseIndex n j) :
    let x := exteriorFields D b
    (patchedExterior (freeExterior P B) (pinExterior P ξ) x.1 i,
      patchedExterior (freeExterior P B) (pinExterior P ξ) x.2 i) = (x.1 i,x.2 i) := by
  dsimp only
  by_cases hi : i ∈ freeExterior P B
  · simp only [patchedExterior_apply, hi, ite_true]
  simp only [patchedExterior_apply, hi, ite_false, pinExterior]
  by_cases hp : i ∈ P
  · have hd := fun hd => Finset.disjoint_left.mp (goodInterior_disjoint_pins P B) hd hp
    simp only [hp, ite_true]
    exact (exteriorFields_at D b i hd |>.trans (hb ⟨i,hd⟩ hp)).symm
  · have hd : i ∈ D := by
      by_contra h
      exact hi (mem_freeExterior.mpr ⟨hp,h⟩)
    simpa only [patchedExterior_apply,hp,ite_false,Pi.one_apply] using
      (exteriorFields_at_inside D b i hd).symm

theorem sum_exteriorMeanShell (l : Link 4 n) (F : NoiseConfig n j → ℝ) (b : E)
    (hb : ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val)) :
    (∑ s ∈ range (n+4), exteriorMeanShell β α V P B ξ r l F s b) =
      exteriorMeanDifference β α V D r F b := by
  let x := exteriorFields D b
  have hx : patchedExterior (freeExterior P B) (pinExterior P ξ) x.1 = x.1 :=
    funext (fun i => congrArg Prod.fst (patched_freeExterior_pair P B ξ b hb i))
  have hy : patchedExterior (freeExterior P B) (pinExterior P ξ) x.2 = x.2 :=
    funext (fun i => congrArg Prod.snd (patched_freeExterior_pair P B ξ b hb i))
  have hbnd (i) (_ : i ∈ freeExterior P B) : dist l (origin n j i) ≤ ((4+(n+3) : ℕ) : ℝ) :=
    (link_dist_le_side l (origin n j i)).trans (by exact_mod_cast (Nat.le_add_left (n+3) 4))
  have h := pairedMean_eq_sum_shell (freeExterior P B) l (capMean β α V P B r F) (pinExterior P ξ)
    x.1 x.2 (n+3) hbnd
  rw [hx,hy] at h
  exact h

end Marks

/-- An envelope for a conditional mean shell, in units of the mark's
supremum. The shell with index `s` has outer radius `4+s`. -/
def meanShellBound (α : ℝ) (j : ℕ) (rate cap uV : ℝ) (s : ℕ) : ℝ :=
  let η := rate/32
  if s = 0 then 2 else 2*boundaryBudget α cap uV*Real.exp (rate/2+η)*volumeFactor (η/8) j *
    Real.exp (-(7*η/8)*((4+s:ℕ):ℝ))

theorem meanShellBound_nonneg (α : ℝ) (j : ℕ) {rate cap uV : ℝ}
    (hα : 0 ≤ α) (hrate : 0 < rate) (hcap : 0 ≤ cap) (huV : 0 ≤ uV) (s : ℕ) :
    0 ≤ meanShellBound α j rate cap uV s := by
  dsimp only [meanShellBound,boundaryBudget,WilsonHistoryLocalConfinement.upperCostFactor]
  have hvol := volumeFactor_nonneg (by positivity : 0 < rate/32/8) j
  split_ifs <;> positivity

theorem abs_exteriorMeanShell_le (β α : ℝ) (V : Field n) (P B : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) {r : ℝ} (bounds : HistoryBounds n j α β V) (hα : 0 < α)
    (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius) (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (b : Exterior (goodInterior P B))
    (hb : ∀ i : {i // i ∉ goodInterior P B}, i.val ∈ P → b i = (ξ i.val, ξ i.val))
    (hm : exteriorBadMask P (goodInterior P B) r b = B)
    (l : Link 4 n) (F : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    {A : ℝ} (hA : ∀ x, |F x| ≤ A) (s : ℕ) :
    |exteriorMeanShell β α V P B ξ r l F s b| ≤
      A*meanShellBound α j (chartRate bounds) (β*r^2/2) bounds.retainedBudget s := by
  let U := goodInterior P B
  let X := fun d : Bool × Bool => exteriorClip U (exteriorData P B ξ b d)
  let hX := exteriorData_regular hr b hb hm hpin
  let R := exteriorChart bounds hα hr hrbound U (false,false) X hX
  have he (d : Bool × Bool) : exteriorGroup R d = X d :=
    exteriorGroup_exteriorChart bounds hα hr hrbound U _ X hX d
  have hmatch (d : Bool × Bool) (i : NoiseIndex n j) (hi : i ∈ collar n j U) (hd : i ∉ U) :
      exteriorData P B ξ b d i = exteriorGroup R d i := by
    rw [he]
    exact (exteriorClip_eq _ hi hd).symm
  have htherm (d : Bool × Bool) (i : NoiseIndex n j) (_ : i ∉ U) :
      β*potential (exteriorGroup R d i) ≤ β*r^2/2 := by
    rw [he]
    exact potential_le_cap bounds.coupling_pos.le hr (radius_le_pi bounds hrbound) (hX d i)
  have h := abs_regional_pairedMeanShell_le R (false,false) (false,true) (true,false) (freeExterior P B) l s
    (exteriorData P B ξ b) hmatch (P := β*r^2/2) le_rfl htherm F hF
    (fun x => F.continuous.comp ((WilsonPinnedIntegral.continuous_updateFinset x U).comp R.groupField.continuous)) hA
  change |exteriorMeanShell β α V P B ξ r l F s b| ≤ _ at h
  refine h.trans_eq ?_
  unfold meanShellBound
  change (if s = 0 then 2*A else 2*A*boundaryBudget α (β*r^2/2) bounds.retainedBudget *
    Real.exp (chartRate bounds/2+chartRate bounds/32)*volumeFactor (chartRate bounds/32/8) j *
    Real.exp (-(7*(chartRate bounds/32)/8)*((4+s:ℕ):ℝ))) = _
  split_ifs <;> ring

section SectorIntegral

variable {β α : ℝ} {V : Field n} {P B : Finset (NoiseIndex n j)} {ξ : NoiseConfig n j} {r : ℝ}
local notation "D" => goodInterior P B
local notation "E" => Exterior D

private def signConnection (P B : Finset (NoiseIndex n j)) (l k : Link 4 n) (s t : ℕ) :
    Set (Exterior (goodInterior P B) × (Flag Pᶜ (n+4) → Bool)) :=
  {z | connects (shellSignSupport P B) z.2 (markSignSupport P B l s) (markSignSupport P B k t)}

private theorem measurableSet_signConnection (l k : Link 4 n) (s t : ℕ) :
    MeasurableSet (signConnection P B l k s t) :=
  (Set.toFinite {z | connects (shellSignSupport P B) z
    (markSignSupport P B l s) (markSignSupport P B k t)}).measurableSet.preimage measurable_snd

set_option maxHeartbeats 3500000 in
/-- Switching the actual normalized exterior integral. The right side
keeps the exterior law as a sector of the original pair. -/
private theorem abs_integral_exteriorMeanShell_mul_le (bounds : HistoryBounds n j α β V)
    (hα : 0 < α) (hβ : 1 ≤ β) (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r) {u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    (huV : bounds.retainedBudget ≤ β*u₀)
    (l k : Link 4 n) (F G : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, dist k (origin n j i) ≤ 4 → x i = y i) → G x = G y)
    {A A' : ℝ} (hA : ∀ x, |F x| ≤ A) (hA' : ∀ x, |G x| ≤ A') (s t : ℕ) :
    let rate := chartRate bounds
    let cap := β*r^2/2
    let p := exteriorActivation β α V P B ξ r rate cap bounds.retainedBudget
    let μ := exteriorLaw β α V P B D ξ r
    let U := meanShellBound α j rate cap bounds.retainedBudget
    |∫ b, exteriorMeanShell β α V P B ξ r l F s b * exteriorMeanShell β α V P B ξ r k G t b ∂μ| ≤
      ((A*U s)*(A'*U t))*∫ b, activationEventWeight p (signConnection P B l k s t) b ∂μ := by
  intro rate cap p μ U
  let Fₛ := exteriorMeanShell β α V P B ξ r l F s
  let Gₜ := exteriorMeanShell β α V P B ξ r k G t
  let connectionMass := activationEventWeight p (signConnection P B l k s t)
  let ν := (exteriorReference P D ξ).restrict {b | exteriorBadMask P D r b = B}
  let _ : IsProbabilityMeasure (exteriorReference P D ξ) := by unfold exteriorReference; infer_instance
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let v := referenceWeight β α V P B ξ r
  let w := shellFactor β α V P B ξ r
  let c := shellBaseline α P B rate cap bounds.retainedBudget
  let o := orient (X := SU2) (exteriorComponent P B)
  have hrπ := radius_le_pi bounds hrbound
  have ho σ : MeasurePreserving (o σ) ν ν := measurePreserving_orient_mask P B ξ hrπ σ
  have hν : ∀ᵐ b ∂ν, exteriorBadMask P D r b = B ∧
      ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val) := by
    filter_upwards [ae_restrict_mem (measurableSet_exteriorMask P B D hrπ),
      (ae_exterior_pins P D ξ).filter_mono (ae_mono Measure.restrict_le_self)] with b hb hp
    exact ⟨hb,hp⟩
  have hνo : ∀ᵐ b ∂ν, ∀ σ, exteriorBadMask P D r (o σ b) = B ∧
      ∀ i : {i // i ∉ D}, i.val ∈ P → (o σ b) i = (ξ i.val, ξ i.val) :=
    ae_all_iff.mpr (fun σ => (ho σ).quasiMeasurePreserving.ae hν)
  have hv : ∀ᵐ b ∂ν, 0 ≤ v b ∧ ∀ σ, v (o σ b) = v b := by
    have he : ∀ᵐ b ∂ν, ∀ σ, v (o σ b) = v b := ae_all_iff.mpr (fun σ =>
      (referenceWeight_orient β α V P B ξ r σ).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [he] with b hb
    exact ⟨Real.exp_nonneg _,hb⟩
  have hc a : 0 ≤ c a := by
    by_cases ha : a ∈ Set.range (shellFlagEmbedding P B)
    · obtain ⟨u,rfl⟩ := ha
      simp only [c,shellBaseline,extendShell_apply]
      exact Real.exp_nonneg _
    · simp only [c,shellBaseline,extendShell_of_notMem_range _ _ _ _ _ ha,zero_le_one]
  have hsplit : ∀ᵐ b ∂ν, ∀ a, w a b * p a b + c a = w a b := by
    filter_upwards [hν] with b hb a
    exact (exteriorActivation_spec bounds hα hβ hr hrbound hpin hu₀ huV b hb.2 hb.1 a).1
  have hwb : ∀ᵐ b ∂ν, ∀ a σ, c a ≤ w a (o σ b) := by
    filter_upwards [hνo] with b hb a σ
    exact (exteriorActivation_spec bounds hα hβ hr hrbound hpin hu₀ huV _ (hb σ).2 (hb σ).1 a).2.1
  have hFbound (b : E) (hb : exteriorBadMask P D r b = B ∧
      ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val)) : |Fₛ b| ≤ A*U s :=
    abs_exteriorMeanShell_le β α V P B ξ bounds hα hr hrbound hpin b hb.2 hb.1 l F hF hA s
  have hGbound (b : E) (hb : exteriorBadMask P D r b = B ∧
      ∀ i : {i // i ∉ D}, i.val ∈ P → b i = (ξ i.val, ξ i.val)) : |Gₜ b| ≤ A'*U t :=
    abs_exteriorMeanShell_le β α V P B ξ bounds hα hr hrbound hpin b hb.2 hb.1 k G hG hA' t
  have hmark : ∀ᵐ b ∂ν, ∀ σ, |Fₛ (o σ b)| ≤ A*U s ∧ |Gₜ (o σ b)| ≤ A'*U t := by
    filter_upwards [hνo] with b hb σ
    exact ⟨hFbound _ (hb σ),hGbound _ (hb σ)⟩
  have hAs : 0 ≤ A*U s := by
    have hA₀ := (abs_nonneg (F 1)).trans (hA 1)
    have hβ₀ := bounds.coupling_pos.le
    exact mul_nonneg hA₀ (meanShellBound_nonneg α j hα.le (chartRate_pos bounds)
      (by dsimp [cap]; positivity) bounds.retainedBudget_nonneg s)
  have hmF : Measurable Fₛ := measurable_exteriorMeanShell β α V P B ξ r hr hrπ l F F.continuous.measurable s
  have hmG : Measurable Gₜ := measurable_exteriorMeanShell β α V P B ξ r hr hrπ k G G.continuous.measurable t
  have hp a : Measurable (p a) := measurable_exteriorActivation β α V P B ξ r hr hrπ _ _ _ a
  have hmMass : Measurable connectionMass := measurable_activationEventWeight p hp (measurableSet_signConnection l k s t)
  have hMass (b : E) : ‖connectionMass b‖ ≤ 1 := by
    have h a := exteriorActivation_mem_Icc β α V P B ξ r rate cap bounds.retainedBudget a b
    have he := activationEventWeight_mem_Icc p (signConnection P B l k s t) b
      (fun a => (h a).1) (fun a => (h a).2)
    simpa only [connectionMass,Real.norm_eq_abs,abs_of_nonneg he.1] using he.2
  have hFg (b : E) : ‖Fₛ b * Gₜ b‖ ≤ (4*A)*(4*A') := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (abs_exteriorMeanShell_le_global β α V P B ξ r hr hrπ l F hA s b)
      (abs_exteriorMeanShell_le_global β α V P B ξ r hr hrπ k G hA' t b)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_exteriorMeanShell_le_global β α V P B ξ r hr hrπ l F hA s b))
  have hi : Integrable (fun b => v b * ∏ a, w a b) ν :=
    (integrable_continuous_fun (exteriorReference P D ξ) ((continuous_referenceWeight β α V P B ξ r).mul
      (continuous_finsetProd _ (fun a _ => continuous_shellFactor β α V P B ξ r hr hrπ a)))).integrableOn
  have h := abs_integral_mul_le_connected ν o ho v Fₛ Gₜ w p c (shellSignSupport P B)
    (markSignSupport P B l s) (markSignSupport P B k t) hAs hc hv hwb hsplit
    (ae_of_all _ (fun b a => shellFactor_depends β α V P B ξ r a b)) (shellFactor_even β α V P B ξ r)
    (ae_of_all _ (exteriorMeanShell_depends β α V P B ξ r l F s))
    (ae_of_all _ (exteriorMeanShell_depends β α V P B ξ r k G t))
    (exteriorMeanShell_odd β α V P B ξ r l F s) hmark
    (hi.mul_bdd (hmF.mul hmG).aestronglyMeasurable (ae_of_all _ hFg))
    (hi.mul_bdd hmMass.aestronglyMeasurable (ae_of_all ν hMass))
  change |∫ b, (v b * ∏ a, w a b) * (Fₛ b * Gₜ b) ∂ν| ≤ ((A*U s)*(A'*U t)) *
    ∫ b, (v b * ∏ a, w a b) * connectionMass b ∂ν at h
  have he : (fun b => v b * ∏ a, w a b) =ᵐ[ν] exteriorWeight β α V D r := by
    filter_upwards [hν] with b hb
    exact (exteriorWeight_eq_shellProduct β α V P B ξ r b hb.2).symm
  rw [integral_congr_ae (he.fun_mul (ae_eq_refl (fun b => Fₛ b*Gₜ b))),
    integral_congr_ae (he.fun_mul (ae_eq_refl connectionMass))] at h
  have hFμ := integral_exteriorLaw β α V P B D (goodInterior_disjoint_pins P B)
    (goodInterior_disjoint_bad P B) ξ hr hrπ _ (hmF.mul hmG) hFg
  have hPμ := integral_exteriorLaw β α V P B D (goodInterior_disjoint_pins P B)
    (goodInterior_disjoint_bad P B) ξ hr hrπ _ hmMass hMass
  dsimp only [Pi.mul_apply] at hFμ hPμ
  change |∫ b, Fₛ b * Gₜ b ∂exteriorLaw β α V P B D ξ r| ≤
    ((A*U s)*(A'*U t))*∫ b, connectionMass b ∂exteriorLaw β α V P B D ξ r
  rw [hFμ,hPμ,abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (mul_left_comm _ _ _)

end SectorIntegral

section OriginalPair

variable (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
local notation "I" => (Pᶜ : Finset (NoiseIndex n j))
local notation "Ω" => ((I → SU2) × (I → SU2))

private def filledPair : Ω → NoiseConfig n j × NoiseConfig n j :=
  fun x => (Function.updateFinset ξ I x.1, Function.updateFinset ξ I x.2)

private theorem measurable_filledPair : Measurable (filledPair P ξ) := by
  have h := (WilsonPinnedIntegral.continuous_updateFinset ξ I).measurable
  exact h.prodMap h

private theorem integral_fill_regionLaw (β α : ℝ) (V : Field n) (F : NoiseConfig n j → ℝ)
    (hF : Measurable F) :
    (∫ u, F (Function.updateFinset ξ I u) ∂regionLaw n j β α volume V I ξ) =
      ∫ x, F x ∂pinnedLaw n j β α V P ξ := by
  let f := F ∘ Function.updateFinset ξ I
  let g (x : NoiseConfig n j) := f (fun i : I => x i.val)
  have hf : Measurable f := hF.comp (WilsonPinnedIntegral.continuous_updateFinset ξ I).measurable
  have hg : Measurable g := hf.comp (Measurable.of_eval (fun i => measurable_pi_apply i.val))
  change (∫ u, f u ∂regionLaw n j β α volume V I ξ) = _
  rw [WilsonCollarNormalization.integral_regionLaw_eq_pinnedLaw n j β α V I ξ f hf, compl_compl]
  change (∫ x, g x ∂pinnedLaw n j β α V P ξ) = _
  rw [WilsonHistoryCollarConcentration.integral_pinnedLaw n j β α V P ξ g hg,
    WilsonHistoryCollarConcentration.integral_pinnedLaw n j β α V P ξ F hF]
  have he (u : {i : NoiseIndex n j // i ∉ P} → SU2) :
      Function.updateFinset ξ I (fun i : I => WilsonPinnedIntegral.fill P ξ u i.val) =
        WilsonPinnedIntegral.fill P ξ u := by
    funext i
    by_cases hi : i ∈ P
    · simp only [Function.updateFinset, notMem_compl.mpr hi, dite_false, WilsonPinnedIntegral.fill, hi, dite_true]
    · simp only [Function.updateFinset, mem_compl.mpr hi, dite_true]
  simp only [g,f,Function.comp_apply,he]

private theorem measurePreserving_filledPair (β α : ℝ) (V : Field n) :
    let μ := regionLaw n j β α volume V I ξ
    let ν := pinnedLaw n j β α V P ξ
    MeasurePreserving (filledPair P ξ) (μ.prod μ) (ν.prod ν) := by
  intro μ ν
  let f := Function.updateFinset ξ I
  have hf : Measurable f := (WilsonPinnedIntegral.continuous_updateFinset ξ I).measurable
  let _ : IsProbabilityMeasure μ := regionLaw_probability n j β α _ V I ξ
  let _ : IsProbabilityMeasure ν := WilsonHistoryCollarConcentration.pinnedLaw_probability n j β α V P ξ
  have hm : Measure.map f μ = ν := by
    apply Measure.ext
    intro S hS
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (μ.map f).real S = ν.real S
    rw [← integral_indicator_one hS, ← integral_indicator_one hS]
    have hI : Measurable (S.indicator (1 : NoiseConfig n j → ℝ)) := measurable_const.indicator hS
    rw [integral_map hf.aemeasurable hI.aestronglyMeasurable]
    exact integral_fill_regionLaw P ξ β α V (S.indicator 1) hI
  refine ⟨measurable_filledPair P ξ, ?_⟩
  change Measure.map (Prod.map f f) (μ.prod μ) = ν.prod ν
  rw [← Measure.map_prod_map μ μ hf hf,hm]

private theorem measurable_badMask_filledPair {r : ℝ} (hrπ : r ≤ Real.pi) :
    Measurable (fun x : Ω => badMask P r (filledPair P ξ x)) := by
  apply measurable_to_countable'
  intro B
  exact (measurableSet_badMask hrπ).preimage (measurable_filledPair P ξ)

private theorem mem_badMask_filledPair_iff (r : ℝ) (x : Ω) (i : I) :
    i.val ∈ badMask P r (filledPair P ξ x) ↔ i ∈ failedUnion I r x := by
  have hi := mem_compl.mp i.property
  simp only [mem_badMask,hi,not_false_eq_true,true_and,filledPair,Function.updateFinset,
    dite_eq_left i.property,failedUnion,mem_union,mem_failedRoots]

private theorem exteriorProjection_pins (B : Finset (NoiseIndex n j)) (x : Ω) :
    ∀ i : {i // i ∉ goodInterior P B}, i.val ∈ P →
      exteriorProjection (goodInterior P B) (filledPair P ξ x) i = (ξ i.val,ξ i.val) := by
  intro i hi
  simp only [exteriorProjection,filledPair,Function.updateFinset,dite_eq_right (notMem_compl.mpr hi)]

private theorem exteriorBadMask_project {r : ℝ} (B : Finset (NoiseIndex n j)) (x : Ω)
    (hx : badMask P r (filledPair P ξ x) = B) :
    let T := goodInterior P B
    exteriorBadMask P T r (exteriorProjection T (filledPair P ξ x)) = B := by
  intro T
  ext i
  by_cases hi : i ∈ T
  · have hB : i ∉ B := fun hb => Finset.disjoint_left.mp (goodInterior_disjoint_bad P B) hi hb
    simp only [exteriorBadMask,mem_badMask,mem_union,hi,or_true,not_true_eq_false,false_and,hB]
  · have he := exteriorFields_at T (exteriorProjection T (filledPair P ξ x)) i hi
    change ((exteriorFields T (exteriorProjection T (filledPair P ξ x))).1 i,
      (exteriorFields T (exteriorProjection T (filledPair P ξ x))).2 i) =
      ((filledPair P ξ x).1 i,(filledPair P ξ x).2 i) at he
    rw [← hx]
    simp only [exteriorBadMask,mem_badMask,mem_union,hi,or_false]
    have hf : (exteriorFields T (exteriorProjection T (filledPair P ξ x))).1 i = (filledPair P ξ x).1 i := congrArg Prod.fst he
    have hg : (exteriorFields T (exteriorProjection T (filledPair P ξ x))).2 i = (filledPair P ξ x).2 i := congrArg Prod.snd he
    rw [hf,hg]

private theorem signConnection_subset_connectionEvent (M : Finset (NoiseIndex n j))
    (r : ℝ) (l k : Link 4 n) (s t : ℕ) (x : Ω) (a : Flag I (n+4) → Bool)
    (hM : badMask P r (filledPair P ξ x) = M)
    (h : (exteriorProjection (goodInterior P M) (filledPair P ξ x),a) ∈ signConnection P M l k s t) :
    (x,a) ∈ connectionEvent I r l k ((4+s:ℕ):ℝ) ((4+t:ℕ):ℝ) := by
  let C := Option (shortGraph M).ConnectedComponent
  let component (i : I) : C := if hi : i.val ∈ M then some ((shortGraph M).connectedComponentMk ⟨i.val,hi⟩) else none
  have hMfree (i : M) : i.val ∉ P := by
    have hi : i.val ∈ badMask P r (filledPair P ξ x) := by rw [hM]; exact i.property
    exact (mem_badMask.mp hi).1
  let f : shortGraph M →g shortGraph I := ⟨fun i => ⟨i.val,mem_compl.mpr (hMfree i)⟩,
    fun h => ⟨fun he => h.1 (Subtype.ext (congrArg (fun v : I => v.val) he)),h.2⟩⟩
  have hf (i : M) : f i ∈ failedUnion I r x :=
    (mem_badMask_filledPair_iff P ξ r x (f i)).mp (by rw [hM]; exact i.property)
  have hco (i : M) : component (f i) = some ((shortGraph M).connectedComponentMk i) := by
    simp only [component, show (f i).val ∈ M from i.property, dite_true]
    rfl
  have hshort (i : I) (hi : i ∈ failedUnion I r x) (k : I) (hk : k ∈ failedUnion I r x)
      (hic : component i = component k) : ∃ p : (shortGraph I).Walk i k, ∀ z ∈ p.support, z ∈ failedUnion I r x := by
    let i' : M := ⟨i.val, by rw [← hM]; exact (mem_badMask_filledPair_iff P ξ r x i).mpr hi⟩
    let k' : M := ⟨k.val, by rw [← hM]; exact (mem_badMask_filledPair_iff P ξ r x k).mpr hk⟩
    have he : (shortGraph M).connectedComponentMk i' = (shortGraph M).connectedComponentMk k' := by
      have hi' : i.val ∈ M := i'.property
      have hk' : k.val ∈ M := k'.property
      dsimp only [component] at hic
      rw [dite_eq_left hi',dite_eq_left hk'] at hic
      exact Option.some.inj hic
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp he
    refine ⟨p.map f, ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨q,_,rfl⟩ := hv
    exact hf q
  have hwitness (m : Link 4 n) (q : ℕ) (c : C)
      (hc : c ∈ signSupport P M (exteriorBall (freeExterior P M) m q)) :
      ∃ i ∈ rootBall I m ((q:ℝ)+4), i ∈ failedUnion I r x ∧ component i = c := by
    obtain ⟨b,hb,rfl⟩ := signSupport_witness P M m q hc
    exact ⟨f b,(mem_rootBall I _ _ _).mpr hb,hf b,hco b⟩
  exact activeWalkConnection_of_sign_connection (shortGraph I) (flagSupport I) (failedUnion I r) (x,a)
    component (shellSignSupport P M) (markSignSupport P M l s) (markSignSupport P M k t)
    (rootBall I l (((4+s:ℕ):ℝ)+4)) (rootBall I k (((4+t:ℕ):ℝ)+4))
    hshort (hwitness l (4+s)) (hwitness k (4+t))
    (fun b _ => hwitness (origin n j b.1.val) b.2.val) h

end OriginalPair

section OriginalActivation

variable (β α : ℝ) (V : Field n) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (r : ℝ)
local notation "I" => (Pᶜ : Finset (NoiseIndex n j))
local notation "Ω" => ((I → SU2) × (I → SU2))
local notation "W" => Flag I (n+4)

/-- Assign the exact shell probabilities after observing the original
two-copy field. Every realized mask uses the same flag index. -/
def pairActivation (rate uV : ℝ) (a : W) (x : Ω) : ℝ :=
  let y := filledPair P ξ x
  let M := badMask P r y
  exteriorActivation β α V P M ξ r rate (β*r^2/2) uV a (exteriorProjection (goodInterior P M) y)

theorem measurable_pairActivation (hr : 0 < r) (hrπ : r ≤ Real.pi) (rate uV : ℝ) (a : W) :
    Measurable (pairActivation β α V P ξ r rate uV a) := by
  let S (M : Finset (NoiseIndex n j)) := {x : Ω | badMask P r (filledPair P ξ x) = M}
  let g (M : Finset (NoiseIndex n j)) (x : Ω) := exteriorActivation β α V P M ξ r rate (β*r^2/2) uV a
    (exteriorProjection (goodInterior P M) (filledPair P ξ x))
  have hS (M) : MeasurableSet (S M) :=
    (measurableSet_badMask hrπ).preimage (measurable_filledPair P ξ)
  have h (x : Ω) : pairActivation β α V P ξ r rate uV a x = ∑ M, (S M).indicator (g M) x := by
    let M := badMask P r (filledPair P ξ x)
    have ho (N) (_ : N ∈ univ) (hN : N ≠ M) : (S N).indicator (g N) x = 0 :=
      Set.indicator_of_notMem (show x ∉ S N from fun h => hN (Eq.symm h)) _
    rw [sum_eq_single M ho (by simp)]
    rw [Set.indicator_of_mem (show x ∈ S M from rfl)]
    rfl
  simp_rw [show pairActivation β α V P ξ r rate uV a = _ from funext h]
  apply Finset.measurable_sum
  intro M _
  exact ((measurable_exteriorActivation β α V P M ξ r hr hrπ rate _ uV a).comp
    ((measurable_exteriorProjection _).comp (measurable_filledPair P ξ))).indicator (hS M)

theorem pairActivation_mem_Icc (rate uV : ℝ) (a : W) (x : Ω) :
    pairActivation β α V P ξ r rate uV a x ∈ Set.Icc 0 1 :=
  exteriorActivation_mem_Icc β α V P _ ξ r rate (β*r^2/2) uV a _

theorem pairActivation_le_flagBound (bounds : HistoryBounds n j α β V) (hα : 0 < α) (hβ : 1 ≤ β)
    (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius) (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (huV : bounds.retainedBudget ≤ β*u₀) (a : W) (x : Ω) :
    let rate := chartRate bounds
    pairActivation β α V P ξ r rate bounds.retainedBudget a x ≤
      flagBound (rate/32) β (pathFlagBudget α j rate (r^2/2) u₀) j a.2.val := by
  intro rate
  let M := badMask P r (filledPair P ξ x)
  let b := exteriorProjection (goodInterior P M) (filledPair P ξ x)
  exact (exteriorActivation_spec bounds hα hβ hr hrbound hpin hu₀ huV b
    (exteriorProjection_pins P ξ M x) (exteriorBadMask_project P ξ M x rfl) a).2.2

private theorem measurableSet_connectionEvent {r : ℝ} (hrπ : r ≤ Real.pi)
    (l k : Link 4 n) (t u : ℝ) : MeasurableSet (connectionEvent (R := n+4) I r l k t u) := by
  apply measurableSet_activeWalkConnection
  exact measurableSet_combinedActivation_event (failedUnion I r) (measurable_failedUnion I hrπ)

/-- The sum of the sector connection masses is paid by one event under
the original Haar pair with its exact conditional labels. -/
private theorem sum_exteriorLaw_signConnection_le {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (rate uV : ℝ) (l k : Link 4 n) (s t : ℕ) :
    let μ := regionLaw n j β α volume V I ξ
    let p := pairActivation β α V P ξ r rate uV
    (∑ M : Finset (NoiseIndex n j), ∫ b,
      activationEventWeight (exteriorActivation β α V P M ξ r rate (β*r^2/2) uV) (signConnection P M l k s t) b
      ∂exteriorLaw β α V P M (goodInterior P M) ξ r) ≤
      (activationLaw (μ.prod μ) p).real (connectionEvent I r l k ((4+s:ℕ):ℝ) ((4+t:ℕ):ℝ)) := by
  intro μ p
  let _ : IsProbabilityMeasure μ := regionLaw_probability n j β α _ V I ξ
  let S (M : Finset (NoiseIndex n j)) := {x : Ω | badMask P r (filledPair P ξ x) = M}
  let T := connectionEvent (R := n+4) I r l k ((4+s:ℕ):ℝ) ((4+t:ℕ):ℝ)
  let J (M : Finset (NoiseIndex n j)) := activationEventWeight
    (exteriorActivation β α V P M ξ r rate (β*r^2/2) uV) (signConnection P M l k s t)
  let H := activationEventWeight p T
  let g (M : Finset (NoiseIndex n j)) (x : Ω) := J M (exteriorProjection (goodInterior P M) (filledPair P ξ x))
  have hS M : MeasurableSet (S M) := (measurableSet_badMask hrπ).preimage (measurable_filledPair P ξ)
  have hJ M : Measurable (J M) := measurable_activationEventWeight _
    (measurable_exteriorActivation β α V P M ξ r hr hrπ rate (β*r^2/2) uV) (measurableSet_signConnection l k s t)
  have hT : MeasurableSet T := measurableSet_connectionEvent P hrπ l k _ _
  have hp a : Measurable (p a) := measurable_pairActivation β α V P ξ r hr hrπ rate uV a
  have hp01 a x := pairActivation_mem_Icc β α V P ξ r rate uV a x
  have hH : Measurable H := measurable_activationEventWeight p hp hT
  have hiH : Integrable H (μ.prod μ) := (integrable_const (1:ℝ)).mono' hH.aestronglyMeasurable (ae_of_all _ (fun x => by
    have h := activationEventWeight_mem_Icc p T x (fun a => (hp01 a x).1) (fun a => (hp01 a x).2)
    simpa only [H,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2))
  have hig (M : Finset (NoiseIndex n j)) : Integrable (g M) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((hJ M).comp ((measurable_exteriorProjection _).comp (measurable_filledPair P ξ))).aestronglyMeasurable
    · refine ae_of_all _ (fun x => ?_)
      let b := exteriorProjection (goodInterior P M) (filledPair P ξ x)
      have h01 a := exteriorActivation_mem_Icc β α V P M ξ r rate (β*r^2/2) uV a b
      have h := activationEventWeight_mem_Icc _ (signConnection P M l k s t) b
        (fun a => (h01 a).1) (fun a => (h01 a).2)
      simpa only [g,J,b,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hEq (M : Finset (NoiseIndex n j)) :
      (∫ b, J M b ∂exteriorLaw β α V P M (goodInterior P M) ξ r) = ∫ x in S M, g M x ∂μ.prod μ := by
    let m := pinnedLaw n j β α V P ξ
    let Y := goodInterior P M
    have hm : Measure.map (filledPair P ξ) (μ.prod μ) = m.prod m :=
      (measurePreserving_filledPair P ξ β α V).map_eq
    have he := measurable_exteriorProjection Y
    have hfill := measurable_filledPair P ξ
    change (∫ b, J M b ∂((m.prod m).restrict {x | badMask P r x = M}).map (exteriorProjection Y)) = _
    rw [← hm, Measure.restrict_map hfill (measurableSet_badMask hrπ), Measure.map_map he hfill]
    rw [integral_map (he.comp hfill).aemeasurable (hJ M).aestronglyMeasurable]
    rfl
  have hle (M : Finset (NoiseIndex n j)) : (∫ x in S M, g M x ∂μ.prod μ) ≤ ∫ x in S M, H x ∂μ.prod μ := by
    apply integral_mono_ae (hig M).integrableOn hiH.integrableOn
    filter_upwards [ae_restrict_mem (hS M)] with x hx
    have hM : badMask P r (filledPair P ξ x) = M := hx
    have hq (a : W) : p a x = exteriorActivation β α V P M ξ r rate (β*r^2/2) uV a
        (exteriorProjection (goodInterior P M) (filledPair P ξ x)) := by
      dsimp only [p,pairActivation]
      rw [hM]
    unfold g J H activationEventWeight
    simp_rw [← hq]
    apply sum_le_sum
    intro a _
    by_cases ha : (exteriorProjection (goodInterior P M) (filledPair P ξ x),a) ∈ signConnection P M l k s t
    · have ht := signConnection_subset_connectionEvent P ξ M r l k s t x a hM ha
      simp only [ha,ht,T,ite_true,le_rfl]
    · simp only [ha,ite_false]
      split_ifs
      · exact activationWeight_nonneg (fun i => (hp01 i x).1) (fun i => (hp01 i x).2) a
      · exact le_rfl
  have hunion : ⋃ M, S M = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr ⟨badMask P r (filledPair P ξ x),rfl⟩⟩
  have hd : Pairwise (fun M N => Disjoint (S M) (S N)) := by
    intro M N hMN
    exact Set.disjoint_left.mpr (fun x (hx : x ∈ S M) (hy : x ∈ S N) => hMN (hx.symm.trans hy))
  change (∑ M, ∫ b, J M b ∂exteriorLaw β α V P M (goodInterior P M) ξ r) ≤ (activationLaw (μ.prod μ) p).real T
  simp_rw [hEq]
  rw [measureReal_activationLaw (μ.prod μ) p hp (fun a x => (hp01 a x).1) (fun a x => (hp01 a x).2) hT]
  calc
    _ ≤ ∑ M, ∫ x in S M, H x ∂μ.prod μ := sum_le_sum (fun M _ => hle M)
    _ = ∫ x, H x ∂μ.prod μ := by
      rw [← integral_iUnion_fintype hS hd (fun _ => hiH.integrableOn), hunion, Measure.restrict_univ]

end OriginalActivation

/-- Both weighted sums of mean shells are bounded by this geometric sum. -/
def meanSeriesBound (α : ℝ) (j : ℕ) (rate cap uV : ℝ) : ℝ :=
  let η := rate/32
  2 + 2*boundaryBudget α cap uV*Real.exp (rate/2+η)*volumeFactor (η/8) j/(1-Real.exp (-η/2))

private theorem meanSeriesBound_le (α : ℝ) (j : ℕ) {rate cap uV a : ℝ} (hα : 0 ≤ α)
    (hrate : 0 < rate) (hcap : 0 ≤ cap) (huV : 0 ≤ uV) (ha : a ≤ 3*(rate/32)/8) (R : ℕ) :
    (∑ s ∈ range R, meanShellBound α j rate cap uV s * Real.exp (a*(s:ℝ))) ≤ meanSeriesBound α j rate cap uV := by
  let η := rate/32
  let C := 2*boundaryBudget α cap uV*Real.exp (rate/2+η)*volumeFactor (η/8) j
  have hη : 0 < η := by dsimp [η]; positivity
  change a ≤ 3*η/8 at ha
  have hv := volumeFactor_nonneg (by positivity : 0 < η/8) j
  have hC : 0 ≤ C := by
    dsimp only [C,boundaryBudget,WilsonHistoryLocalConfinement.upperCostFactor]
    positivity
  let x := Real.exp (-η/2)
  have hx : 0 ≤ x := Real.exp_nonneg _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hη])
  have hterm (s : ℕ) : meanShellBound α j rate cap uV s * Real.exp (a*(s:ℝ)) ≤
      (if s = 0 then 2 else 0) + C*x^s := by
    by_cases hs : s = 0
    · subst s
      simp only [meanShellBound,ite_true,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,pow_zero]
      exact le_add_of_nonneg_right hC
    · simp only [meanShellBound,hs,ite_false,zero_add]
      change C*Real.exp (-(7*η/8)*((4+s:ℕ):ℝ))*Real.exp (a*s) ≤ C*x^s
      rw [mul_assoc, ← Real.exp_add, show x^s = Real.exp ((s:ℝ)*(-η/2)) by rw [Real.exp_nat_mul]]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg s : (0:ℝ) ≤ s),hη.le]
  have hg : (∑ s ∈ range R, x^s) ≤ 1/(1-x) := by
    calc
      _ = (1-x^R)/(1-x) := by
        rw [geom_sum_eq hx1.ne R]
        simpa only [neg_sub] using (neg_div_neg_eq (x^R-1) (x-1)).symm
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx _)) (sub_nonneg.mpr hx1.le)
  calc
    _ ≤ ∑ s ∈ range R, ((if s = 0 then 2 else 0) + C*x^s) := sum_le_sum (fun s _ => hterm s)
    _ ≤ 2 + C*(1/(1-x)) := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left hg hC)
      rw [sum_ite_eq']
      split_ifs <;> norm_num
    _ = _ := by dsimp only [meanSeriesBound,C,x,η]; ring

/-- The coefficient for the exterior contribution before dividing the
paired identity by two. It has no dependence on the spatial torus. -/
def exteriorAmplitude (α β : ℝ) (j : ℕ) (rate r uV u₀ uP : ℝ) : ℝ :=
  let η := rate/32
  let K := pathFlagBudget α j rate (r^2/2) u₀
  let ρ := 2*chartTail α β j uV uP r
  let Z := meanSeriesBound α j rate (β*r^2/2) uV
  (volumeFactor (η/8) j * ρ/(1-ρ*(β^2*stepBudget η K j))) * Real.exp (5*η) * Z^2

private theorem connection_bound_factor (η B d : ℝ) (s t : ℕ) :
    Real.exp (-(η/4)*(d-(((4+s:ℕ):ℝ)+((4+t:ℕ):ℝ)+8))) *
      (B * Real.exp ((η/8)*(((4+s:ℕ):ℝ)+4))) =
      (B*Real.exp (5*η)*Real.exp (-(η/4)*d)) * (Real.exp (3*η/8*s)*Real.exp (η/4*t)) := by
  rw [mul_left_comm, ← Real.exp_add, mul_assoc B, mul_assoc B, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Spatial decay of the full exterior mean product under the original
pair law. Bad masks are summed as a partition of that law. -/
theorem abs_sum_exteriorMeans_le {β α : ℝ} (V : Field n) (bounds : HistoryBounds n j α β V)
    (hα : 0 < α) (hβ : 1 ≤ β) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    {r u₀ uP : ℝ} (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r) (hu₀ : 0 ≤ u₀) (huP : 0 ≤ uP)
    (huV : bounds.retainedBudget ≤ β*u₀)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (hbudget : let rate := chartRate bounds
      let K := pathFlagBudget α j rate (r^2/2) u₀
      (2*chartTail α β j bounds.retainedBudget uP r)*(β^2*stepBudget (rate/32) K j) < 1)
    (l k : Link 4 n) (F G : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, dist k (origin n j i) ≤ 4 → x i = y i) → G x = G y)
    {A B : ℝ} (hA : ∀ x, |F x| ≤ A) (hB : ∀ x, |G x| ≤ B) :
    let rate := chartRate bounds
    let D := goodInterior P
    let E (M : Finset (NoiseIndex n j)) := exteriorLaw β α V P M (D M) ξ r
    |∑ M : Finset (NoiseIndex n j), ∫ b, exteriorMeanDifference β α V (D M) r F b *
        exteriorMeanDifference β α V (D M) r G b ∂E M| ≤
      (A*B)*exteriorAmplitude α β j rate r bounds.retainedBudget u₀ uP * Real.exp (-(rate/32/4)*dist l k) := by
  intro rate D E
  let η := rate/32
  let uV := bounds.retainedBudget
  let K := pathFlagBudget α j rate (r^2/2) u₀
  let cap := β*r^2/2
  let U := meanShellBound α j rate cap uV
  let δ := 2*chartTail α β j uV uP r
  let H := volumeFactor (η/8) j * δ/(1-δ*(β^2*stepBudget η K j))
  let d := dist l k
  let C := H * Real.exp (5*η) * Real.exp (-(η/4)*d)
  let R := range (n+4)
  let FS M s := exteriorMeanShell β α V P M ξ r l F s
  let GS M t := exteriorMeanShell β α V P M ξ r k G t
  let J M s t := ∫ b, FS M s b * GS M t b ∂E M
  have hrπ := radius_le_pi bounds hrbound
  have hrate := chartRate_pos bounds
  have hη : 0 < η := by dsimp [η]; positivity
  have hβ₀ := bounds.coupling_pos.le
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hU := meanShellBound_nonneg α j hα.le hrate hcap bounds.retainedBudget_nonneg
  have hA₀ := (abs_nonneg (F 1)).trans (hA 1)
  have hB₀ := (abs_nonneg (G 1)).trans (hB 1)
  have hC : 0 ≤ C := by
    have hden : 0 ≤ 1-δ*(β^2*stepBudget η K j) := (sub_pos.mpr hbudget).le
    have hvol := volumeFactor_nonneg (by positivity : 0 < η/8) j
    dsimp only [C,H,δ,chartTail]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hvol (by positivity)) hden) (Real.exp_nonneg _))
      (Real.exp_nonneg _)
  have hInt M s t : Integrable (fun b => FS M s b * GS M t b) (E M) := by
    have hf := measurable_exteriorMeanShell β α V P M ξ r hr hrπ l F F.continuous.measurable s
    have hg := measurable_exteriorMeanShell β α V P M ξ r hr hrπ k G G.continuous.measurable t
    apply (integrable_const ((4*A)*(4*B))).mono' (hf.mul hg).aestronglyMeasurable
    exact ae_of_all _ (fun b => by
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (abs_exteriorMeanShell_le_global β α V P M ξ r hr hrπ l F hA s b)
        (abs_exteriorMeanShell_le_global β α V P M ξ r hr hrπ k G hB t b) (abs_nonneg _) (by positivity))
  have hrep M : (∫ b, exteriorMeanDifference β α V (D M) r F b *
        exteriorMeanDifference β α V (D M) r G b ∂E M) = ∑ s ∈ R, ∑ t ∈ R, J M s t := by
    have ha := (exteriorLaw_absolutelyContinuous β α V P M (D M) (goodInterior_disjoint_pins P M)
      (goodInterior_disjoint_bad P M) ξ hr hrπ).ae_le
    have hp := (ae_exterior_pins P (D M) ξ).filter_mono (ha.trans (ae_mono Measure.restrict_le_self))
    calc
      _ = ∫ b, (∑ s ∈ R, FS M s b) * (∑ t ∈ R, GS M t b) ∂E M := by
        apply integral_congr_ae
        filter_upwards [hp] with b hb
        rw [sum_exteriorMeanShell β α V P M ξ r l F b hb, sum_exteriorMeanShell β α V P M ξ r k G b hb]
      _ = _ := by
        simp_rw [sum_mul,mul_sum]
        rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hInt M s t))]
        exact sum_congr rfl (fun s _ => integral_finsetSum _ (fun t _ => hInt M s t))
  have hpath (s t : ℕ) : |∑ M, J M s t| ≤
      ((A*U s)*(B*U t)) * (C * (Real.exp (3*η/8*s)*Real.exp (η/4*t))) := by
    let I : Finset (NoiseIndex n j) := Pᶜ
    let p := pairActivation β α V P ξ r rate uV
    let μ := regionLaw n j β α volume V I ξ
    let T := connectionEvent (R := n+4) I r l k ((4+s:ℕ):ℝ) ((4+t:ℕ):ℝ)
    let Jₛ (M : Finset (NoiseIndex n j)) := ∫ b,
      activationEventWeight (exteriorActivation β α V P M ξ r rate cap uV) (signConnection P M l k s t) b ∂E M
    have hAB : 0 ≤ (A*U s)*(B*U t) := mul_nonneg (mul_nonneg hA₀ (hU s)) (mul_nonneg hB₀ (hU t))
    have hSwitch (M : Finset (NoiseIndex n j)) : |J M s t| ≤ ((A*U s)*(B*U t))*Jₛ M :=
      abs_integral_exteriorMeanShell_mul_le bounds hα hβ hr hrbound hpin hu₀ huV l k F G hF hG hA hB s t
    have hMass : (∑ M, Jₛ M) ≤ (activationLaw (μ.prod μ) p).real T :=
      sum_exteriorLaw_signConnection_le β α V P ξ hr hrπ rate uV l k s t
    have hK := pathFlagBudget_nonneg j hα.le hrate (by positivity : 0 ≤ r^2/2) hu₀
    have hp01 a x := pairActivation_mem_Icc β α V P ξ r rate uV a x
    have hBound := region_flag_connection_le I hα hβ bounds.retainedBudget_nonneg huP hr hrπ hη hK V
      bounds.plaquette_le ξ hξ (n+4) p (measurable_pairActivation β α V P ξ r hr hrπ rate uV)
      (fun a x => (hp01 a x).1) (fun a x => (hp01 a x).2)
      (pairActivation_le_flagBound β α V P ξ r bounds hα hβ hr hrbound hpin hu₀ huV) hbudget l k
      ((4+s:ℕ):ℝ) ((4+t:ℕ):ℝ)
    dsimp only at hBound
    have hfactor : (activationLaw (μ.prod μ) p).real T ≤ C*(Real.exp (3*η/8*s)*Real.exp (η/4*t)) := by
      apply hBound.trans_eq
      have he (x : ℝ) : volumeFactor (η/8) j*x*δ/(1-δ*(β^2*stepBudget η K j)) = H*x := by
        dsimp only [H]
        ring
      rw [he]
      exact connection_bound_factor η H d s t
    calc
      _ ≤ ∑ M, |J M s t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ M, ((A*U s)*(B*U t))*Jₛ M := sum_le_sum (fun M _ => hSwitch M)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hMass.trans hfactor) hAB
  let a := fun s : ℕ => U s * Real.exp (3*η/8*s)
  let b := fun t : ℕ => U t * Real.exp (η/4*t)
  let Z := meanSeriesBound α j rate cap uV
  have hZ₁ : ∑ s ∈ R, a s ≤ Z := meanSeriesBound_le α j hα.le hrate hcap bounds.retainedBudget_nonneg le_rfl _
  have hZ₂ : ∑ t ∈ R, b t ≤ Z := meanSeriesBound_le α j hα.le hrate hcap bounds.retainedBudget_nonneg
    (by change η/4 ≤ 3*η/8; linarith only [hη]) _
  have ha : 0 ≤ ∑ s ∈ R, a s := sum_nonneg (fun s _ => mul_nonneg (hU s) (Real.exp_nonneg _))
  have hb : 0 ≤ ∑ t ∈ R, b t := sum_nonneg (fun t _ => mul_nonneg (hU t) (Real.exp_nonneg _))
  have hreorder : (∑ M, ∑ s ∈ R, ∑ t ∈ R, J M s t) = ∑ s ∈ R, ∑ t ∈ R, ∑ M, J M s t := by
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_comm)
  simp_rw [hrep]
  rw [hreorder]
  calc
    _ ≤ ∑ s ∈ R, ∑ t ∈ R, |∑ M, J M s t| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun s _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ s ∈ R, ∑ t ∈ R, (A*B*C)*a s*b t := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro t _
      exact (hpath s t).trans_eq (by dsimp only [a,b]; ring)
    _ = (A*B*C)*((∑ s ∈ R, a s)*(∑ t ∈ R, b t)) := by
      simp_rw [← mul_sum, ← sum_mul, ← mul_assoc]
      rw [← mul_sum]
    _ ≤ (A*B*C)*Z^2 := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using mul_le_mul hZ₁ hZ₂ hb (ha.trans hZ₁)) (by positivity)
    _ = _ := by dsimp only [C,Z,H,exteriorAmplitude]; ring

/-- Full-measure covariance bound for two local Wilson history marks.
The explicit row budget accounts for the complement of the regular charts. -/
theorem abs_covariance_pinnedLaw_le {β α : ℝ} (V : Field n) (bounds : HistoryBounds n j α β V)
    (hα : 0 < α) (hβ : 1 ≤ β) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    {r u₀ uP : ℝ} (hr : 0 < r) (hrbound : 3*r ≤ bounds.radius)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r) (hu₀ : 0 ≤ u₀) (huP : 0 ≤ uP)
    (huV : bounds.retainedBudget ≤ β*u₀)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (hbudget : let rate := chartRate bounds
      let K := pathFlagBudget α j rate (r^2/2) u₀
      (2*chartTail α β j bounds.retainedBudget uP r)*(β^2*stepBudget (rate/32) K j) < 1)
    (l k : Link 4 n) (F G : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, dist k (origin n j i) ≤ 4 → x i = y i) → G x = G y)
    {A B : ℝ} (hA : ∀ x, |F x| ≤ A) (hB : ∀ x, |G x| ≤ B) :
    let rate := chartRate bounds
    let η := rate/32
    let C := exteriorAmplitude α β j rate r bounds.retainedBudget u₀ uP
    |_root_.ProbabilityTheory.covariance F G (pinnedLaw n j β α V P ξ)| ≤
      A*B*(Real.exp (rate/2)*Real.exp (-η*dist l k) + (C/2)*Real.exp (-(η/4)*dist l k)) := by
  intro rate η C
  let v := _root_.ProbabilityTheory.covariance F G (pinnedLaw n j β α V P ξ)
  let D := goodInterior P
  let E (M : Finset (NoiseIndex n j)) := exteriorLaw β α V P M (D M) ξ r
  let S := ∑ M : Finset (NoiseIndex n j), ∫ b, exteriorMeanDifference β α V (D M) r F b *
    exteriorMeanDifference β α V (D M) r G b ∂E M
  have hreg : |v-(1/2)*S| ≤ A*B*Real.exp (rate/2)*Real.exp (-η*dist l k) :=
    abs_covariance_sub_exteriorMeans_le V bounds hα P ξ hr hrbound hpin l k F G hF hG hA hB
  have he : |S| ≤ A*B*C*Real.exp (-(η/4)*dist l k) :=
    abs_sum_exteriorMeans_le V bounds hα hβ P ξ hr hrbound hpin hu₀ huP huV hξ hbudget l k F G hF hG hA hB
  have hcon : |(1/2:ℝ)*S| ≤ (1/2)*(A*B*C*Real.exp (-(η/4)*dist l k)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  calc
    |v| = |v-(1/2)*S+(1/2)*S| := by rw [sub_add_cancel]
    _ ≤ |v-(1/2)*S| + |(1/2)*S| := abs_add_le _ _
    _ ≤ _ := (add_le_add hreg hcon).trans_eq (by ring)

/-- The certified chart update rate at the given history depth. -/
def curvedChartRate (α : ℝ) (j : ℕ) : ℝ :=
  1/(4096*(3+2*rowBudget/(curvedHessianRate α j/2))^12)

/-- Full-measure spatial covariance on the actual averaged Wilson law.
The depth, retained and pin budgets, chart radius, and coupling threshold
can all be chosen before the spatial torus. -/
theorem abs_covariance_curved_pinnedLaw_le {α : ℝ} (j : ℕ) (hα : 0 < α) (hα8 : α ≤ 8)
    {β r uV uP : ℝ} (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hthreshold : let rate := curvedChartRate α j
      let K := pathFlagBudget α j rate (r^2/2) uV
      connectionThreshold α (rate/32) K uV uP r j ≤ β)
    {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (l k : Link 4 n) (F G : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, dist k (origin n j i) ≤ 4 → x i = y i) → G x = G y)
    {A B : ℝ} (hA : ∀ x, |F x| ≤ A) (hB : ∀ x, |G x| ≤ B) :
    let rate := curvedChartRate α j
    let η := rate/32
    let C := exteriorAmplitude α β j rate r uV uV uP
    |_root_.ProbabilityTheory.covariance F G (pinnedLaw n j β α V P ξ)| ≤
      A*B*(Real.exp (rate/2)*Real.exp (-η*dist l k) + (C/2)*Real.exp (-(η/4)*dist l k)) := by
  intro rate η C
  let K := pathFlagBudget α j rate (r^2/2) uV
  have hβ : 1 ≤ β := (one_le_connectionThreshold α η K uV uP r j).trans hthreshold
  let base := HistoryBounds.curved hα hα8 hβ hthermal V hθ hθsmall hV
  let bounds : HistoryBounds n j α β V := {base with
    retainedBudget := uV
    retainedBudget_nonneg := huV
    plaquette_le := fun p => (base.plaquette_le p).trans hVbudget }
  have hrate : 0 < rate := chartRate_pos bounds
  have hrπ := radius_le_pi bounds hrbound
  have hK := pathFlagBudget_nonneg j hα.le hrate (by positivity : 0 ≤ r^2/2) huV
  have hrow := chartTail_budget_le_half j hα (by positivity : 0 < η) hK hr hrπ hthreshold
  exact abs_covariance_pinnedLaw_le V bounds hα hβ P ξ hr hrbound hpin huV huP
    (by exact (one_mul uV).symm.le.trans (mul_le_mul_of_nonneg_right hβ huV)) hξ
    (hrow.trans_lt (by norm_num : (1:ℝ)/2 < 1)) l k F G hF hG hA hB

section FactorVariance

open SU2WilsonAveragedRegional (FactorIndex factorSupport factor_incidence_le)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonHistoryLocalConfinement (curvedHessianRate_pos upperCostFactor_pos)
open WilsonWeightedHistoryHessian (rowBudget_pos)
open WilsonHistoryCollarConcentration (curvedNoiseSourceRate_pos curvedShellBudget)
open _root_.ProbabilityTheory
  (variance variance_fun_sum covariance variance_nonneg covariance_const_mul_left
    covariance_const_mul_right)
open Mettapedia.ProbabilityTheory.ConditionalMoments (covariance_sq_le_variance_mul)
open Mettapedia.ProbabilityTheory.LocalConvexity (row_column_bound)

/-- The bulk covariance row pays the original score index. The exterior
row acts on the sums over ports of the exterior components. -/
theorem variance_weighted_sum_le_of_coupled_covariance_rows
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ι → Ω → ℝ)
    (w : ι → ℝ) (A : ι → ι → ℝ) (b : κ → ι → ℝ) (T : κ → κ → ℝ) {R L : ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ R) (hcol : ∀ j, ∑ i, A i j ≤ R)
    (hT : ∀ k l, 0 ≤ T k l) (hTrow : ∀ k, ∑ l, T k l ≤ L)
    (hTcol : ∀ l, ∑ k, T k l ≤ L)
    (hcov : ∀ i j, |covariance (F i) (F j) μ| ≤
      A i j + ∑ k, ∑ l, b k i * T k l * b l j) :
    variance (fun u => ∑ i, w i * F i u) μ ≤
      R * (∑ i, (w i)^2) + L * ∑ k, (∑ i, b k i * |w i|)^2 := by
  let e (k : κ) := ∑ i, b k i * |w i|
  change _ ≤ R * (∑ i, (w i)^2) + L * ∑ k, (e k)^2
  rw [variance_fun_sum (fun i => (hF i).const_mul (w i))]
  calc
    _ ≤ ∑ i, ∑ j, (A i j + ∑ k, ∑ l, b k i * T k l * b l j) * |w i| * |w j| := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [covariance_const_mul_left, covariance_const_mul_right]
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |w i| * (|w j| * (A i j + ∑ k, ∑ l, b k i * T k l * b l j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcov i j) (abs_nonneg _))
            (abs_nonneg _)
        _ = _ := by ring
    _ = (∑ i, ∑ j, A i j * |w i| * |w j|) + ∑ k, ∑ l, T k l * e k * e l := by
      simp_rw [add_mul, sum_add_distrib]
      congr 1
      simp_rw [sum_mul]
      calc
        _ = ∑ i : ι, ∑ k : κ, ∑ l : κ, ∑ j : ι,
            b k i * T k l * b l j * |w i| * |w j| := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
          exact sum_congr rfl (fun _ _ => sum_comm)
        _ = ∑ k : κ, ∑ l : κ, ∑ i : ι, ∑ j : ι,
            b k i * T k l * b l j * |w i| * |w j| := by
          rw [sum_comm]
          exact sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := by
          apply sum_congr rfl
          intro k _
          apply sum_congr rfl
          intro l _
          dsimp only [e]
          rw [mul_assoc (T k l), Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          ring
    _ ≤ _ := by
      apply add_le_add (row_column_bound A w hA hrow hcol)
      refine le_trans (sum_le_sum fun k _ => sum_le_sum fun l _ => ?_)
        (row_column_bound T e hT hTrow hTcol)
      exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hT k l)])

/-- A summable bulk covariance row and diagonal exterior products
retain the square of the boundary sum for each exterior component. -/
theorem variance_weighted_sum_le_of_covariance_rows
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ι → Ω → ℝ)
    (w : ι → ℝ) (A : ι → ι → ℝ) (b : κ → ι → ℝ) {R : ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ R) (hcol : ∀ j, ∑ i, A i j ≤ R)
    (hcov : ∀ i j, |covariance (F i) (F j) μ| ≤ A i j + ∑ k, b k i * b k j) :
    variance (fun u => ∑ i, w i * F i u) μ ≤
      R * (∑ i, (w i)^2) + ∑ k, (∑ i, b k i * |w i|)^2 := by
  classical
  let T (k l : κ) : ℝ := if k = l then 1 else 0
  have hT (k l : κ) : 0 ≤ T k l := by
    dsimp [T]
    split_ifs <;> norm_num
  have hr (k : κ) : ∑ l, T k l ≤ 1 := by simp [T]
  have hc (l : κ) : ∑ k, T k l ≤ 1 := by simp [T]
  have hterm (k : κ) (i j : ι) :
      (∑ l, b k i * T k l * b l j) = b k i * b k j := by
    simp [T, mul_ite, ite_mul]
  have h := variance_weighted_sum_le_of_coupled_covariance_rows μ F w A b T hF hA
    hrow hcol hT hr hc (fun i j => by simpa only [hterm] using hcov i j)
  simpa only [one_mul] using h

/-- The row of a nonnegative transfer matrix after a fixed number of
steps is bounded by the matching power of its one-step row budget. -/
theorem sum_matrix_pow_row_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hT : ∀ k l, 0 ≤ T k l) (hrow : ∀ k, ∑ l, T k l ≤ q)
    (n : ℕ) :
    (∀ k l, 0 ≤ (T^n) k l) ∧ (∀ k, ∑ l, (T^n) k l ≤ q^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun k l => by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      fun k => by simp [Matrix.one_apply]⟩
  | succ n ih =>
    rw [pow_succ', pow_succ']
    constructor
    · intro k l
      rw [Matrix.mul_apply]
      exact sum_nonneg (fun i _ => mul_nonneg (hT k i) (ih.1 i l))
    · intro k
      calc
        (∑ l, (T * T^n) k l) = ∑ i, T k i * (∑ l, (T^n) i l) := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum]
          exact sum_comm
        _ ≤ ∑ i, T k i * q^n :=
          sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih.2 i) (hT k i))
        _ = (∑ i, T k i) * q^n := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow k) (pow_nonneg hq _)

/-- A finite sum over allowed exterior transfer lengths has a row
bound independent of the number of lengths and exterior components. -/
theorem sum_matrix_geom_row_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hT : ∀ k l, 0 ≤ T k l) (hrow : ∀ k, ∑ l, T k l ≤ q)
    (N : ℕ) (k : κ) :
    (∑ l, ∑ n ∈ range N, (T^n) k l) ≤ 1 / (1 - q) := by
  have hsum : (∑ n ∈ range N, q^n) ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    nlinarith only [geom_sum_mul q N, pow_nonneg hq N]
  rw [sum_comm]
  exact (sum_le_sum (fun n _ => (sum_matrix_pow_row_le T hq hT hrow n).2 k)).trans hsum

/-- The exterior coefficient has a quadratic envelope in the coupling.
The base of the envelope precedes the coupling and volume. -/
theorem exteriorAmplitude_le_coupling_sq {α β rate r uV uP : ℝ} (j : ℕ)
    (hα : 0 < α) (hβ : 1 ≤ β) (hrate : 0 < rate) (hr : 0 < r)
    (huV : 0 ≤ uV)
    (hthreshold : connectionThreshold α (rate/32)
      (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    (hrπ : r ≤ Real.pi) :
    0 ≤ exteriorAmplitude α β j rate r uV uV uP ∧
      exteriorAmplitude α β j rate r uV uV uP ≤
        β^2*(4*volumeFactor (rate/256) j*
          Real.exp (5*(rate/32)) *
          (meanSeriesBound α j rate (r^2/2) uV)^2) := by
  let η := rate/32
  let M := volumeFactor (η/8) j
  let K := pathFlagBudget α j rate (r^2/2) uV
  let ρ := 2*chartTail α β j uV uP r
  let H := 2*curvedShellBudget α j uV uP+1
  let Z := meanSeriesBound α j rate (β*r^2/2) uV
  let Z₀ := meanSeriesBound α j rate (r^2/2) uV
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  have hη : 0 < η := by dsimp only [η]; positivity
  have hM := volumeFactor_nonneg (by positivity : 0 < η/8) j
  have hK : 0 ≤ K := pathFlagBudget_nonneg j hα.le hrate (by positivity : 0 ≤ r^2/2) huV
  have hd : 1/2 ≤ 1-ρ*(β^2*stepBudget η K j) := by
    have h := chartTail_budget_le_half j hα hη hK hr hrπ hthreshold
    change ρ*(β^2*stepBudget η K j) ≤ (1:ℝ)/2 at h
    linarith only [h]
  have hd₀ : 0 < 1-ρ*(β^2*stepBudget η K j) := by linarith only [hd]
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ,chartTail]; positivity
  have hρ : ρ ≤ 2 := by
    let τ := curvedNoiseSourceRate α j*(1-Real.cos r)
    have hτ : 0 < τ := mul_pos (curvedNoiseSourceRate_pos hα j)
      (sub_pos.mpr (by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hrπ hr))
    have ht : 2*(H + Real.log (1+32*stepBudget η K j/τ^2))/τ ≤ β :=
      (le_max_right _ _).trans hthreshold
    have hlog : 0 ≤ Real.log (1+32*stepBudget η K j/τ^2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity [WilsonReplicaPaths.stepBudget_nonneg hη hK j]))
    have h := (div_le_iff₀ hτ).mp ht
    have he : H-β*τ ≤ 0 := by linarith only [h,hlog,mul_nonneg hβ₀ hτ.le]
    have hcap : ρ ≤ 2*1 := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by norm_num)
      dsimp only [τ] at he
      change H-β*curvedNoiseSourceRate α j*(1-Real.cos r) ≤ 0
      simpa only [mul_assoc] using he
    simpa only [mul_one] using hcap
  have hden : 0 < 1-Real.exp (-η/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let a := 2*Real.exp (rate/2+η)*M/(1-Real.exp (-η/2))
  have ha : 0 ≤ a :=
    div_nonneg (by positivity) hden.le
  have hb : boundaryBudget α (β*r^2/2) uV ≤ β*boundaryBudget α (r^2/2) uV := by
    unfold boundaryBudget
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) huV]
  have hZ : Z ≤ β*Z₀ := by
    dsimp only [Z,Z₀,meanSeriesBound]
    change 2+2*boundaryBudget α (β*r^2/2) uV*Real.exp (rate/2+η)*M/(1-Real.exp (-η/2)) ≤
      β*(2+2*boundaryBudget α (r^2/2) uV*Real.exp (rate/2+η)*M/(1-Real.exp (-η/2)))
    calc
      _ = 2+boundaryBudget α (β*r^2/2) uV*a := by dsimp only [a]; ring
      _ ≤ 2+(β*boundaryBudget α (r^2/2) uV)*a :=
        add_le_add_right (mul_le_mul_of_nonneg_right hb ha) 2
      _ ≤ β*(2+boundaryBudget α (r^2/2) uV*a) := by linarith only [hβ]
      _ = _ := by dsimp only [a]; ring
  have hZ₀ : 0 ≤ Z := by
    unfold Z meanSeriesBound boundaryBudget
    positivity [upperCostFactor_pos hα.le]
  have hfrac : M*ρ/(1-ρ*(β^2*stepBudget η K j)) ≤ 4*M := by
    calc
      _ ≤ M*ρ/(1/2) := div_le_div_of_nonneg_left (mul_nonneg hM hρ₀) (by norm_num) hd
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hρ hM]
  change 0 ≤ M*ρ/(1-ρ*(β^2*stepBudget η K j))*Real.exp (5*η)*Z^2 ∧ _
  refine ⟨by positivity,?_⟩
  have hpay := mul_le_mul (mul_le_mul_of_nonneg_right hfrac (Real.exp_nonneg (5*η)))
    (pow_le_pow_left₀ hZ₀ hZ 2) (sq_nonneg Z) (by positivity)
  refine hpay.trans_eq ?_
  calc
    _ = (4*M)*Real.exp (5*η)*(β*Z₀)^2 := rfl
    _ = _ := by
      change 4*volumeFactor (η/8) j*Real.exp (5*η)*(β*Z₀)^2 = _
      rw [show η/8 = rate/256 by dsimp only [η]; ring]
      ring

private theorem sum_exp_factor_roots_le (J : Finset (FactorIndex n j))
    (o : J → NoiseIndex n j) (ho : ∀ f : J, o f ∈ factorSupport n j f)
    {s : ℝ} (hs : 0 < s) (l : Link 4 n) :
    (∑ f : J, Real.exp (-s*dist l (origin n j (o f)))) ≤ 67*volumeFactor s j := by
  rw [←Finset.sum_fiberwise (univ : Finset J) o (fun f => Real.exp (-s*dist l (origin n j (o f))))]
  calc
    _ ≤ ∑ i : NoiseIndex n j, 67*Real.exp (-s*dist l (origin n j i)) := by
      apply sum_le_sum
      intro i _
      let Jᵢ : Finset J := univ.filter (fun f => o f = i)
      have hsub : Jᵢ.map (Function.Embedding.subtype _) ⊆
          (univ : Finset (FactorIndex n j)).filter (fun f => i ∈ factorSupport n j f) := by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
        rw [mem_filter] at hg ⊢
        exact ⟨mem_univ _,hg.2 ▸ ho g⟩
      have hN : Jᵢ.card ≤ 67 := by
        rw [← card_map (f := Function.Embedding.subtype _) (s := Jᵢ)]
        exact (card_le_card hsub).trans (factor_incidence_le n j i)
      change (∑ f ∈ Jᵢ, Real.exp (-s*dist l (origin n j (o f)))) ≤ _
      rw [show (∑ f ∈ Jᵢ, Real.exp (-s*dist l (origin n j (o f)))) =
        ∑ _f ∈ Jᵢ, Real.exp (-s*dist l (origin n j i)) by
          apply sum_congr rfl
          intro f hf
          rw [(mem_filter.mp hf).2]]
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_origins hs n j l) (by norm_num)

/-- Local variances and the original-law spatial estimate control the
variance of a weighted sum on actual Wilson factor supports. The
coupling exponent comes from interpolating the two bounds. -/
theorem variance_pinnedLaw_factor_sum_le {α : ℝ} (j : ℕ) (hα : 0 < α) (hα8 : α ≤ 8)
    {β r uV uP : ℝ} (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hthreshold : let rate := curvedChartRate α j
      connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (J : Finset (FactorIndex n j)) (hJ : ∀ f : J, (factorSupport n j f).Nonempty)
    (F : J → C(NoiseConfig n j,ℝ)) (w : J → ℝ)
    (hF : ∀ (f : J) x y, (∀ i ∈ factorSupport n j f, x i = y i) → F f x = F f y)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hsup : ∀ f x, |F f x| ≤ β*L)
    (hvar : ∀ f, variance (F f) (pinnedLaw n j β α V P ξ) ≤ B) :
    let rate := curvedChartRate α j
    let η := rate/32
    let C := Real.exp (rate/2) + 2*volumeFactor (η/8) j*
      Real.exp (5*η) * (meanSeriesBound α j rate (r^2/2) uV)^2
    variance (fun x => ∑ f, w f*F f x) (pinnedLaw n j β α V P ξ) ≤
      (67*volumeFactor (η/32) j*B^(7/8:ℝ)*(L^2*C)^(1/8:ℝ))*Real.sqrt β * ∑ f, (w f)^2 := by
  intro rate η C
  let μ := pinnedLaw n j β α V P ξ
  let o (f : J) : NoiseIndex n j := (hJ f).choose
  have ho (f : J) : o f ∈ factorSupport n j f := (hJ f).choose_spec
  let l (f : J) : Link 4 n := origin n j (o f)
  have hβ : 1 ≤ β := (one_le_connectionThreshold α η _ uV uP r j).trans hthreshold
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hrate : 0 < rate := by
    dsimp only [rate,curvedChartRate]
    positivity [curvedHessianRate_pos hα j,rowBudget_pos]
  have hη : 0 < η := by dsimp only [η]; positivity
  have hrπ : r ≤ Real.pi := by
    have hd := hrbound.trans (curvedRegularRadius_le α j)
    linarith only [hd,hr,Real.pi_gt_three]
  have hE := exteriorAmplitude_le_coupling_sq j hα hβ hrate hr huV hthreshold hrπ
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [volumeFactor_nonneg (by positivity : 0 < η/8) j]
  have hdep (f : J) (x y : NoiseConfig n j)
      (h : ∀ i, dist (l f) (origin n j i) ≤ 4 → x i = y i) : F f x = F f y :=
    hF f x y (fun i hi => h i (factorSupport_distance n j f _ _ (ho f) hi))
  have hmem (f : J) : MemLp (F f) 2 μ :=
    MemLp.of_bound (F f).continuous.aestronglyMeasurable ‖F f‖ (ae_of_all _ (F f).norm_coe_le_norm)
  have hpair (f g : J) :
      |covariance (F f) (F g) μ| ≤ B^(7/8:ℝ)*(L^2*C)^(1/8:ℝ)*Real.sqrt β *
        Real.exp (-(η/32)*dist (l f) (l g)) := by
    let d := dist (l f) (l g)
    let x := |covariance (F f) (F g) μ|
    have hx : 0 ≤ x := abs_nonneg _
    have hnear : x ≤ B := by
      apply (sq_le_sq₀ hx hB).mp
      rw [sq_abs]
      exact (covariance_sq_le_variance_mul (hmem f) (hmem g)).trans
        (mul_le_mul (hvar f) (hvar g) (variance_nonneg _ _) hB) |>.trans_eq (by ring)
    have hfar : x ≤ β^4*(L^2*C)*Real.exp (-(η/4)*d) := by
      have h := abs_covariance_curved_pinnedLaw_le j hα hα8 hr hrbound huV huP hthermal hthreshold
        V hθ hθsmall hV hVbudget P ξ hpin hξ (l f) (l g) (F f) (F g) (hdep f) (hdep g) (hsup f) (hsup g)
      have hdist := Real.exp_le_exp.mpr (show -η*d ≤ -(η/4)*d by
        nlinarith only [mul_nonneg hη.le (dist_nonneg (x := l f) (y := l g))])
      have hC₁ : Real.exp (rate/2) + exteriorAmplitude α β j rate r uV uV uP / 2 ≤ β^2*C := by
        have hE' := hE.2
        rw [show rate/256 = η/8 by dsimp only [η]; ring] at hE'
        have hβ₂ : 1 ≤ β^2 := by nlinarith only [hβ,sq_nonneg (β-1)]
        have hh := mul_le_mul_of_nonneg_right hβ₂ (Real.exp_nonneg (rate/2))
        dsimp only [C]
        nlinarith only [hE',hh]
      calc
        x ≤ (β*L)*(β*L)*(Real.exp (rate/2)*Real.exp (-η*d) +
            (exteriorAmplitude α β j rate r uV uV uP/2)*Real.exp (-(η/4)*d)) := h
        _ ≤ (β*L)*(β*L)*((Real.exp (rate/2) +
            exteriorAmplitude α β j rate r uV uV uP/2)*Real.exp (-(η/4)*d)) := by
          rw [add_mul]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_left hdist (Real.exp_nonneg _)) _)
            (mul_nonneg (mul_nonneg hβ₀.le hL) (mul_nonneg hβ₀.le hL))
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC₁ (Real.exp_nonneg _))
            (mul_nonneg (mul_nonneg hβ₀.le hL) (mul_nonneg hβ₀.le hL))).trans_eq (by ring)
    calc
      x = x^(7/8:ℝ)*x^(1/8:ℝ) := by
        rw [←Real.rpow_add' hx (by norm_num : (7/8:ℝ)+1/8 ≠ 0)]
        norm_num
      _ ≤ B^(7/8:ℝ)*(β^4*(L^2*C)*Real.exp (-(η/4)*d))^(1/8:ℝ) := by
        exact mul_le_mul (Real.rpow_le_rpow hx hnear (by norm_num))
          (Real.rpow_le_rpow hx hfar (by norm_num)) (Real.rpow_nonneg hx _) (Real.rpow_nonneg hB _)
      _ = _ := by
        have hβ₈ : (β^4)^(1/8:ℝ) = Real.sqrt β := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hβ₀.le,Real.sqrt_eq_rpow]
          norm_num
        rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
          Real.mul_rpow (by positivity) (mul_nonneg (sq_nonneg _) hC),hβ₈,←Real.exp_mul]
        change B^(7/8:ℝ)*(Real.sqrt β*(L^2*C)^(1/8:ℝ)*Real.exp ((-(η/4)*d)*(1/8))) = _
        rw [show (-(η/4)*d)*(1/8) = -(η/32)*d by ring]
        ring
  let a (f g : J) := (B^(7/8:ℝ)*(L^2*C)^(1/8:ℝ)*Real.sqrt β) *
    Real.exp (-(η/32)*dist (l f) (l g))
  let q := B^(7/8:ℝ)*(L^2*C)^(1/8:ℝ)*Real.sqrt β
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hrow (f : J) : ∑ g, a f g ≤ q*(67*volumeFactor (η/32) j) := by
    change (∑ g : J, q*Real.exp (-(η/32)*dist (l f) (l g))) ≤ _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_factor_roots_le J o ho (by positivity) (l f)) hq
  have hcol (g : J) : ∑ f, a f g ≤ q*(67*volumeFactor (η/32) j) := by
    simpa only [a,dist_comm (l g)] using hrow g
  rw [variance_fun_sum (fun f => (hmem f).const_mul (w f))]
  calc
    _ ≤ ∑ f, ∑ g, a f g * |w f| * |w g| := by
      apply sum_le_sum
      intro f _
      apply sum_le_sum
      intro g _
      rw [covariance_const_mul_left,covariance_const_mul_right]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hpair f g) (abs_nonneg (w g))) (abs_nonneg (w f))).trans_eq
        (by dsimp only [a]; ring)
    _ ≤ _ := (row_column_bound a w (fun f g => mul_nonneg hq (Real.exp_nonneg _)) hrow hcol).trans_eq (by
      dsimp only [q]
      ring)

/-- At the same connection threshold the full exterior amplitude has a
coupling-independent bound. The activation charge controls the product of
the exterior tail and the quadratic thermal prefactor. -/
theorem exteriorAmplitude_le_thermal {α β rate r uV uP : ℝ} (j : ℕ)
    (hα : 0<α) (hβ : 1≤β) (hrate : 0<rate) (hr : 0<r)
    (huV : 0≤uV)
    (hthreshold : connectionThreshold α (rate/32)
      (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    (hrπ : r≤Real.pi) :
    0≤exteriorAmplitude α β j rate r uV uV uP ∧
      exteriorAmplitude α β j rate r uV uV uP ≤
        Real.exp (rate/64)*(meanSeriesBound α j rate (r^2/2) uV)^2 := by
  let η := rate/32
  let M := volumeFactor (η/8) j
  let K := pathFlagBudget α j rate (r^2/2) uV
  let ρ := 2*chartTail α β j uV uP r
  let Z := meanSeriesBound α j rate (β*r^2/2) uV
  let Z₀ := meanSeriesBound α j rate (r^2/2) uV
  let S := stepBudget η K j
  have hβ₀ : 0≤β := zero_le_one.trans hβ
  have hη : 0<η := by dsimp only [η]; positivity
  have hM := volumeFactor_pos (by positivity : 0<η/8) j
  have hK := pathFlagBudget_nonneg j hα.le hrate (by positivity : 0≤r^2/2) huV
  have hrow : ρ*(β^2*S) ≤ (1:ℝ)/2 :=
    chartTail_budget_le_half j hα hη hK hr hrπ hthreshold
  have hden : 1/2≤1-ρ*(β^2*S) := by linarith only [hrow]
  have hden' : 0<1-ρ*(β^2*S) := (by norm_num : (0:ℝ)<1/2).trans_le hden
  have hρ : 0≤ρ := by dsimp only [ρ,chartTail]; positivity
  have hstep : M*Real.exp (9*η/2) ≤ S := by
    unfold S stepBudget
    apply le_add_of_nonneg_right
    have hd : 0<1-Real.exp (-η/8) := by
      apply sub_pos.mpr
      exact Real.exp_lt_one_iff.mpr (by linarith)
    positivity
  have he : ρ*β^2*(M*Real.exp (9*η/2)) ≤ 1-ρ*(β^2*S) := by
    have h := mul_le_mul_of_nonneg_left hstep (mul_nonneg hρ (sq_nonneg β))
    calc
      _ ≤ ρ*β^2*S := h
      _ = ρ*(β^2*S) := by ring
      _ ≤ (1:ℝ)/2 := hrow
      _ ≤ _ := hden
  have hfrac : M*ρ*β^2/(1-ρ*(β^2*S))*Real.exp (9*η/2) ≤ 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden').mpr
    rw [one_mul]
    calc
      _ = ρ*β^2*(M*Real.exp (9*η/2)) := by ring
      _ ≤ _ := he
  have hb : boundaryBudget α (β*r^2/2) uV ≤ β*boundaryBudget α (r^2/2) uV := by
    unfold boundaryBudget
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) huV]
  have hrden : 0<1-Real.exp (-η/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let a := 2*Real.exp (rate/2+η)*M/(1-Real.exp (-η/2))
  have ha : 0≤a := div_nonneg (by positivity) hrden.le
  have hZ : Z≤β*Z₀ := by
    dsimp only [Z,Z₀,meanSeriesBound]
    calc
      _ = 2+boundaryBudget α (β*r^2/2) uV*a := by dsimp only [a,η]; ring
      _ ≤ β*(2+boundaryBudget α (r^2/2) uV*a) := by
        have hh := mul_le_mul_of_nonneg_right hb ha
        linarith only [hh,hβ]
      _ = _ := by dsimp only [a,η]; ring
  have hZ' : 0≤Z := by
    unfold Z meanSeriesBound boundaryBudget
    positivity [upperCostFactor_pos hα.le]
  change 0≤M*ρ/(1-ρ*(β^2*S))*Real.exp (5*η)*Z^2 ∧ _
  refine ⟨by positivity,?_⟩
  change M*ρ/(1-ρ*(β^2*S))*Real.exp (5*η)*Z^2 ≤ Real.exp (rate/64)*Z₀^2
  calc
    _ ≤ M*ρ/(1-ρ*(β^2*S))*Real.exp (5*η)*(β*Z₀)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ' hZ 2) (by positivity)
    _ = (M*ρ*β^2/(1-ρ*(β^2*S))*Real.exp (9*η/2))*
        (Real.exp (rate/64)*Z₀^2) := by
      rw [←show 9*η/2+rate/64 = 5*η by dsimp only [η]; ring,Real.exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hfrac

/-- Prefactor for bounded marks at rate `curvedChartRate / 128`.
The exterior activation threshold pays all powers of the coupling. -/
def thermalCovarianceAmplitude (α : ℝ) (j : ℕ) (r uV : ℝ) : ℝ :=
  let rate := curvedChartRate α j
  Real.exp (rate/2)+(Real.exp (rate/64)/2)*(meanSeriesBound α j rate (r^2/2) uV)^2

/-- A fourth-moment bound on each local mark gives a summable covariance
estimate under the actual pinned Haar law, at rate `curvedChartRate / 384`. -/
theorem abs_covariance_curved_pinnedLaw_of_fourthMoment {α : ℝ} (j : ℕ)
    (hα : 0 < α) (hα8 : α ≤ 8) {β r uV uP : ℝ}
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hthreshold : let rate := curvedChartRate α j
      connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (l k : Link 4 n) (F G : C(NoiseConfig n j,ℝ))
    (hF : ∀ x y, (∀ i, dist l (origin n j i) ≤ 4 → x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i, dist k (origin n j i) ≤ 4 → x i = y i) → G x = G y)
    {M : ℝ} (hM : 0 ≤ M)
    (hFM : (∫ x, (F x)^4 ∂pinnedLaw n j β α V P ξ) ≤ M)
    (hGM : (∫ x, (G x)^4 ∂pinnedLaw n j β α V P ξ) ≤ M) :
    |covariance F G (pinnedLaw n j β α V P ξ)| ≤
      (thermalCovarianceAmplitude α j r uV+2*(1+M))*
        Real.exp (-(curvedChartRate α j/384)*dist l k) := by
  let μ := pinnedLaw n j β α V P ξ
  let rate := curvedChartRate α j
  let η := rate/32
  have hrate : 0<rate := by
    dsimp only [rate,curvedChartRate]
    positivity [curvedHessianRate_pos hα j,rowBudget_pos]
  have hβ : 1≤β := (one_le_connectionThreshold α η _ uV uP r j).trans hthreshold
  have hrπ : r≤Real.pi := by
    have h := hrbound.trans (curvedRegularRadius_le α j)
    linarith only [h,hr,Real.pi_gt_three]
  have hE := exteriorAmplitude_le_thermal j hα hβ hrate hr huV hthreshold hrπ
  have hrates : (η/4)/3=rate/384 := by dsimp only [η]; ring
  rw [←show rate = curvedChartRate α j from rfl,←hrates]
  apply Mettapedia.ProbabilityTheory.abs_covariance_le_of_fourthMoment μ F G hM hFM hGM
  intro L hL
  let F' : C(NoiseConfig n j,ℝ) := ⟨fun x => Mettapedia.ProbabilityTheory.clip L (F x),
    continuous_const.max (continuous_const.min F.continuous)⟩
  let G' : C(NoiseConfig n j,ℝ) := ⟨fun x => Mettapedia.ProbabilityTheory.clip L (G x),
    continuous_const.max (continuous_const.min G.continuous)⟩
  have h := abs_covariance_curved_pinnedLaw_le j hα hα8 hr hrbound huV huP hthermal hthreshold
    V hθ hθsmall hV hVbudget P ξ hpin hξ l k F' G'
    (fun x y h => congrArg (Mettapedia.ProbabilityTheory.clip L) (hF x y h))
    (fun x y h => congrArg (Mettapedia.ProbabilityTheory.clip L) (hG x y h))
    (fun x => (Mettapedia.ProbabilityTheory.clip_properties hL.le (F x)).1)
    (fun x => (Mettapedia.ProbabilityTheory.clip_properties hL.le (G x)).1)
  apply h.trans
  change L*L*(Real.exp (rate/2)*Real.exp (-η*dist l k)+
    (exteriorAmplitude α β j rate r uV uV uP/2)*Real.exp (-(η/4)*dist l k)) ≤ _
  have he : Real.exp (-η*dist l k) ≤ Real.exp (-(η/4)*dist l k) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (show 0≤η by positivity) (dist_nonneg (x:=l) (y:=k))]
  have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE.2 (by norm_num : (0:ℝ)≤2))
    (Real.exp_nonneg (-(η/4)*dist l k))
  have ht := add_le_add (mul_le_mul_of_nonneg_left he (Real.exp_nonneg (rate/2))) hb
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg hL.le hL.le)).trans_eq ?_
  dsimp only [thermalCovarianceAmplitude,rate]
  ring

/-- The true score variance of a weighted sum of local factors, with
no power of the coupling multiplying the fourth-moment budget. -/
theorem variance_pinnedLaw_factor_sum_of_fourthMoment {α : ℝ} (j : ℕ)
    (hα : 0 < α) (hα8 : α ≤ 8) {β r uV uP : ℝ}
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hthreshold : let rate := curvedChartRate α j
      connectionThreshold α (rate/32) (pathFlagBudget α j rate (r^2/2) uV) uV uP r j ≤ β)
    {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α j/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV) (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hpin : ∀ i ∈ P, ξ i ∈ chartBall r)
    (hξ : ∀ i ∈ collar n j Pᶜ, i ∉ Pᶜ → β*potential (ξ i) ≤ uP)
    (J : Finset (FactorIndex n j)) (hJ : ∀ f : J, (factorSupport n j f).Nonempty)
    (F : J → C(NoiseConfig n j,ℝ)) (w : J → ℝ)
    (hF : ∀ (f : J) x y, (∀ i ∈ factorSupport n j f, x i = y i) → F f x = F f y)
    {M : ℝ} (hM : 0 ≤ M)
    (h4 : ∀ f, (∫ x, (F f x)^4 ∂pinnedLaw n j β α V P ξ) ≤ M) :
    variance (fun x => ∑ f, w f*F f x) (pinnedLaw n j β α V P ξ) ≤
      (67*volumeFactor (curvedChartRate α j/384) j*
        (thermalCovarianceAmplitude α j r uV+2*(1+M)))*∑ f, (w f)^2 := by
  let μ := pinnedLaw n j β α V P ξ
  let o (f : J) : NoiseIndex n j := (hJ f).choose
  have ho (f : J) : o f ∈ factorSupport n j f := (hJ f).choose_spec
  let l (f : J) : Link 4 n := origin n j (o f)
  let η := curvedChartRate α j/384
  have hη : 0<η := by
    dsimp only [η,curvedChartRate]
    positivity [curvedHessianRate_pos hα j,rowBudget_pos]
  have hdep (f : J) (x y : NoiseConfig n j)
      (h : ∀ i, dist (l f) (origin n j i) ≤ 4 → x i = y i) : F f x = F f y :=
    hF f x y (fun i hi => h i (factorSupport_distance n j f _ _ (ho f) hi))
  have hmem (f : J) : MemLp (F f) 2 μ :=
    MemLp.of_bound (F f).continuous.aestronglyMeasurable ‖F f‖
      (Filter.Eventually.of_forall (F f).norm_coe_le_norm)
  let q := thermalCovarianceAmplitude α j r uV+2*(1+M)
  let a (f g : J) := q*Real.exp (-η*dist (l f) (l g))
  have hq : 0≤q := by unfold q thermalCovarianceAmplitude; positivity
  have hpair (f g : J) : |covariance (F f) (F g) μ| ≤ a f g :=
    abs_covariance_curved_pinnedLaw_of_fourthMoment j hα hα8 hr hrbound huV huP hthermal hthreshold
      V hθ hθsmall hV hVbudget P ξ hpin hξ (l f) (l g) (F f) (F g) (hdep f) (hdep g) hM (h4 f) (h4 g)
  have hrow (f : J) : ∑ g, a f g ≤ q*(67*volumeFactor η j) := by
    change (∑ g : J, q*Real.exp (-η*dist (l f) (l g))) ≤ _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_factor_roots_le J o ho hη (l f)) hq
  have hcol (g : J) : ∑ f, a f g ≤ q*(67*volumeFactor η j) := by
    simpa only [a,dist_comm (l g)] using hrow g
  rw [variance_fun_sum (fun f => (hmem f).const_mul (w f))]
  calc
    _ ≤ ∑ f, ∑ g, a f g * |w f| * |w g| := by
      apply sum_le_sum
      intro f _
      apply sum_le_sum
      intro g _
      rw [covariance_const_mul_left,covariance_const_mul_right]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hpair f g) (abs_nonneg (w g))) (abs_nonneg (w f))).trans_eq (by ring)
    _ ≤ _ := (row_column_bound a w (fun f g => mul_nonneg hq (Real.exp_nonneg _)) hrow hcol).trans_eq (by
      dsimp only [q,η]
      ring)

end FactorVariance

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaExterior
