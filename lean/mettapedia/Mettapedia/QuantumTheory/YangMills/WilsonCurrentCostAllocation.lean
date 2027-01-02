/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryRegionalAllocation
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryNormalizerBudget

/-!
# Local allocation for the current coordinates of a Wilson history

The current coordinate cost is paid by a short plaquette stencil in the
coarsest eliminated field and its adjacent kernel. The local history
estimate pays those plaquettes using the literal finer costs. The
allocation counts overlap on the retained torus.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open Filter (Tendsto Eventually)
open scoped Classical Quaternion ContDiff Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentCostAllocation

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedLaplace (History finestField historyPenalty)
open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedRegional (FactorIndex KernelIndex rootLink factorSupport factorValue kernelFactor
  kernelFactor_sum_succ factorValue_depends fixedCost_eq_sum_factorValue)
open SU2WilsonAveragedResolvent (projectLink origin)
open SU2WilsonAveragedClassical (relativeKernelCost relativeKernelCost_ge)
open SU2WilsonAveragedCurvature (softGap softGap_nonneg)
open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedFixedRoot (fixedRootMap referenceFamily fixedCost)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonCoordinates (expChart expChart_zero potential_expChart)
open SU2WilsonAveragedStability
open WilsonCurrentSourceGeometry (factorAnchor kernelAnchor)
open WilsonHistoryNormalizerBudget (shiftField castField scaleIndex_shift rebaseHistory rebaseHistory_finest)
open WilsonBoundaryScoreForcing (coarsestIndex)
open WilsonBlockGauge (linkNeighborhood linkNeighborhood_radius)
open WilsonMaxwellBlock (parity embed_lowerSite_parity)
open MaxwellAveragedBlock (cellPoint)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonRootNoiseBirth (coarseLink curvatureSupport noiseEnergy_rootLink)

private lemma dist_projectLink_scaleAnchor (n : ℕ) :
    ∀ j (a : Link 4 n) (e : Link 4 (scaleIndex n j)),
      (2 : ℝ)^j * dist a (projectLink n j e) ≤ dist (scaleAnchor j a) e + ((2 : ℝ)^j - 1) := by
  intro j
  induction j with
  | zero =>
    intro a e
    change (2 : ℝ)^0 * dist a e ≤ dist a e + ((2 : ℝ)^0 - 1)
    simp
  | succ j ih =>
    intro a e
    have hcell : dist (blockEdge (halfLink e) 0) e ≤ 1 := by
      have he : (cellPoint (halfLink e).1 (parity e.1), e.2) = e := by
        apply Prod.ext
        · change cellPoint (halfLink e).1 (parity e.1) = e.1
          rw [SU2WilsonAveragedFourier.cellPoint_eq_embed]
          exact embed_lowerSite_parity e.1
        · rfl
      have hh := cellPoint_base_dist_le (halfLink e).1 (parity e.1) e.2 e.2
      rw [he] at hh
      simpa only [blockEdge_zero, halfLink, dist_comm] using hh
    have hi := mul_le_mul_of_nonneg_left (ih a (halfLink e)) (by norm_num : (0 : ℝ) ≤ 2)
    have ht := dist_triangle (blockEdge (scaleAnchor j a) 0) e (blockEdge (halfLink e) 0)
    rw [dist_blockEdge_zero] at ht
    change (2 : ℝ)^(j+1) * dist a (projectLink n j (halfLink e)) ≤
      dist (blockEdge (scaleAnchor j a) 0) e + ((2 : ℝ)^(j+1) - 1)
    rw [pow_succ]
    rw [dist_comm e] at ht
    linarith only [hi, ht, hcell]

private lemma dist_projectLink_of_scaled (n j : ℕ) (a : Link 4 n)
    (e : Link 4 (scaleIndex n j)) {R : ℝ} (h : dist (scaleAnchor j a) e ≤ R*(2 : ℝ)^j) :
    dist a (projectLink n j e) ≤ R + 1 := by
  have hp := dist_projectLink_scaleAnchor n j a e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ)^j)
  linarith only [hp, h]

private lemma castLink_halfLink {n m : ℕ} (h : n = m) (l : Link 4 (doubleIndex n)) :
    (halfLink (cast (congrArg (fun k => Link 4 (doubleIndex k)) h) l)) =
      cast (congrArg (Link 4) h) (halfLink l) := by
  subst m
  rfl

private lemma projectLink_shift (n : ℕ) :
    ∀ j (l : Link 4 (scaleIndex n (j+1))),
      projectLink n (j+1) l =
        halfLink (projectLink (doubleIndex n) j (cast (congrArg (Link 4) (scaleIndex_shift n j)) l)) := by
  intro j
  induction j with
  | zero => intro l; rfl
  | succ j ih =>
    intro l
    have hc : halfLink (cast (congrArg (Link 4) (scaleIndex_shift n (j+1))) l) =
        cast (congrArg (Link 4) (scaleIndex_shift n j)) (halfLink l) :=
      castLink_halfLink (scaleIndex_shift n j) l
    change projectLink n (j+1) (halfLink l) =
      halfLink (projectLink (doubleIndex n) j (halfLink
        (cast (congrArg (Link 4) (scaleIndex_shift n (j+1))) l)))
    rw [hc, ih]

private theorem projected_curvatureSupport (n : ℕ) (e : Link 4 (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) (hp : p ∈ curvatureSupport {e}) :
    dist (halfLink e) (halfLink (p.1, 0)) ≤ 4 := by
  have hnb : ∀ l : Link 4 (doubleIndex n), p ∈ linkNeighborhood l →
      dist (halfLink l) (halfLink (p.1, 0)) ≤ 2 := by
    intro l hl
    have hd := linkNeighborhood_radius l p hl
    have hp0 : linkAt p 0 = (p.1, p.2.1.1) := rfl
    have he : dist (halfLink l) (halfLink (p.1, 0)) =
        dist (halfLink l) (halfLink (linkAt p 0)) := by
      rw [hp0, dist_link_eq, dist_link_eq]
      rfl
    rw [he]
    exact (dist_halfLink_le _ _).trans hd
  simp only [curvatureSupport, singleton_biUnion, image_singleton, mem_union] at hp
  rcases hp with hp | hp
  · exact (hnb _ hp).trans (by norm_num)
  · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hp
    rcases mem_union.mp hb with hb | hb
    · have h1 : dist (halfLink (cellPoint (halfLink e).1 b, e.2)) (halfLink e) ≤ 1 :=
        SU2WilsonAveragedResolvent.cell_project_dist n 0 (halfLink e) b
      have h2 := hnb _ hb
      change dist (halfLink (cellPoint (halfLink e).1 b, e.2)) (halfLink (p.1, 0)) ≤ 2 at h2
      have ht := dist_triangle (halfLink e)
        (halfLink (cellPoint (halfLink e).1 b, e.2)) (halfLink (p.1, 0))
      rw [dist_comm (halfLink e) (halfLink (cellPoint (halfLink e).1 b, e.2))] at ht
      linarith only [h1, h2, ht]
    · have h1 : dist (halfLink (cellPoint (halfLink e).1 b + step e.2, e.2)) (halfLink e) ≤ 2 :=
        SU2WilsonAveragedResolvent.cell_next_project_dist n 0 (halfLink e) b
      have h2 := hnb _ hb
      change dist (halfLink (cellPoint (halfLink e).1 b + step e.2, e.2))
        (halfLink (p.1, 0)) ≤ 2 at h2
      have ht := dist_triangle (halfLink e)
        (halfLink (cellPoint (halfLink e).1 b + step e.2, e.2)) (halfLink (p.1, 0))
      rw [dist_comm (halfLink e) (halfLink (cellPoint (halfLink e).1 b + step e.2, e.2))] at ht
      linarith only [h1, h2, ht]

private def projectedPlaquettes (n k : ℕ) (accept : Link 4 n → Prop) :
    Finset (Plaquette 4 (scaleIndex n k)) :=
  univ.filter (fun p => accept (projectLink n k (p.1, 0)))

private def projectedLinks (n k : ℕ) (accept : Link 4 n → Prop) :
    Finset (Link 4 (scaleIndex n k)) :=
  univ.filter (fun l => accept (projectLink n k l))

private def projectedAction (n k : ℕ) (accept : Link 4 n → Prop)
    (U : Field (scaleIndex n k)) : ℝ :=
  ∑ p ∈ projectedPlaquettes n k accept, plaquetteAction p U

private def projectedGap (n k : ℕ) (accept : Link 4 n → Prop)
    (V : Field (scaleIndex n k)) (U : Field (scaleIndex n (k+1))) : ℝ :=
  ∑ l ∈ projectedLinks n k accept, softGap V U l

private def projectedPenalty (n : ℕ) (accept : Link 4 n → Prop) :
    (j : ℕ) → Field n → History n j → ℝ
  | 0, V, U => projectedGap n 0 accept V U
  | j+1, V, h => projectedPenalty n accept j V h.2 +
      projectedGap n (j+1) accept (finestField n j h.2) h.1

private lemma projectedGap_nonneg (n k : ℕ) (accept : Link 4 n → Prop)
    (V : Field (scaleIndex n k)) (U : Field (scaleIndex n (k+1))) :
    0 ≤ projectedGap n k accept V U :=
  sum_nonneg (fun l _ => softGap_nonneg V U l)

private lemma projectedPenalty_nonneg (n : ℕ) (accept : Link 4 n → Prop) :
    ∀ j (V : Field n) (h : History n j), 0 ≤ projectedPenalty n accept j V h := by
  intro j
  induction j with
  | zero => intro V h; exact projectedGap_nonneg _ _ _ _ _
  | succ j ih =>
    intro V h
    exact add_nonneg (ih V h.2) (projectedGap_nonneg _ _ _ _ _)

private lemma localSoftPenalty_le_projectedGap (n k : ℕ) (c : Site 4 n)
    (accept : Link 4 n → Prop) (haccept : ∀ l, dist ((c, 0) : Link 4 n) l ≤ 71 → accept l)
    (V : Field (scaleIndex n k)) (U : Field (scaleIndex n (k+1))) :
    localSoftPenalty (historyPlateauWeight n k c) V U ≤ projectedGap n k accept V U := by
  unfold localSoftPenalty projectedGap projectedLinks
  rw [sum_filter]
  apply sum_le_sum
  intro l _
  by_cases h : l ∈ WilsonWeightedAction.weightedLinkSupport (historyPlateauWeight n k c)
  · have hd := historyLinkSupport_dist n k c l h
    rw [dist_comm] at hd
    have ha := haccept (projectLink n k l) (by
      simpa only [show (70 : ℝ) + 1 = 71 by norm_num] using
        dist_projectLink_of_scaled n k (c, 0) l hd)
    rw [ite_eq_left h, ite_eq_left ha]
  · rw [ite_eq_right h]
    split_ifs
    · exact softGap_nonneg _ _ _
    · exact le_rfl

private lemma localHistoryPenalty_le_projected (n : ℕ) (c : Site 4 n)
    (accept : Link 4 n → Prop) (haccept : ∀ l, dist ((c, 0) : Link 4 n) l ≤ 71 → accept l) :
    ∀ j (V : Field n) (h : History n j),
      localHistoryPenalty n c j V h ≤ projectedPenalty n accept j V h := by
  intro j
  induction j with
  | zero =>
    intro V h
    exact localSoftPenalty_le_projectedGap n 0 c accept haccept V h
  | succ j ih =>
    intro V h
    change _ + localHistoryPenalty n c j V h.2 ≤ projectedPenalty n accept j V h.2 + _
    exact (add_le_add (localSoftPenalty_le_projectedGap n (j+1) c accept haccept _ _)
      (ih V h.2)).trans_eq (add_comm _ _)

private lemma localHistoryBudget_le_projected (n j : ℕ) (c : Site 4 n)
    (accept : Link 4 n → Prop) (haccept : ∀ l, dist ((c, 0) : Link 4 n) l ≤ 71 → accept l)
    (V : Field n) (h : History n j) :
    localHistoryBudget n j c (V, h) ≤
      projectedAction n (j+1) accept (finestField n j h) +
        localHistorySoft * projectedPenalty n accept j V h := by
  have hS : localHistoryEnvelope n (j+1) c (finestField n j h) ≤
      projectedAction n (j+1) accept (finestField n j h) := by
    apply (localHistoryEnvelope_bounds n (j+1) c _).2.trans
    simp only [weightedWilsonAction, projectedAction, projectedPlaquettes, sum_filter,
      plaquetteAction_apply]
    apply sum_le_sum
    intro p _
    by_cases hw : 0 < historyPlateauWeight n (j+1) c p.1
    · have hd := historyPlateauWeight_support_dist n (j+1) c p.1 hw
      rw [dist_comm] at hd
      have ha := haccept (projectLink n (j+1) (p.1, 0)) (by
        simpa only [show (70 : ℝ) + 1 = 71 by norm_num] using
          dist_projectLink_of_scaled n (j+1) (c, 0) (p.1, 0) hd)
      rw [ite_eq_left ha]
      exact mul_le_of_le_one_left (potential_bounds _).1 (historyPlateauWeight_le_one n _ c p.1)
    · rw [le_antisymm (le_of_not_gt hw) (historyPlateauWeight_nonneg n _ c p.1), zero_mul]
      split_ifs
      · exact (potential_bounds _).1
      · exact le_rfl
  exact add_le_add hS
    (mul_le_mul_of_nonneg_left (localHistoryPenalty_le_projected n c accept haccept j V h)
      (by unfold localHistorySoft localHistoryYoung; positivity))

private lemma cast_softGap {n m : ℕ} (h : n = m) (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    softGap (castField h V) (castField (congrArg doubleIndex h) U)
      (cast (congrArg (Link 4) h) l) = softGap V U l := by
  subst m
  rfl

private lemma cast_plaquetteAction {n m : ℕ} (h : n = m) (U : Field n) (p : Plaquette 4 n) :
    plaquetteAction (cast (congrArg (Plaquette 4) h) p) (castField h U) = plaquetteAction p U := by
  subst m
  rfl

private lemma cast_plaquetteBase {n m : ℕ} (h : n = m) (p : Plaquette 4 n) :
    ((cast (congrArg (Plaquette 4) h) p).1, 0) = cast (congrArg (Link 4) h) (p.1, 0) := by
  subst m
  rfl

private lemma projectedGap_shift (n k : ℕ) (accept : Link 4 n → Prop)
    (V : Field (scaleIndex n (k+1))) (U : Field (scaleIndex n (k+2))) :
    projectedGap (doubleIndex n) k (fun l => accept (halfLink l))
      (shiftField n k V) (shiftField n (k+1) U) =
        projectedGap n (k+1) accept V U := by
  simp only [projectedGap, projectedLinks, sum_filter]
  symm
  let e : Link 4 (scaleIndex n (k+1)) ≃ Link 4 (scaleIndex (doubleIndex n) k) :=
    Equiv.cast (congrArg (Link 4) (scaleIndex_shift n k))
  apply Fintype.sum_equiv e _ _
  intro l
  have hp : projectLink n (k+1) l = halfLink (projectLink (doubleIndex n) k (e l)) :=
    projectLink_shift n k l
  have hg : softGap (shiftField n k V) (shiftField n (k+1) U) (e l) = softGap V U l :=
    cast_softGap (scaleIndex_shift n k) V U l
  rw [hp, hg]

private lemma projectedAction_shift (n k : ℕ) (accept : Link 4 n → Prop)
    (U : Field (scaleIndex n (k+1))) :
    projectedAction (doubleIndex n) k (fun l => accept (halfLink l)) (shiftField n k U) =
      projectedAction n (k+1) accept U := by
  simp only [projectedAction, projectedPlaquettes, sum_filter]
  symm
  let e : Plaquette 4 (scaleIndex n (k+1)) ≃ Plaquette 4 (scaleIndex (doubleIndex n) k) :=
    Equiv.cast (congrArg (Plaquette 4) (scaleIndex_shift n k))
  apply Fintype.sum_equiv e _ _
  intro p
  have he : ((e p).1, 0) = cast (congrArg (Link 4) (scaleIndex_shift n k)) (p.1, 0) :=
    cast_plaquetteBase (scaleIndex_shift n k) p
  have hg : plaquetteAction (e p) (shiftField n k U) = plaquetteAction p U :=
    cast_plaquetteAction (scaleIndex_shift n k) U p
  rw [he, hg, projectLink_shift]

private lemma projectedPenalty_rebase (n : ℕ) (accept : Link 4 n → Prop) :
    ∀ j (V : Field n) (h : History n (j+1)),
      projectedGap n 0 accept V (rebaseHistory n j h).1 +
        projectedPenalty (doubleIndex n) (fun l => accept (halfLink l)) j
          (rebaseHistory n j h).1 (rebaseHistory n j h).2 =
        projectedPenalty n accept (j+1) V h := by
  intro j
  induction j with
  | zero => intro V h; rfl
  | succ j ih =>
    intro V h
    change projectedGap n 0 accept V (rebaseHistory n j h.2).1 +
      (projectedPenalty (doubleIndex n) (fun l => accept (halfLink l)) j
        (rebaseHistory n j h.2).1 (rebaseHistory n j h.2).2 +
          projectedGap (doubleIndex n) (j+1) (fun l => accept (halfLink l))
            (finestField (doubleIndex n) j (rebaseHistory n j h.2).2) (shiftField n (j+2) h.1)) =
      projectedPenalty n accept (j+1) V h.2 +
        projectedGap n (j+2) accept (finestField n (j+1) h.2) h.1
    rw [← add_assoc, ih, rebaseHistory_finest, projectedGap_shift]

private lemma projectedGap_le_kernelSum (n k : ℕ) (accept : Link 4 n → Prop)
    {β : ℝ} (hβ : 0 ≤ β) (V : Field (scaleIndex n k)) (U : Field (scaleIndex n (k+1))) :
    4*β * projectedGap n k accept V U ≤
      ∑ l : Link 4 (scaleIndex n k), if accept (projectLink n k l)
        then relativeKernelCost (4*β) (mean U l) (V l) else 0 := by
  rw [projectedGap, projectedLinks, sum_filter, mul_sum]
  apply sum_le_sum
  intro l _
  split_ifs
  · exact relativeKernelCost_ge (by positivity) (norm_mean_le U l) (V l)
  · simp

private lemma projectedPenalty_le_kernelFactor (n : ℕ) (accept : Link 4 n → Prop)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ j (V : Field n) (u : NoiseConfig n j),
      4*β * projectedPenalty n accept j V (fixedRootMap n j V u) ≤
        ∑ k : KernelIndex n j, if accept (kernelAnchor n j k)
          then kernelFactor n (4*β) j V k u else 0 := by
  intro j
  induction j with
  | zero =>
    intro V u
    exact projectedGap_le_kernelSum n 0 accept hβ V (rootedSection n V u)
  | succ j ih =>
    intro V u
    rw [Fintype.sum_sum_type]
    let v : NoiseConfig n j := fun i => u (.inl i)
    let P := finestField n j (fixedRootMap n j V v)
    let U := rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i => u (.inr i))
    change 4*β * (projectedPenalty n accept j V (fixedRootMap n j V v) +
      projectedGap n (j+1) accept P U) ≤
      (∑ k : KernelIndex n j, if accept (kernelAnchor n j k)
        then kernelFactor n (4*β) j V k v else 0) +
      ∑ l : Link 4 (scaleIndex n (j+1)), if accept (projectLink n (j+1) l)
        then relativeKernelCost (4*β) (mean U l) (P l) else 0
    rw [mul_add]
    exact add_le_add (ih V v) (projectedGap_le_kernelSum n (j+1) accept hβ P U)

private def factorsIn (n j : ℕ) (accept : Link 4 n → Prop) : Finset (FactorIndex n j) :=
  univ.filter (fun f => accept (factorAnchor n j f))

private lemma factorValue_nonneg (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (u : NoiseConfig n j) (f : FactorIndex n j) :
    0 ≤ factorValue n j β 4 V f u := by
  cases f with
  | inl p =>
    simp only [factorValue, SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, plaquetteAction_apply]
    exact mul_nonneg hβ (potential_bounds _).1
  | inr k =>
    exact WilsonHistoryLocalConfinement.fluctuationFactor_nonneg hβ (by norm_num) n j V (.inr k) u

private lemma action_add_penalty_le_factorsIn (n j : ℕ) (accept : Link 4 n → Prop)
    {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (u : NoiseConfig n j) :
    β * projectedAction n (j+1) accept (finestField n j (fixedRootMap n j V u)) +
      4*β * projectedPenalty n accept j V (fixedRootMap n j V u) ≤
        ∑ f ∈ factorsIn n j accept, factorValue n j β 4 V f u := by
  rw [factorsIn, sum_filter, Fintype.sum_sum_type]
  apply add_le_add _ (projectedPenalty_le_kernelFactor n accept hβ j V u)
  unfold projectedAction projectedPlaquettes
  rw [sum_filter, mul_sum]
  apply sum_le_sum
  intro p _
  change β * (if accept (projectLink n (j+1) (p.1, 0)) then
    plaquetteAction p (finestField n j (fixedRootMap n j V u)) else 0) ≤
      (if accept (projectLink n (j+1) (p.1, 0)) then
        β * plaquetteAction p (finestField n j (fixedRootMap n j V u)) else 0)
  split_ifs <;> simp

private lemma rebase_coarsest_fixedRootMap (n : ℕ) :
    ∀ j (V : Field n) (u : NoiseConfig n (j+1)),
      (rebaseHistory n j (fixedRootMap n (j+1) V u)).1 =
        rootedSection n V (fun i => u (coarsestIndex n (j+1) i)) := by
  intro j
  induction j with
  | zero => intro V u; rfl
  | succ j ih => intro V u; exact ih V (fun i => u (.inl i))

private lemma adjacentGap_le_factorsIn (n j : ℕ) (accept : Link 4 n → Prop)
    {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (u : NoiseConfig n j) (l : Link 4 n)
    (hl : accept l) :
    4*β * softGap V (rootedSection n V (fun i => u (coarsestIndex n j i))) l ≤
      ∑ f ∈ factorsIn n j accept, factorValue n j β 4 V f u := by
  let k := fun (j : ℕ) => Nat.rec (motive := fun j => KernelIndex n j) l
    (fun _ q => Sum.inl q) j
  have ha : ∀ j, kernelAnchor n j (k j) = l := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have hk : ∀ j (u : NoiseConfig n j), kernelFactor n (4*β) j V (k j) u =
      relativeKernelCost (4*β) (mean (rootedSection n V (fun i => u (coarsestIndex n j i))) l)
        (V l) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; exact ih (fun i => u (.inl i))
  have hm : (Sum.inr (k j) : FactorIndex n j) ∈ factorsIn n j accept := by
    unfold factorsIn
    apply mem_filter.mpr
    exact ⟨mem_univ _, by change accept (kernelAnchor n j (k j)); rwa [ha]⟩
  refine (relativeKernelCost_ge (by positivity : 0 ≤ 4*β) (norm_mean_le _ l) (V l)).trans ?_
  rw [← hk]
  exact single_le_sum (fun f _ => factorValue_nonneg n j hβ V u f) hm

/-- Literal factors assigned to a current root in the retained lattice metric. -/
def currentStencil (n j : ℕ) (i : RootIndex n) : Finset (FactorIndex n j) :=
  factorsIn n j (fun l => dist (halfLink (rootLink n i)) l ≤ 80)

private def historyCostMultiplier : ℝ := max 1 (localHistorySoft/4)

private lemma historyCostMultiplier_pos : 0 < historyCostMultiplier :=
  zero_lt_one.trans_le (le_max_left _ _)

private def currentPlaquetteCost : ℝ := (8/localHistoryRadius) * historyCostMultiplier

private lemma currentPlaquetteCost_one_le : 1 ≤ currentPlaquetteCost := by
  have h : (1 : ℝ) ≤ 8/localHistoryRadius := by norm_num [localHistoryRadius]
  exact h.trans (le_mul_of_one_le_right (by positivity [localHistoryRadius])
    (le_max_left 1 (localHistorySoft/4)))

/-- Local bound for the current root using its primitive curvature stencil
and the finer local history comparison. -/
def currentCost : ℝ := 1 + 1664 * 264 * currentPlaquetteCost

attribute [local irreducible] currentPlaquetteCost

lemma currentCost_pos : 0 < currentCost := by
  have h := currentPlaquetteCost_one_le
  unfold currentCost
  linarith

private lemma rebase_budget_le_factorsIn (n j : ℕ) (c : Site 4 (doubleIndex n))
    (accept : Link 4 n → Prop)
    (haccept : ∀ l : Link 4 (doubleIndex n), dist ((c, 0) : Link 4 (doubleIndex n)) l ≤ 71 →
      accept (halfLink l))
    {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (u : NoiseConfig n (j+1)) :
    β * localHistoryBudget (doubleIndex n) j c (rebaseHistory n j (fixedRootMap n (j+1) V u)) ≤
      historyCostMultiplier * ∑ f ∈ factorsIn n (j+1) accept, factorValue n (j+1) β 4 V f u := by
  let h := fixedRootMap n (j+1) V u
  let P := rebaseHistory n j h
  let a := fun l : Link 4 (doubleIndex n) => accept (halfLink l)
  let action := projectedAction n (j+2) accept (finestField n (j+1) h)
  let p := projectedPenalty (doubleIndex n) a j P.1 P.2
  let penalty := projectedPenalty n accept (j+1) V h
  have hbudget : localHistoryBudget (doubleIndex n) j c P ≤ action + localHistorySoft * p := by
    have hb := localHistoryBudget_le_projected (doubleIndex n) j c a haccept P.1 P.2
    unfold P at hb
    rw [rebaseHistory_finest, projectedAction_shift] at hb
    exact hb
  have hp : p ≤ penalty := by
    have he := projectedPenalty_rebase n accept j V h
    exact (le_add_of_nonneg_left (projectedGap_nonneg n 0 accept V P.1)).trans_eq he
  have hact : 0 ≤ action := by
    unfold action projectedAction
    exact sum_nonneg (fun p _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1)
  have hpen : 0 ≤ penalty := projectedPenalty_nonneg n accept (j+1) V h
  have hsoft : 0 ≤ localHistorySoft := by unfold localHistorySoft localHistoryYoung; positivity
  calc
    _ ≤ β * (action + localHistorySoft * p) := mul_le_mul_of_nonneg_left hbudget hβ
    _ = β*action + (localHistorySoft/4)*(4*β*p) := by ring
    _ ≤ historyCostMultiplier * (β*action + 4*β*penalty) := by
      rw [mul_add]
      apply add_le_add (le_mul_of_one_le_left (mul_nonneg hβ hact) (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left (action_add_penalty_le_factorsIn n (j+1) accept hβ V u)
      historyCostMultiplier_pos.le

attribute [local irreducible] Real.instMul in
private lemma currentPlaquette_le_stencil (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (u : NoiseConfig n j) (i : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (hp : p ∈ curvatureSupport {rootLink n i}) :
    β * plaquetteAction p (rootedSection n V (fun i => u (coarsestIndex n j i))) ≤
      currentPlaquetteCost * ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u := by
  let e := rootLink n i
  let accept := fun l : Link 4 n => dist (halfLink e) l ≤ 80
  let X := rootedSection n V (fun i => u (coarsestIndex n j i))
  let cost := ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u
  have hcost : 0 ≤ cost := sum_nonneg (fun f _ => factorValue_nonneg n j hβ V u f)
  have he := projected_curvatureSupport n e p hp
  cases j with
  | zero =>
    have hmem : (Sum.inl p : FactorIndex n 0) ∈ currentStencil n 0 i := by
      apply mem_filter.mpr
      exact ⟨mem_univ _, he.trans (by norm_num)⟩
    have hh := single_le_sum (fun f _ => factorValue_nonneg n 0 hβ V u f) hmem
    exact hh.trans (le_mul_of_one_le_left hcost currentPlaquetteCost_one_le)
  | succ j =>
    let h := fixedRootMap n (j+1) V u
    let P := rebaseHistory n j h
    have hx : P.1 = rootedSection n V (fun i => u (coarsestIndex n (j+1) i)) :=
      rebase_coarsest_fixedRootMap n j V u
    have ha (l : Link 4 (doubleIndex n)) (hl : dist ((p.1, 0) : Link 4 (doubleIndex n)) l ≤ 71) :
        accept (halfLink l) := by
      unfold accept
      have hb := (dist_halfLink_le (p.1, 0) l).trans hl
      exact (dist_triangle (halfLink e) (halfLink (p.1, 0)) (halfLink l)).trans (by linarith)
    have hb := rebase_budget_le_factorsIn n j p.1 accept ha hβ V u
    have hf := local_history_plaquette_payment (doubleIndex n) j P p
    have hdelta : 0 < localHistoryRadius := by unfold localHistoryRadius; positivity
    have hmul := mul_le_mul_of_nonneg_left hf hβ
    rw [← plaquetteAction_apply] at hmul
    rw [← hx]
    calc
      _ = localHistoryRadius⁻¹ * (β * (localHistoryRadius * plaquetteAction p P.1)) := by
        field_simp [hdelta.ne']
      _ ≤ localHistoryRadius⁻¹ * (β * (8 * localHistoryBudget (doubleIndex n) j p.1 P)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hdelta.le)
      _ = (8 / localHistoryRadius) * (β * localHistoryBudget (doubleIndex n) j p.1 P) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
        simp only [currentPlaquetteCost, currentStencil, accept, e]; ring)

/-- Every current root is paid by literal normalized history factors in a
fixed projected stencil. The coefficient is independent of depth. -/
theorem currentRoot_le_stencil (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : Field n) (u : NoiseConfig n j) (i : RootIndex n) :
    β * potential (u (coarsestIndex n j i)) ≤
      currentCost * ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u := by
  let e := rootLink n i
  let X := rootedSection n V (fun i => u (coarsestIndex n j i))
  let W := curvatureSupport {e}
  let cost := ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u
  have hroot := WilsonCurrentSourceGeometry.noiseEnergy_le_oneStepEnergy V X e
  rw [show WilsonRootNoiseBirth.noiseEnergy V X e = potential (u (coarsestIndex n j i)) from
    noiseEnergy_rootLink n V _ i] at hroot
  have h := mul_le_mul_of_nonneg_left
    (hroot.trans (WilsonCurrentSourceGeometry.oneStepEnergy_support_bound V X e)) hβ
  have hk : 4*β*softGap V X (halfLink e) ≤ cost :=
    adjacentGap_le_factorsIn n j (fun l => dist (halfLink e) l ≤ 80) hβ V u (halfLink e)
      (by simp)
  have hW : (W.card : ℝ) ≤ 264 := by
    exact_mod_cast WilsonCurrentSourceGeometry.oneStepEnergy_support_card e
  have hcost : 0 ≤ cost := sum_nonneg (fun f _ => factorValue_nonneg n j hβ V u f)
  have hP : (∑ p ∈ W, β * plaquetteAction p X) ≤ 264 * (currentPlaquetteCost * cost) := by
    calc
      _ ≤ ∑ _p ∈ W, currentPlaquetteCost * cost :=
        sum_le_sum (fun p hp => currentPlaquette_le_stencil n j hβ V u i p hp)
      _ = (W.card : ℝ) * (currentPlaquetteCost * cost) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hW
        (mul_nonneg (zero_le_one.trans currentPlaquetteCost_one_le) hcost)
  change β * potential (u (coarsestIndex n j i)) ≤ currentCost * cost
  change _ ≤ β * (1664*(∑ p ∈ W, potential (holonomy (fun i => X (linkAt p i)))) +
    4*softGap V X (halfLink e)) at h
  simp only [plaquetteAction_apply, ← mul_sum] at hP
  unfold currentCost
  linarith only [h, hk, hP]

private def siteBall (n : ℕ) (l : Link 4 n) : Finset (Site 4 n) :=
  univ.filter (fun x => dist ((x, 0) : Link 4 n) l ≤ 80)

set_option maxRecDepth 2048 in
private lemma card_siteBall_le (n : ℕ) (l : Link 4 n) : (siteBall n l).card ≤ 161^4 := by
  let stepSite (a : Fin 4 → Fin 161) : Site 4 n :=
    fun μ => l.1 μ + (((a μ).val : ℤ) - 80 : ℤ)
  have hsub : siteBall n l ⊆ univ.image stepSite := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [dist_link_eq] at h
    have hcoord (μ : Fin 4) : (x μ - l.1 μ).valMinAbs.natAbs ≤ 80 := by
      have hd := (dist_le_pi_dist (position (x, 0)) (position l) μ).trans h
      change dist (coordinateCircle n (x μ)) (coordinateCircle n (l.1 μ)) ≤ 80 at hd
      rw [dist_eq_norm, ← map_sub, norm_coordinateCircle_eq] at hd
      exact_mod_cast hd
    let b (μ : Fin 4) : ℤ := (x μ - l.1 μ).valMinAbs + 80
    have hb (μ : Fin 4) : 0 ≤ b μ ∧ b μ < 161 := by
      have hμ := hcoord μ
      dsimp [b]
      omega
    let a (μ : Fin 4) : Fin 161 := ⟨(b μ).toNat, by have h := (hb μ).2; omega⟩
    have ha : stepSite a = x := by
      funext μ
      have hz : ((a μ).val : ℤ) - 80 = (x μ - l.1 μ).valMinAbs := by
        change ((b μ).toNat : ℤ) - 80 = _
        rw [Int.toNat_of_nonneg (hb μ).1]
        simp [b]
      rw [show stepSite a μ = l.1 μ + (((a μ).val : ℤ) - 80 : ℤ) from rfl, hz, ZMod.coe_valMinAbs]
      abel
    exact mem_image.mpr ⟨a, mem_univ _, ha⟩
  exact (card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma current_root_base (n : ℕ) (i : RootIndex n) :
    (halfLink (rootLink n i)).1 = (SU2WilsonAveragedFourier.rootCellEquiv n i).1 := by
  rw [WilsonConditionalCenter.rootLink_eq_freeEdge, SU2WilsonAveragedFourier.rootCellEquiv_apply]
  rfl

/-- At most 49 current roots per site read a factor in a radius-80 stencil. -/
def currentOverlap : ℝ := 49 * 161^4

lemma currentOverlap_pos : 0 < currentOverlap := by norm_num [currentOverlap]

def currentIncidence (n j : ℕ) (f : FactorIndex n j) : ℝ :=
  ((univ.filter (fun i : RootIndex n => f ∈ currentStencil n j i)).card : ℝ)

theorem currentIncidence_le (n j : ℕ) (f : FactorIndex n j) :
    currentIncidence n j f ≤ currentOverlap := by
  let a := factorAnchor n j f
  let e := SU2WilsonAveragedFourier.rootCellEquiv n
  let T := siteBall n a ×ˢ (univ : Finset SU2WilsonAveragedFourier.FreeCell)
  have hsub : univ.filter (fun i : RootIndex n => f ∈ currentStencil n j i) ⊆
      T.map e.symm.toEmbedding := by
    intro i hi
    have h : dist (halfLink (rootLink n i)) a ≤ 80 := (mem_filter.mp (mem_filter.mp hi).2).2
    apply mem_map.mpr
    refine ⟨e i, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩,
      e.symm_apply_apply i⟩
    change dist (((e i).1, 0) : Link 4 n) a ≤ 80
    rw [← current_root_base n i]
    rw [dist_link_eq] at h ⊢
    have he : position (((halfLink (rootLink n i)).1, 0) : Link 4 n) =
        position (halfLink (rootLink n i)) := rfl
    rwa [he]
  have hc := (card_le_card hsub).trans_eq (card_map _)
  have hT : T.card ≤ 49 * 161^4 := by
    simp only [T, card_product, card_univ, SU2WilsonAveragedFourier.freeCell_card]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 49 (card_siteBall_le n a)
  unfold currentIncidence currentOverlap
  exact_mod_cast hc.trans hT

/-- The rooted coordinates read by the allocated interaction for one
current root, including the root that receives its mass term. -/
def currentSupport (n j : ℕ) (i : RootIndex n) : Finset (NoiseIndex n j) :=
  insert (coarsestIndex n j i) ((currentStencil n j i).biUnion (factorSupport n j))

private lemma origin_coarsestIndex (n : ℕ) (i : RootIndex n) :
    ∀ j, origin n j (coarsestIndex n j i) = halfLink (rootLink n i) := by
  intro j
  induction j with
  | zero =>
    change halfLink (SU2WilsonAveragedHaarFrames.freeEdge n i) = _
    rw [WilsonConditionalCenter.rootLink_eq_freeEdge]
  | succ j ih => exact ih

theorem currentSupport_radius (n j : ℕ) (i : RootIndex n) (k : NoiseIndex n j)
    (hk : k ∈ currentSupport n j i) :
    dist (origin n j k) (halfLink (rootLink n i)) ≤ 82 := by
  rcases mem_insert.mp hk with rfl | hk
  · rw [origin_coarsestIndex, dist_self]
    norm_num
  · obtain ⟨f, hf, hk⟩ := mem_biUnion.mp hk
    have hf' : dist (halfLink (rootLink n i)) (factorAnchor n j f) ≤ 80 := (mem_filter.mp hf).2
    have hl := WilsonCurrentSourceGeometry.factorSupport_anchor_distance n j f k hk
    exact (dist_triangle _ (factorAnchor n j f) _).trans (by rw [dist_comm (factorAnchor n j f)]; linarith)

def currentReserve (β : ℝ) : ℝ := β / currentCost / currentOverlap

def currentLocalCost (n j : ℕ) (β : ℝ) (V : Field n) (i : RootIndex n)
    (u : NoiseConfig n j) : ℝ :=
  (∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u)/currentOverlap -
    currentReserve β * potential (u (coarsestIndex n j i))

def currentResidualFactor (n j : ℕ) (β : ℝ) (V : Field n) (f : FactorIndex n j)
    (u : NoiseConfig n j) : ℝ :=
  (1 - currentIncidence n j f / currentOverlap) * factorValue n j β 4 V f u

theorem currentLocalCost_nonneg (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (i : RootIndex n) (u : NoiseConfig n j) : 0 ≤ currentLocalCost n j β V i u := by
  have h := mul_le_mul_of_nonneg_left (currentRoot_le_stencil n j hβ V u i)
    (inv_nonneg.mpr currentCost_pos.le)
  rw [← mul_assoc currentCost⁻¹ currentCost, inv_mul_cancel₀ currentCost_pos.ne', one_mul] at h
  unfold currentLocalCost
  apply sub_nonneg.mpr
  have he : currentReserve β * potential (u (coarsestIndex n j i)) =
      (currentCost⁻¹ * (β * potential (u (coarsestIndex n j i)))) / currentOverlap := by
    unfold currentReserve
    ring
  rw [he]
  exact div_le_div_of_nonneg_right h currentOverlap_pos.le

theorem currentResidualFactor_nonneg (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (f : FactorIndex n j) (u : NoiseConfig n j) : 0 ≤ currentResidualFactor n j β V f u := by
  unfold currentResidualFactor
  refine mul_nonneg (sub_nonneg.mpr ?_) (factorValue_nonneg n j hβ V u f)
  exact (div_le_one currentOverlap_pos).mpr (currentIncidence_le n j f)

theorem currentLocalCost_depends (n j : ℕ) (β : ℝ) (V : Field n) (i : RootIndex n) :
    WilsonLocalResponse.DependsOn (currentSupport n j i) (currentLocalCost n j β V i) := by
  intro u v huv
  have hs : (∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u) =
      ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f v := by
    apply sum_congr rfl
    intro f hf
    exact factorValue_depends n j β 4 V f u v (fun k hk =>
      huv k (mem_insert_of_mem (mem_biUnion.mpr ⟨f, hf, hk⟩)))
  rw [currentLocalCost, currentLocalCost, hs, huv _ (mem_insert_self _ _)]

theorem currentResidualFactor_depends (n j : ℕ) (β : ℝ) (V : Field n) (f : FactorIndex n j) :
    WilsonLocalResponse.DependsOn (factorSupport n j f) (currentResidualFactor n j β V f) := by
  intro u v huv
  rw [currentResidualFactor, currentResidualFactor, factorValue_depends n j β 4 V f u v huv]

/-- Exact positive allocation of the joint cost with a current reserve
whose coefficient divided by beta is independent of history depth. -/
theorem fixedCost_eq_currentAllocation (n j : ℕ) (β : ℝ) (V : Field n) (u : NoiseConfig n j) :
    fixedCost n j β 4 V u =
      currentReserve β * (∑ i : RootIndex n, potential (u (coarsestIndex n j i))) +
        (∑ i, currentLocalCost n j β V i u) +
        ∑ f, currentResidualFactor n j β V f u := by
  have h : (∑ i : RootIndex n, ∑ f ∈ currentStencil n j i, factorValue n j β 4 V f u) =
      ∑ f, currentIncidence n j f * factorValue n j β 4 V f u := by
    simp_rw [currentStencil, factorsIn, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [currentIncidence, currentStencil, factorsIn]
  simp only [fixedCost_eq_sum_factorValue, currentLocalCost, currentResidualFactor,
    sub_mul, sum_sub_distrib, ← mul_sum, ← sum_div, h]
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  ring

private lemma factorValue_aligned_zero (n j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (f : FactorIndex n j) :
    factorValue n j β 4 V f 1 = 0 := by
  cases f with
  | inl p =>
    have h := SU2WilsonAveragedRegional.referenceFamily_flat n V hV (j+1)
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
    let F (p : Plaquette 4 (scaleIndex n (j+1))) :=
      potential (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i)))
    have hf : F p = 0 := le_antisymm
      ((single_le_sum (f := F) (fun q _ => (potential_bounds _).1) (mem_univ p)).trans_eq h)
      (potential_bounds _).1
    simp only [factorValue, SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, plaquetteAction_apply]
    rw [SU2WilsonAveragedFixedRoot.fixedRootMap_one, ← SU2WilsonAveragedFixedRoot.referenceFamily_eq_finest_one]
    change β * F p = 0
    rw [hf, mul_zero]
  | inr k =>
    let H := WilsonHistoryLocalConfinement.fluctuationFactor n j β 4 V
    have hl := WilsonHistoryLocalConfinement.fluctuationFactor_nonneg hβ (by norm_num : (0 : ℝ) ≤ 4) n j V
    have hu := (WilsonHistoryLocalConfinement.sum_fluctuationFactor_bounds hβ
      (by norm_num : (0 : ℝ) < 4) n j V 1).2
    simp only [SU2WilsonAveragedRootedHistory.noisePotential, Pi.one_apply,
      SU2WilsonAssembly.Periodic.potential_one, sum_const_zero, mul_zero] at hu
    change H (.inr k) 1 = 0
    exact le_antisymm
      ((single_le_sum (f := fun f => H f 1) (fun f _ => hl f 1) (mem_univ (.inr k))).trans hu)
      (hl (.inr k) 1)

/-- The retained on-site cost together with any selected interactions of
the current-coordinate allocation. -/
def selectedCurrentCost (n j : ℕ) (β : ℝ) (V : Field n) (T : Finset (RootIndex n))
    (R : Finset (FactorIndex n j)) (u : NoiseConfig n j) : ℝ :=
  currentReserve β * (∑ i : RootIndex n, potential (u (coarsestIndex n j i))) +
    (∑ i ∈ T, currentLocalCost n j β V i u) +
    ∑ f ∈ R, currentResidualFactor n j β V f u

theorem currentReserve_pos {β : ℝ} (hβ : 0 < β) : 0 < currentReserve β :=
  div_pos (div_pos hβ currentCost_pos) currentOverlap_pos

/-- Removing any of the allocated interaction Hessians leaves a
depth-independent current mass at an aligned flat retained field. -/
theorem selectedCurrentCost_second_lower (n j : ℕ) {β : ℝ} (hβ : 0 < β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) (T : Finset (RootIndex n))
    (R : Finset (FactorIndex n j)) (A : HistoryTangent n j) :
    let F (t : ℝ) := selectedCurrentCost n j β V T R (fun i => expChart ((t • A) i))
    ContDiffAt ℝ 2 F 0 ∧ currentReserve β * (∑ i : RootIndex n, ‖A (coarsestIndex n j i)‖^2) ≤
      deriv (deriv F) 0 := by
  intro F
  let u (t : ℝ) (i : NoiseIndex n j) := expChart ((t • A) i)
  let currentPotential (t : ℝ) := ∑ i : RootIndex n, potential (u t (coarsestIndex n j i))
  have hu (t : ℝ) (k : NoiseIndex n j) : potential (u t k) = 1 - Real.cos (t * ‖A k‖) := by
    change potential (expChart ((t • A) k)) = _
    rw [potential_expChart]
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    rw [show |t| * ‖A k‖ = |t*‖A k‖| by rw [abs_mul, abs_of_nonneg (norm_nonneg _)], Real.cos_abs]
  have hψ (i : RootIndex n) :
      ContDiff ℝ 2 (fun t : ℝ => potential (u t (coarsestIndex n j i))) := by
    simp only [hu]
    fun_prop
  have hf (f : FactorIndex n j) : ContDiff ℝ 2 (fun t : ℝ => factorValue n j β 4 V f (u t)) := by
    have hc : ContDiff ℝ 2 (WilsonCurrentScoreForcing.chartFactor n j β 4 V f) :=
      (WilsonCurrentScoreRemainder.analytic_chartFactor n j β 4 V f).of_le le_top
    exact hc.comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) A).contDiff
  have hG (i : RootIndex n) : ContDiff ℝ 2 (fun t : ℝ => currentLocalCost n j β V i (u t)) :=
    ((ContDiff.sum (fun f _ => hf f)).div_const _).sub (contDiff_const.mul (hψ i))
  have hW (f : FactorIndex n j) :
      ContDiff ℝ 2 (fun t : ℝ => currentResidualFactor n j β V f (u t)) :=
    contDiff_const.mul (hf f)
  have hF : ContDiffAt ℝ 2 F 0 :=
    (((contDiff_const.mul (ContDiff.sum (fun i _ => hψ i))).add (ContDiff.sum (fun i _ => hG i))).add
      (ContDiff.sum (fun f _ => hW f))).contDiffAt
  have hu0 : u 0 = 1 := by funext i; simp [u, expChart_zero]
  have hFu (t : ℝ) : F t = selectedCurrentCost n j β V T R (u t) := rfl
  have h0 : F 0 = 0 := by
    simp [hFu, hu0, selectedCurrentCost, currentLocalCost, currentResidualFactor,
      factorValue_aligned_zero n j hβ.le V hV, SU2WilsonAssembly.Periodic.potential_one]
  have hle (t : ℝ) : currentReserve β * currentPotential t ≤ F t :=
    (le_add_of_nonneg_right (sum_nonneg (fun i (_ : i ∈ T) =>
      currentLocalCost_nonneg n j hβ.le V i (u t)))).trans
      (le_add_of_nonneg_right (sum_nonneg (fun f (_ : f ∈ R) =>
        currentResidualFactor_nonneg n j hβ.le V f (u t))))
  have hmin : IsLocalMin F 0 := Eventually.of_forall (fun t => by
    rw [h0]
    exact (mul_nonneg (currentReserve_pos hβ).le (sum_nonneg (fun _ _ => (potential_bounds _).1))).trans (hle t))
  have hr := SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hF h0 hmin.deriv_eq_zero
  have hl : Tendsto (fun t => (t^2)⁻¹ * (currentReserve β * currentPotential t))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (currentReserve β * ((∑ i : RootIndex n, ‖A (coarsestIndex n j i)‖^2) / 2))) := by
    simp only [currentPotential, sum_div, hu]
    have ht := (tendsto_finsetSum (univ : Finset (RootIndex n)) (fun i _ =>
      SU2WilsonSmallField.tendsto_one_sub_cos_mul_div_square ‖A (coarsestIndex n j i)‖)).const_mul
        (currentReserve β)
    refine (ht.mono_left (nhdsWithin_mono _ (fun t hp => ne_of_gt hp))).congr (fun t => ?_)
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  have h := le_of_tendsto_of_tendsto' hl hr (fun t =>
    mul_le_mul_of_nonneg_left (hle t) (inv_nonneg.mpr (sq_nonneg t)))
  exact ⟨hF, by linarith only [h]⟩

/-- The two exact allocations can share the cost equally. Their selected
Hessians keep mass on every root and a depth-independent coefficient
on the current roots. -/
theorem combinedSelection_second_lower (n j : ℕ) {β : ℝ} (hβ : 0 < β) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (RootIndex n)) (R : Finset (FactorIndex n j))
    (Q : Finset (Site 4 n)) (W : Finset (FactorIndex n j)) (A : HistoryTangent n j) :
    let u (t : ℝ) (i : NoiseIndex n j) := expChart ((t • A) i)
    let F (t : ℝ) :=
      (selectedCurrentCost n j β V T R (u t) +
        WilsonHistoryRegionalAllocation.selectedCost n j β V Q W (u t)) / 2
    currentReserve β / 2 * (∑ i : RootIndex n, ‖A (coarsestIndex n j i)‖^2) +
        WilsonHistoryRegionalAllocation.reserve n j β / 2 * SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv F) 0 := by
  intro u F
  obtain ⟨hc, hcur⟩ := selectedCurrentCost_second_lower n j hβ V hV T R A
  obtain ⟨hg, hall⟩ := WilsonHistoryRegionalAllocation.regionalBoxes_second_lower hβ n j V Q W A
  have he : F = fun t =>
      (1/2 : ℝ) * (selectedCurrentCost n j β V T R (u t) +
        WilsonHistoryRegionalAllocation.selectedCost n j β V Q W (u t)) := by
    funext t
    change (_ + _) / 2 = (1/2 : ℝ) * (_ + _)
    ring
  rw [he, SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,
    SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt hc hg]
  linarith only [hcur, hall]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentCostAllocation
