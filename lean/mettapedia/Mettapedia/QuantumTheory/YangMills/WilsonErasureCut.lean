/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonErasureDetour
import Mettapedia.QuantumTheory.YangMills.WilsonErasureReference
import Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
import Mettapedia.Analysis.PolynomialCutoff

/-!
# Physical cutoff fibers on even Wilson roots

Each physical face reads varied roots at only one base site. A forward
translated face detects each even root independently of the other free
roots. Keeping these faces restricts the diameter of the actual cut
fiber, without a lower bound on its normalizing integral.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Quaternion InnerProductSpace Topology
open Finset MeasureTheory

open Mettapedia.QuantumTheory.YangMills.WilsonErasureDetour (Parity)

namespace Mettapedia.QuantumTheory.YangMills.WilsonErasureCut

private def parityStep (d : Fin 4) : Parity := fun i ↦ if i = d then 1 else 0

private def active (x : Parity) (d : Fin 4) : Prop :=
  ∃ k : Fin 4, d < k ∧ x = parityStep k

private instance (x : Parity) (d : Fin 4) : Decidable (active x d) := by
  unfold active
  infer_instance

private def offset (μ ν : Fin 4) : Fin 4 → Option (Fin 4) := ![none, some μ, some ν, none]

private def direction (μ ν : Fin 4) : Fin 4 → Fin 4 := ![μ, ν, μ, ν]

private def parityBase (x : Parity) (μ ν : Fin 4) (i : Fin 4) : Parity :=
  match offset μ ν i with
  | none => x
  | some k => x + parityStep k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem shared_offset : ∀ (x : Parity) (μ ν i j : Fin 4), μ < ν →
    active (parityBase x μ ν i) (direction μ ν i) → active (parityBase x μ ν j) (direction μ ν j) →
    offset μ ν i = offset μ ν j := by
  decide +kernel


open Mettapedia.QuantumTheory.YangMills.StrongCouplingCrossing
open Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
open Mettapedia.QuantumTheory.YangMills.WilsonErasureDetour (parityProfile)
open Mettapedia.QuantumTheory.YangMills.WilsonErasureReference
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional (rootLink rootLink_injective rootSupport mem_rootSupport rootedSection_depends)
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
  (extendNoise extendNoise_index rootedSection_eq_extendNoise)
open Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge (IsTree referenceLift)
open Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock (Field)
open Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockPilot (SU2)
open Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

private theorem profile_double {n : ℕ} (x : Site 4 n) : parityProfile (doubleSite x) = 0 := by
  funext i
  simp only [parityProfile, doubleSite, doubleCoordinate_apply, Pi.zero_apply, Nat.cast_mul, map_mul, map_natCast]
  rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

private theorem profile_step {n : ℕ} (x : Site 4 (doubleIndex n)) (d : Fin 4) :
    parityProfile (x + StrongCouplingCrossing.step d) = parityProfile x + parityStep d := by
  funext i
  by_cases h : i = d <;> simp [parityProfile, parityStep, StrongCouplingCrossing.step, h]

private theorem root_active {n : ℕ} (S : Finset (Plaquette 4 n)) {i : RootIndex n}
    (hi : i ∈ evenRoots S) : active (parityProfile (rootLink n i).1) (rootLink n i).2 := by
  obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hi
  change evenRoot p = i at hp
  rw [← hp]
  change active (parityProfile (doubleSite p.1 + StrongCouplingCrossing.step p.2.val.2)) p.2.val.1
  exact ⟨p.2.val.2, p.2.prop, by rw [profile_step, profile_double, zero_add]⟩

theorem actual_face_support {n : ℕ} (S : Finset (Plaquette 4 n)) (p : Plaquette 4 (doubleIndex n))
    (i j : Fin 4) (r t : RootIndex n) (hr : r ∈ evenRoots S) (ht : t ∈ evenRoots S)
    (hi : rootLink n r = linkAt p i) (hj : rootLink n t = linkAt p j) :
    (linkAt p i).1 = (linkAt p j).1 := by
  let μ := p.2.val.1
  let ν := p.2.val.2
  let site (o : Option (Fin 4)) : Site 4 (doubleIndex n) :=
    match o with | none => p.1 | some d => p.1 + StrongCouplingCrossing.step d
  have hsite (k : Fin 4) : (linkAt p k).1 = site (offset μ ν k) := by fin_cases k <;> rfl
  have hdir (k : Fin 4) : (linkAt p k).2 = direction μ ν k := by fin_cases k <;> rfl
  have hprof (k : Fin 4) : parityProfile (linkAt p k).1 = parityBase (parityProfile p.1) μ ν k := by
    rw [hsite]
    cases h : offset μ ν k <;> simp [parityBase, site, h, profile_step]
  have ha := root_active S hr
  have hb := root_active S ht
  rw [hi, hprof, hdir] at ha
  rw [hj, hprof, hdir] at hb
  rw [hsite, hsite, shared_offset (parityProfile p.1) μ ν i j p.2.prop ha hb]


theorem card_at_base {n : ℕ} (S : Finset (Plaquette 4 n)) (x : Site 4 (doubleIndex n)) :
    ((evenRoots S).filter (fun i ↦ (rootLink n i).1 = x)).card ≤ 3 := by
  classical
  let D := (evenRoots S).filter (fun i ↦ (rootLink n i).1 = x)
  have hdir (i : D) : ((rootLink n i).2).val < 3 := by
    have hi := (Finset.mem_filter.mp i.prop).1
    obtain ⟨k, hk, _⟩ := root_active S hi
    change ((rootLink n i).2).val < k.val at hk
    have hlt := k.isLt
    omega
  let f (i : D) : Fin 3 := ⟨(rootLink n i).2.val, hdir i⟩
  have hf : Function.Injective f := by
    intro i j h
    have hd := congrArg (fun k : Fin 3 ↦ k.val) h
    change (rootLink n i).2.val = (rootLink n j).2.val at hd
    apply Subtype.ext
    apply rootLink_injective n
    exact Prod.ext ((Finset.mem_filter.mp i.prop).2.trans (Finset.mem_filter.mp j.prop).2.symm)
      (Fin.ext hd)
  simpa only [D, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A physical face translated from its even seed in the transverse direction. -/
def guardFace {n : ℕ} (p : Plaquette 4 n) : Plaquette 4 (doubleIndex n) :=
  ((rootLink n (evenRoot p)).1, p.2)

private theorem guard_slot : ∀ (μ ν k : Fin 4), μ < ν →
    active (parityBase (parityStep ν) μ ν k) (direction μ ν k) → k = 0 := by
  decide +kernel

private theorem guard_link_zero {n : ℕ} (p : Plaquette 4 n) :
    linkAt (guardFace p) 0 = rootLink n (evenRoot p) := rfl

theorem guard_off_seed {n : ℕ} (p : Plaquette 4 n) :
    parityProfile (guardFace p).1 ≠ 0 := by
  change parityProfile (doubleSite p.1 + StrongCouplingCrossing.step p.2.val.2) ≠ 0
  rw [profile_step, profile_double, zero_add]
  intro h
  have hcoord := congrFun h p.2.val.2
  simp [parityStep] at hcoord

/-- Only the guarded root can be read by its guard, even on the full mask. -/
theorem guard_only_root {n : ℕ} (S : Finset (Plaquette 4 n)) (p : Plaquette 4 n)
    (k : Fin 4) {i : RootIndex n} (hi : i ∈ evenRoots S)
    (he : rootLink n i = linkAt (guardFace p) k) :
    k = 0 ∧ i = evenRoot p := by
  let μ := p.2.val.1
  let ν := p.2.val.2
  have hprof : parityProfile (guardFace p).1 = parityStep ν := by
    change parityProfile (doubleSite p.1 + StrongCouplingCrossing.step ν) = _
    rw [profile_step, profile_double, zero_add]
  have hkprof : parityProfile (linkAt (guardFace p) k).1 =
      parityBase (parityStep ν) μ ν k := by
    have hplane : (guardFace p).2 = p.2 := rfl
    fin_cases k <;> simp [linkAt, parityBase, offset, hprof, profile_step, hplane, μ, ν]
  have hdir : (linkAt (guardFace p) k).2 = direction μ ν k := by
    fin_cases k <;> rfl
  have ha := root_active S hi
  rw [he, hkprof, hdir] at ha
  have hzero := guard_slot μ ν k p.2.prop ha
  exact ⟨hzero, rootLink_injective n (he.trans (by rw [hzero, guard_link_zero]))⟩

/-- The rooted field on the same exterior and retained links as the sample. -/
private abbrev cutField {n : ℕ} (S : Finset (Plaquette 4 n)) (V : Field n)
    (y : RootConfig n) (u : evenRoots S → SU2) : Field (doubleIndex n) :=
  rootedSection n V (Function.updateFinset y (evenRoots S) u)

private theorem guard_unchanged_slot {n : ℕ} (S : Finset (Plaquette 4 n)) (p : Plaquette 4 n)
    (V : Field n) (y : RootConfig n) (u w : evenRoots S → SU2)
    (k : Fin 4) (hk : k ≠ 0) :
    cutField S V y u (linkAt (guardFace p) k) =
      cutField S V y w (linkAt (guardFace p) k) := by
  apply rootedSection_depends
  intro i hi
  have ho : i ∉ evenRoots S := fun h ↦ hk
    (guard_only_root S p k h ((mem_rootSupport n _ _).mp hi)).1
  simp [Function.updateFinset, ho]

private theorem even_root_displacement {n : ℕ} (p : Plaquette 4 n) (V : Field n)
    (u w : RootConfig n) :
    let e := rootLink n (evenRoot p)
    ‖quaternion (rootedSection n V u e) - quaternion (rootedSection n V w e)‖ =
      ‖quaternion (u (evenRoot p)) - quaternion (w (evenRoot p))‖ := by
  intro e
  have h (v : RootConfig n) : extendNoise n v e = v (evenRoot p) := by
    have hv (i : RootIndex n) : extendNoise n v (rootLink n i) = v i := by
      cases i with
      | inl i => exact extendNoise_index n v (.inl (.inr i))
      | inr i =>
        change extendNoise n v (blockIndexEquiv 4 n (.inr i.val)) = v (.inr i)
        simp only [extendNoise_index, dite_eq_right i.property]
    exact hv _
  rw [rootedSection_eq_extendNoise, rootedSection_eq_extendNoise]
  simp only [Pi.mul_apply, h]
  simpa only [one_mul] using WilsonCutoffHolonomy.norm_quaternion_mul_sub_mul 1
    (u (evenRoot p)) (w (evenRoot p)) (referenceLift V e)

/-- The guard holonomy detects a full chord, with the unchanged edge word
on its right. This holds for any two samples on the same exterior. -/
theorem guard_chord_eq {n : ℕ} {S : Finset (Plaquette 4 n)} {p : Plaquette 4 n}
    (hp : p ∈ S) (V : Field n) (y : RootConfig n) (u w : evenRoots S → SU2) :
    let g := guardFace p
    let r : evenRoots S := ⟨evenRoot p, Finset.mem_map.mpr ⟨p, hp, rfl⟩⟩
    ‖quaternion (holonomy (fun k ↦ cutField S V y u (linkAt g k))) -
      quaternion (holonomy (fun k ↦ cutField S V y w (linkAt g k)))‖ =
      ‖quaternion (u r) - quaternion (w r)‖ := by
  intro g r
  simp only [holonomy]
  rw [guard_unchanged_slot S p V y u w 1 (by decide),
    guard_unchanged_slot S p V y u w 2 (by decide),
    guard_unchanged_slot S p V y u w 3 (by decide)]
  simp only [mul_assoc]
  have h := WilsonCutoffHolonomy.norm_quaternion_mul_sub_mul 1
    (cutField S V y u (linkAt g 0)) (cutField S V y w (linkAt g 0))
    (cutField S V y w (linkAt g 1) *
      ((cutField S V y w (linkAt g 2))⁻¹ * (cutField S V y w (linkAt g 3))⁻¹))
  simp only [one_mul] at h
  rw [h, show linkAt g 0 = rootLink n (evenRoot p) from guard_link_zero p,
    even_root_displacement]
  have hr : evenRoot p ∈ evenRoots S := Finset.mem_map.mpr ⟨p, hp, rfl⟩
  simp only [Function.updateFinset, dite_eq_left hr, r]

/-- The physical cutoff on one plaquette of the current field. -/
def faceCut {n : ℕ} (θ : ℝ) (p : Plaquette 4 (doubleIndex n))
    (U : Field (doubleIndex n)) : ℝ :=
  Mettapedia.Analysis.PolynomialCutoff.cutoff
    ((4 * ‖quaternion (holonomy (fun k ↦ U (linkAt p k))) - 1‖ ^ 2 - θ ^ 2) / (3 * θ ^ 2))

/-- The kept product of physical good-face cutoffs. -/
def keptCut {n : ℕ} (θ : ℝ) (G : Finset (Plaquette 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : ℝ :=
  ∏ p ∈ G, faceCut θ p U

private theorem chord_lt_of_cut_pos {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (p : Plaquette 4 (doubleIndex n)) (U : Field (doubleIndex n))
    (h : 0 < faceCut θ p U) :
    ‖quaternion (holonomy (fun k ↦ U (linkAt p k))) - 1‖ < θ := by
  by_contra! hle
  have hs := pow_le_pow_left₀ hθ.le hle 2
  have hθsq : 0 < 3 * θ ^ 2 := by positivity
  have hcut : 1 ≤ (4 * ‖quaternion (holonomy (fun k ↦ U (linkAt p k))) - 1‖ ^ 2 -
      θ ^ 2) / (3 * θ ^ 2) := (le_div_iff₀ hθsq).2 (by linarith)
  rw [faceCut, Mettapedia.Analysis.PolynomialCutoff.cutoff_of_one_le hcut] at h
  exact lt_irrefl _ h

private theorem faceCut_pos_of_keptCut_pos {n : ℕ} {θ : ℝ}
    {G : Finset (Plaquette 4 (doubleIndex n))} {U : Field (doubleIndex n)}
    (hU : 0 < keptCut θ G U) {p : Plaquette 4 (doubleIndex n)} (hp : p ∈ G) :
    0 < faceCut θ p U := by
  have hn : 0 ≤ faceCut θ p U := Mettapedia.Analysis.PolynomialCutoff.cutoff_bounds _ |>.1
  exact lt_of_le_of_ne hn (fun h ↦ (Finset.prod_eq_zero hp h.symm).not_gt hU)

/-- Each kept guard gives a strict diameter bound in its root, regardless
of how much Haar measure remains at that exterior. -/
theorem cut_root_chord_lt {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {S : Finset (Plaquette 4 n)} {G : Finset (Plaquette 4 (doubleIndex n))}
    (hG : ∀ p ∈ S, guardFace p ∈ G) (V : Field n) (y : RootConfig n)
    (u w : evenRoots S → SU2)
    (hu : 0 < keptCut θ G (cutField S V y u))
    (hw : 0 < keptCut θ G (cutField S V y w)) (i : evenRoots S) :
    ‖quaternion (u i) - quaternion (w i)‖ < 2 * θ := by
  obtain ⟨p, hp, he⟩ := Finset.mem_map.mp i.prop
  have hi : (⟨evenRoot p, Finset.mem_map.mpr ⟨p, hp, rfl⟩⟩ : evenRoots S) = i :=
    Subtype.ext he
  have hg := guard_chord_eq hp V y u w
  dsimp only at hg
  rw [hi] at hg
  rw [← hg]
  apply (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans_lt
  rw [norm_sub_rev (1 : ℍ)]
  have hu' := chord_lt_of_cut_pos hθ _ _ (faceCut_pos_of_keptCut_pos hu (hG p hp))
  have hw' := chord_lt_of_cut_pos hθ _ _ (faceCut_pos_of_keptCut_pos hw (hG p hp))
  linarith only [hu', hw']

/-- Each product group holds the root coordinates at a single physical site. -/
def replaceGroup {n : ℕ} {S : Finset (Plaquette 4 n)} (x : Site 4 (doubleIndex n))
    (w u : evenRoots S → SU2) : evenRoots S → SU2 :=
  fun i ↦ if (rootLink n i).1 = x then u i else w i

/-- The base of the free roots read by a face, or the face base if it is fixed. -/
def faceGroup {n : ℕ} (S : Finset (Plaquette 4 n)) (p : Plaquette 4 (doubleIndex n)) :
    Site 4 (doubleIndex n) :=
  if h : ∃ i ∈ evenRoots S, rootLink n i ∈ support p then
    (rootLink n (Classical.choose h)).1
  else p.1

private theorem base_eq_faceGroup {n : ℕ} {S : Finset (Plaquette 4 n)}
    {p : Plaquette 4 (doubleIndex n)} {i : RootIndex n} (hi : i ∈ evenRoots S)
    (he : rootLink n i ∈ support p) : (rootLink n i).1 = faceGroup S p := by
  let h : ∃ j ∈ evenRoots S, rootLink n j ∈ support p := ⟨i, hi, he⟩
  rw [faceGroup, dite_eq_left h]
  obtain ⟨k, _, hk⟩ := mem_image.mp he
  obtain ⟨l, _, hl⟩ := mem_image.mp (Classical.choose_spec h).2
  exact (congrArg Prod.fst hk).symm.trans (actual_face_support S p k l i _
    hi (Classical.choose_spec h).1 hk.symm hl.symm |>.trans (congrArg Prod.fst hl))

private theorem holonomy_eq_of_agree_group {n : ℕ} (S : Finset (Plaquette 4 n))
    (V : Field n) (y : RootConfig n) (p : Plaquette 4 (doubleIndex n))
    (w u : evenRoots S → SU2)
    (hgroup : ∀ i : evenRoots S, (rootLink n (i : RootIndex n)).1 = faceGroup S p → w i = u i) :
    holonomy (fun k ↦ cutField S V y w (linkAt p k)) =
      holonomy (fun k ↦ cutField S V y u (linkAt p k)) := by
  refine congrArg holonomy ?_
  funext k
  apply rootedSection_depends
  intro i hi
  by_cases h : i ∈ evenRoots S
  · have he : rootLink n i ∈ support p :=
      mem_image.mpr ⟨k, mem_univ _, ((mem_rootSupport n _ _).mp hi).symm⟩
    simpa only [Function.updateFinset, dite_eq_left h] using hgroup ⟨i, h⟩ (base_eq_faceGroup h he)
  · simp [Function.updateFinset, h]

private theorem faceCut_replaceGroup {n : ℕ} (θ : ℝ) (S : Finset (Plaquette 4 n))
    (V : Field n) (y : RootConfig n) (p : Plaquette 4 (doubleIndex n))
    (w u : evenRoots S → SU2) :
    faceCut θ p (cutField S V y (replaceGroup (faceGroup S p) w u)) =
      faceCut θ p (cutField S V y u) := by
  have hh := holonomy_eq_of_agree_group S V y p (replaceGroup (faceGroup S p) w u) u
    (fun i hi ↦ by simp [replaceGroup, hi])
  simp only [faceCut, hh]

/-- The bare Wilson action has zero mixed increment between distinct base
groups. In the joint law such increments come from the outgoing kernel. -/
theorem action_replace_two_groups {n : ℕ} (S : Finset (Plaquette 4 n)) (V : Field n)
    (y : RootConfig n) (w u : evenRoots S → SU2) {x z : Site 4 (doubleIndex n)} (hne : x ≠ z) :
    let E (v : evenRoots S → SU2) :=
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (cutField S V y v)
    E (replaceGroup z (replaceGroup x w u) u) + E w =
      E (replaceGroup x w u) + E (replaceGroup z w u) := by
  intro E
  dsimp only [E]
  simp_rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  let H (v : evenRoots S → SU2) := holonomy (fun k ↦ cutField S V y v (linkAt p k))
  change SU2WilsonBlockIntegration.potential (H (replaceGroup z (replaceGroup x w u) u)) +
      SU2WilsonBlockIntegration.potential (H w) =
    SU2WilsonBlockIntegration.potential (H (replaceGroup x w u)) +
      SU2WilsonBlockIntegration.potential (H (replaceGroup z w u))
  by_cases hx : faceGroup S p = x
  · have h₁ : H (replaceGroup z (replaceGroup x w u) u) = H (replaceGroup x w u) := by
      apply holonomy_eq_of_agree_group
      intro i hi
      simp [replaceGroup, hi, hx, hne]
    have h₂ : H (replaceGroup z w u) = H w := by
      apply holonomy_eq_of_agree_group
      intro i hi
      simp [replaceGroup, hi, hx, hne]
    rw [h₁, h₂]
  · have h₁ : H (replaceGroup z (replaceGroup x w u) u) = H (replaceGroup z w u) := by
      apply holonomy_eq_of_agree_group
      intro i hi
      simp [replaceGroup, hi, hx]
    have h₂ : H (replaceGroup x w u) = H w := by
      apply holonomy_eq_of_agree_group
      intro i hi
      simp [replaceGroup, hi, hx]
    rw [h₁, h₂, add_comm]

/-- The literal cutoff product factorizes by the base of the roots it
reads. Exterior-only factors may be assigned at their physical bases. -/
theorem keptCut_eq_group_prod {n : ℕ} (θ : ℝ) (S : Finset (Plaquette 4 n))
    (G : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (y : RootConfig n)
    (w u : evenRoots S → SU2) :
    keptCut θ G (cutField S V y u) =
      ∏ x : Site 4 (doubleIndex n), ∏ p ∈ G.filter (fun p ↦ faceGroup S p = x),
        faceCut θ p (cutField S V y (replaceGroup x w u)) := by
  rw [keptCut, ← Finset.prod_fiberwise_of_maps_to (g := faceGroup S)
    (s := G) (t := univ) (fun p _ ↦ mem_univ (faceGroup S p)) (fun p ↦ faceCut θ p (cutField S V y u))]
  apply prod_congr rfl
  intro x _
  apply prod_congr rfl
  intro p hp
  rw [← (mem_filter.mp hp).2, faceCut_replaceGroup]

/-- The type of roots carried by one group of the physical cutoff product. -/
abbrev GroupRoot {n : ℕ} (S : Finset (Plaquette 4 n)) (x : Site 4 (doubleIndex n)) :=
  {i : evenRoots S // (rootLink n (i : RootIndex n)).1 = x}

theorem card_groupRoot {n : ℕ} (S : Finset (Plaquette 4 n)) (x : Site 4 (doubleIndex n)) :
    Fintype.card (GroupRoot S x) ≤ 3 := by
  let e : GroupRoot S x ≃ {i // i ∈ (evenRoots S).filter (fun i ↦ (rootLink n i).1 = x)} :=
    { toFun := fun i ↦ ⟨i.1.1, mem_filter.mpr ⟨i.1.2, i.2⟩⟩
      invFun := fun i ↦ ⟨⟨i.1, (mem_filter.mp i.2).1⟩, (mem_filter.mp i.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact card_at_base S x

/-- Recombine the site variables in the original rooted coordinates. -/
def fromGroups {n : ℕ} (S : Finset (Plaquette 4 n)) :
    ((x : Site 4 (doubleIndex n)) → GroupRoot S x → SU2) ≃ᵐ (evenRoots S → SU2) :=
  (MeasurableEquiv.piCurry (fun _ _ ↦ SU2)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : evenRoots S ↦ SU2)
      (Equiv.sigmaFiberEquiv (fun i : evenRoots S ↦ (rootLink n (i : RootIndex n)).1)))

/-- Disintegrating the literal Haar measure into the site groups introduces
no Jacobian or extra weight. The cut product is handled separately. -/
theorem measurePreserving_fromGroups {n : ℕ} (S : Finset (Plaquette 4 n)) :
    MeasurePreserving (fromGroups S)
      (Measure.pi fun x ↦ Measure.pi fun _ : GroupRoot S x ↦ (volume : Measure SU2))
      (Measure.pi fun _ : evenRoots S ↦ (volume : Measure SU2)) := by
  let u := (MeasurableEquiv.piCurry (fun (x : Site 4 (doubleIndex n)) (_ : GroupRoot S x) ↦ SU2)).symm
  have hu : MeasurePreserving u
      (Measure.pi fun x ↦ Measure.pi fun _ : GroupRoot S x ↦ (volume : Measure SU2))
      (Measure.pi fun _ : Σ x, GroupRoot S x ↦ (volume : Measure SU2)) := by
    refine ⟨u.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have he : u ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun x ↦ Set.univ.pi (fun i ↦ s ⟨x, i⟩)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        u, MeasurableEquiv.coe_piCurry_symm]
      exact ⟨fun h x i ↦ h ⟨x, i⟩, fun h p ↦ h p.1 p.2⟩
    rw [he, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma fun p ↦ (volume : Measure SU2) (s p)).symm
  exact (measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure SU2))
    (Equiv.sigmaFiberEquiv (fun i : evenRoots S ↦ (rootLink n (i : RootIndex n)).1))).comp hu

private theorem continuous_keptCut {n : ℕ} (θ : ℝ)
    (G : Finset (Plaquette 4 (doubleIndex n))) :
    Continuous (keptCut θ G) := by
  unfold keptCut
  apply continuous_finsetProd
  intro p _
  apply Mettapedia.Analysis.PolynomialCutoff.contDiff_cutoff.continuous.comp
  unfold holonomy
  fun_prop

/-- Compare two marked Wilson integrals on exactly the same physical cut.
The matched trial factor, the cutoff and the common mark all remain in
the formula. The relative log bound is required only where the cutoff
is positive. -/
theorem actual_cut_integral_bounds (n h j k : ℕ) (β₀ β' t θ a : ℝ)
    (V : Field n) (T G : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Plaquette 4 n))
    (y : RootConfig n) (w : evenRoots S → SU2) (B : C((evenRoots S → SU2), ℝ))
    (hB : ∀ u, 0 ≤ B u) :
    let D := evenRoots S
    let A := WilsonRegionalMinimum.regionalSource n k (4 * β₀) β' t
      (WilsonRegionalMinimum.wilsonPrefix n h β₀) V T D y
    let R := WilsonMatchedCollar.referenceRegionalWeight n j k (4 * β₀) β' t V T D y
    let J (u : D → SU2) := keptCut θ G (cutField S V y u)
    let q := A w / R w
    (∀ u, 0 < J u → |Real.log (A u / R u) - Real.log q| ≤ a) →
    Real.exp (-a) * q * (∫ u, R u * J u * B u) ≤ (∫ u, A u * J u * B u) ∧
      (∫ u, A u * J u * B u) ≤ Real.exp a * q * (∫ u, R u * J u * B u) := by
  intro D A R J q hlog
  have hA := WilsonRegionalMinimum.regionalSource_pos n k (4 * β₀) β' t
    (WilsonRegionalMinimum.wilsonPrefix n h β₀) (WilsonRegionalMinimum.wilsonPrefix_pos n h β₀)
    V T D y
  have hR := WilsonMatchedCollar.referenceRegionalWeight_pos n j k (4 * β₀) β' t V T D y
  have hq : 0 < q := div_pos (hA w) (hR w)
  have hJ : Continuous J := (continuous_keptCut θ G).comp
    ((SU2WilsonAveragedRooted.continuous_rootedSection n V).comp
      (WilsonPinnedIntegral.continuous_updateFinset y D))
  have hJ0 (u : D → SU2) : 0 ≤ J u :=
    Finset.prod_nonneg fun _ _ ↦ Mettapedia.Analysis.PolynomialCutoff.cutoff_bounds _ |>.1
  have hpoint (u : D → SU2) :
      Real.exp (-a) * q * (R u * J u) ≤ A u * J u ∧
        A u * J u ≤ Real.exp a * q * (R u * J u) := by
    rcases (hJ0 u).eq_or_lt with hz | hp
    · simp [← hz]
    have hAr : 0 < A u / R u := div_pos (hA u) (hR u)
    have he (c : ℝ) : Real.exp (c + Real.log q) = Real.exp c * q := by
      rw [Real.exp_add, Real.exp_log hq]
    have h := abs_le.mp (hlog u hp)
    have hlo : Real.exp (-a) * q ≤ A u / R u := by
      rw [← he, ← Real.exp_log hAr, Real.exp_le_exp]
      linarith only [h.1]
    have hhi : A u / R u ≤ Real.exp a * q := by
      rw [← he, ← Real.exp_log hAr, Real.exp_le_exp]
      linarith only [h.2]
    constructor
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (hR u)).mp hlo) (hJ0 u)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hR u)).mp hhi) (hJ0 u)
  have hiA : Integrable (fun u ↦ A u * J u * B u) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      ((A.continuous.mul hJ).mul B.continuous)
  have hiR : Integrable (fun u ↦ R u * J u * B u) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      ((R.continuous.mul hJ).mul B.continuous)
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hiR.const_mul _) hiA (fun u ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpoint u).1 (hB u)),
    integral_mono hiA (hiR.const_mul _) (fun u ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpoint u).2 (hB u))⟩

open SU2WilsonAveragedKernel (pairing)
open SU2WilsonAveragedClassical (relativeKernelCost)
open SU2WilsonAveragedHessian (radialZ radialMean hasDerivAt_log_radialZ)
open SU2WilsonAveragedNormalizer (radial_coefficient_le_sixteen relativeKernelCost_eq)

private theorem radial_secant {s x y : ℝ} (hs : 0 ≤ s) (hx : 1 / 2 ≤ x) (hxy : x ≤ y) :
    (s - 16) * (y - x) ≤ Real.log (radialZ s y) - Real.log (radialZ s x) := by
  let f (z : ℝ) := Real.log (radialZ s z) - (s - 16) * z
  have hd (z : ℝ) : HasDerivAt f (s * radialMean s z - (s - 16)) z := by
    convert! (hasDerivAt_log_radialZ s z).sub ((hasDerivAt_id z).const_mul (s - 16)) using 1
    simp only [mul_one]
  have hm : MonotoneOn f (Set.Icc x y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun z ↦ (hd z).continuousAt)).continuousOn
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) (by
        intro z hz
        rw [(hd z).deriv]
        have hc := radial_coefficient_le_sixteen hs (hx.trans (interior_subset hz).1)
        linarith only [hc])
  have hh := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  dsimp only [f] at hh
  linarith only [hh]

private theorem radial_midpoint (s x y : ℝ) :
    2 * Real.log (radialZ s ((x + y) / 2)) ≤
      Real.log (radialZ s x) + Real.log (radialZ s y) := by
  have hv := WilsonKernelConditionalCoercivity.kernelCost_line_convex s (0 : ℍ) (1 : ℍ) 1
  have hc := @hv.2 x (Set.mem_univ x) y (Set.mem_univ y) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_add, smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 by ring] at hc
  have he (r : ℝ) : relativeKernelCost s (r • (1 : ℍ)) 1 =
      Real.log (radialZ s r) - s * r - (Real.log (radialZ s 1) - s) := by
    unfold relativeKernelCost SU2WilsonAveragedKernel.rho radialZ
    rw [Real.log_div (SU2WilsonAveragedKernel.weight_pos _ _ _).ne'
      (SU2WilsonAveragedKernel.Z_pos _ _).ne',
      Real.log_div (SU2WilsonAveragedKernel.weight_pos _ _ _).ne'
      (SU2WilsonAveragedKernel.Z_pos _ _).ne']
    simp [SU2WilsonAveragedKernel.weight, pairing, quaternion_one, Quaternion.inner_def]
    ring
  simp only [he] at hc
  linarith only [hc]

private theorem shifted_mean_norm_sq (q : ℍ) (hq : ‖q‖ = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    ‖(1 - a) • (1 : ℍ) + a • q‖ ^ 2 = 1 - 2 * a * (1 - a) * (1 - q.re) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_one, hq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha₁), abs_of_nonneg ha,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Quaternion.inner_def, one_mul, Quaternion.re_star]
  ring

/-- Two equally rotated paths in one averaged row give a nonzero
interaction from the normalized kernel. The result holds for every
target, since the angular term is affine in the row mean. -/
theorem two_path_mixed_cost (s : ℝ) (hs : 32 ≤ s) (q : ℍ) (hq : ‖q‖ = 1)
    (hc : 0 ≤ q.re) (hc₁ : q.re ≤ 1) (v : SU2) :
    let q₁ : ℍ := (1 - 1 / 16 : ℝ) • (1 : ℍ) + (1 / 16 : ℝ) • q
    let q₂ : ℍ := (1 - 1 / 8 : ℝ) • (1 : ℍ) + (1 / 8 : ℝ) • q
    s * (1 - q.re) / 512 ≤ relativeKernelCost s q₂ v + relativeKernelCost s 1 v -
      2 * relativeKernelCost s q₁ v := by
  intro q₁ q₂
  let r₁ := ‖q₁‖
  let r₂ := ‖q₂‖
  let c := q.re
  have h₁ : r₁ ^ 2 = 1 - (30 / 256) * (1 - c) := by
    dsimp only [r₁, q₁, c]
    rw [shifted_mean_norm_sq q hq (by norm_num) (by norm_num)]
    ring
  have h₂ : r₂ ^ 2 = 1 - (56 / 256) * (1 - c) := by
    dsimp only [r₂, q₂, c]
    rw [shifted_mean_norm_sq q hq (by norm_num) (by norm_num)]
    ring
  have hr₁ : 0 ≤ r₁ := norm_nonneg _
  have hr₂ : 0 ≤ r₂ := norm_nonneg _
  have hr₁u : r₁ ≤ 1 := by nlinarith only [h₁, hr₁, hc₁]
  have hr₂u : r₂ ≤ 1 := by nlinarith only [h₂, hr₂, hc₁]
  have hr₁l : 1 / 2 ≤ r₁ := by nlinarith only [h₁, hr₁, hc]
  have hp : 0 ≤ (7 / 8 : ℝ) + c / 8 := by linarith only [hc]
  have hx : r₂ ^ 2 - ((7 / 8 : ℝ) + c / 8) ^ 2 = (1 - c ^ 2) / 64 := by
    rw [h₂]
    ring
  have hcu : c ≤ 1 := hc₁
  have hcl : 0 ≤ c := hc
  have hc2 : 0 ≤ 1 - c ^ 2 := by nlinarith only [mul_nonneg hcl (sub_nonneg.mpr hcu), hcu]
  have hrp : (7 / 8 : ℝ) + c / 8 ≤ r₂ := by nlinarith only [hx, hp, hc2, hr₂]
  have hfac : 1 - c ^ 2 ≤ 128 * (r₂ - ((7 / 8 : ℝ) + c / 8)) := by
    have hh := mul_le_mul_of_nonneg_left
      (show r₂ + ((7 / 8 : ℝ) + c / 8) ≤ 2 by linarith only [hr₂u, hcu])
      (sub_nonneg.mpr hrp)
    nlinarith only [hh, hx]
  have hΔ : (1 - c) / 256 ≤ r₂ + 1 - 2 * r₁ := by
    have hsq : (r₂ + 1) ^ 2 - (2 * r₁) ^ 2 = 2 * (r₂ - ((7 / 8 : ℝ) + c / 8)) := by
      nlinarith only [h₁, h₂]
    have hf : 0 ≤ r₂ + 1 - 2 * r₁ := by
      nlinarith only [hsq, hrp, hr₁, hr₂]
    have hprod := mul_le_mul_of_nonneg_left
      (show r₂ + 1 + 2 * r₁ ≤ 4 by linarith only [hr₁u, hr₂u]) hf
    nlinarith only [hsq, hprod, hfac, mul_nonneg hcl (sub_nonneg.mpr hcu)]
  have hg := radial_secant (show 0 ≤ s by linarith only [hs]) hr₁l
    (show r₁ ≤ (r₂ + 1) / 2 by linarith only [hΔ, hcu])
  have hm := radial_midpoint s r₂ 1
  have hpair : pairing v q₂ + pairing v 1 = 2 * pairing v q₁ := by
    simp only [q₁, q₂, pairing, inner_add_right, real_inner_smul_right]
    ring
  simp only [relativeKernelCost_eq, norm_one,
    SU2WilsonAveragedNormalizer.radialRemainder]
  change s * (1 - c) / 512 ≤
    s * (r₂ - pairing v q₂) + (Real.log (radialZ s r₂) - s * r₂ - (Real.log (radialZ s 1) - s)) +
      (s * (1 - pairing v 1) + (Real.log (radialZ s 1) - s * 1 - (Real.log (radialZ s 1) - s))) -
      2 * (s * (r₁ - pairing v q₁) + (Real.log (radialZ s r₁) - s * r₁ - (Real.log (radialZ s 1) - s)))
  have hd := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ s - 16 by linarith only [hs])
  have hb := mul_nonneg (show 0 ≤ s - 32 by linarith only [hs]) (sub_nonneg.mpr hcu)
  have hcancel : s * (pairing v q₂ + pairing v 1 - 2 * pairing v q₁) = 0 := by
    rw [hpair, sub_self, mul_zero]
  nlinarith only [hg, hm, hd, hb, hcancel]

end Mettapedia.QuantumTheory.YangMills.WilsonErasureCut
