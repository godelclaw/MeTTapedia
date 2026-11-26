/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-!
# Completing erased links from a dense family of good plaquettes

On an even four-dimensional torus, omit the plaquettes based at one
coordinate parity. An edge of an omitted plaquette can be replaced by
an ordered path of length at most five outside the union of the omitted
plaquette supports. Its chord error is bounded by the sum of at most two
good plaquette chords. This exterior-dependent trial preserves flat
fields, including their winding holonomies.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonErasureDetour

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonCutoffHolonomy
open Finset
open Mettapedia.Combinatorics.PolymerGas

abbrev Parity := Fin 4 → ZMod 2
abbrev CurrentSite (n : ℕ) := Site 4 (doubleIndex n)
abbrev CurrentLink (n : ℕ) := Link 4 (doubleIndex n)

private def parityStep (μ : Fin 4) : Parity :=
  fun i ↦ if i = μ then 1 else 0

def parityProfile {n : ℕ} (x : CurrentSite n) : Parity :=
  fun i ↦ ZMod.castHom (show 2 ∣ doubleIndex n + 3 from ⟨n + 3, by unfold doubleIndex; omega⟩)
    (ZMod 2) (x i)

private def relativeParity {n : ℕ} (seed : Parity) (x : CurrentSite n) : Parity :=
  parityProfile x - seed

@[simp] private lemma relativeParity_add_step {n : ℕ} (seed : Parity)
    (x : CurrentSite n) (μ : Fin 4) :
    relativeParity seed (x + step μ) = relativeParity seed x + parityStep μ := by
  funext i
  by_cases h : i = μ
  · simp [relativeParity, parityProfile, parityStep, step, h]
    abel
  · simp [relativeParity, parityProfile, parityStep, step, h]

@[simp] private lemma relativeParity_sub_step {n : ℕ} (seed : Parity)
    (x : CurrentSite n) (μ : Fin 4) :
    relativeParity seed (x - step μ) = relativeParity seed x - parityStep μ := by
  have h := relativeParity_add_step seed (x - step μ) μ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private def erasedParity (l : Parity × Fin 4) : Prop :=
  l.1 = 0 ∨ ∃ ν : Fin 4, ν ≠ l.2 ∧ l.1 = parityStep ν

private instance (l : Parity × Fin 4) : Decidable (erasedParity l) := by
  unfold erasedParity
  infer_instance

/-- The positive edges of plaquettes based at the selected parity. -/
def seedMask {n : ℕ} (seed : Parity) (l : CurrentLink n) : Prop :=
  erasedParity (relativeParity seed l.1, l.2)

theorem seedMask_linkAt {n : ℕ} (seed : Parity) (p : Plaquette 4 (doubleIndex n))
    (h : parityProfile p.1 = seed) (i : Fin 4) : seedMask seed (linkAt p i) := by
  have hbase : relativeParity seed p.1 = 0 := sub_eq_zero.mpr h
  have hdir : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  fin_cases i
  · exact Or.inl hbase
  · exact Or.inr ⟨p.2.1.1, hdir, by
      change relativeParity seed (p.1 + step p.2.1.1) = parityStep p.2.1.1
      simp [hbase]⟩
  · exact Or.inr ⟨p.2.1.2, hdir.symm, by
      change relativeParity seed (p.1 + step p.2.1.2) = parityStep p.2.1.2
      simp [hbase]⟩
  · exact Or.inl hbase

private abbrev OrientedLink (A : Type*) := (A × Fin 4) × Bool

private def path {A : Type*} [AddGroup A] (e : Fin 4 → A)
    (x : A) (μ : Fin 4) : List (Fin 4) → List (OrientedLink A)
  | [] => [((x, μ), false)]
  | ν :: rest =>
    ((x - e ν, ν), true) :: (path e (x - e ν) μ rest ++ [((x - e ν + e μ, ν), false)])

private def faces {A : Type*} [Sub A] (e : Fin 4 → A)
    (x : A) : List (Fin 4) → List (A × Fin 4)
  | [] => []
  | ν :: rest => (x - e ν, ν) :: faces e (x - e ν) rest

private def detourDirections (v : Fin 4 × Option (Fin 4)) : List (Fin 4) :=
  v.1 :: v.2.toList

private def admissible (r : Parity) (μ : Fin 4) (v : Fin 4 × Option (Fin 4)) : Prop :=
  (∀ q ∈ path parityStep r μ (detourDirections v), ¬erasedParity q.1) ∧
  (∀ f ∈ faces parityStep r (detourDirections v), f.1 ≠ 0 ∧ f.2 ≠ μ)

private instance (r : Parity) (μ : Fin 4) (v : Fin 4 × Option (Fin 4)) :
    Decidable (admissible r μ v) := by
  unfold admissible
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem exists_admissible :
    ∀ (r : Parity) (μ : Fin 4), erasedParity (r, μ) →
      ∃ v : Fin 4 × Option (Fin 4), admissible r μ v := by
  decide

private def directionChoice {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) : Fin 4 × Option (Fin 4) :=
  Classical.choose (exists_admissible (relativeParity seed l.1) l.2 h)

/-- A path outside the entire parity mask, with each inverse occurrence
marked by a Boolean. It is chosen independently of the field. -/
def detourPath {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) : List (OrientedLink (CurrentSite n)) :=
  path step l.1 l.2 (detourDirections (directionChoice seed l h))

/-- The side plaquettes between a detour and its original link, recorded
by base point and transverse direction. -/
def detourSideFaces {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) : List (CurrentSite n × Fin 4) :=
  faces step l.1 (detourDirections (directionChoice seed l h))

theorem detourSideFaces_length_le {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) : (detourSideFaces seed l h).length ≤ 2 := by
  cases hdir : (directionChoice seed l h).2 <;>
    simp [detourSideFaces, detourDirections, hdir, faces]

private lemma parity_path {n : ℕ} (seed : Parity) (x : CurrentSite n)
    (μ : Fin 4) (dirs : List (Fin 4)) :
    (path step x μ dirs).map (fun q ↦ ((relativeParity seed q.1.1, q.1.2), q.2)) =
      path parityStep (relativeParity seed x) μ dirs := by
  induction dirs generalizing x with
  | nil => rfl
  | cons ν rest ih => simp [path, ih]

private lemma parity_faces {n : ℕ} (seed : Parity) (x : CurrentSite n)
    (dirs : List (Fin 4)) :
    (faces step x dirs).map (fun f ↦ (relativeParity seed f.1, f.2)) =
      faces parityStep (relativeParity seed x) dirs := by
  induction dirs generalizing x with
  | nil => rfl
  | cons ν rest ih => simp [faces, ih]

/-- A side plaquette has nonseed base and uses distinct directions. -/
theorem detourSideFaces_spec {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) (f : CurrentSite n × Fin 4) (hf : f ∈ detourSideFaces seed l h) :
    parityProfile f.1 ≠ seed ∧ f.2 ≠ l.2 := by
  let dirs := detourDirections (directionChoice seed l h)
  have had := Classical.choose_spec (exists_admissible (relativeParity seed l.1) l.2 h)
  have hz := had.2 (relativeParity seed f.1, f.2) (by
    change (relativeParity seed f.1, f.2) ∈ faces parityStep (relativeParity seed l.1) dirs
    rw [← parity_faces]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩)
  exact ⟨fun he ↦ hz.1 (sub_eq_zero.mpr he), hz.2⟩

theorem detourPath_avoids_seedMask {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) {q : OrientedLink (CurrentSite n)} (hq : q ∈ detourPath seed l h) :
    ¬seedMask seed q.1 := by
  have had := Classical.choose_spec (exists_admissible (relativeParity seed l.1) l.2 h)
  apply had.1 ((relativeParity seed q.1.1, q.1.2), q.2)
  rw [← parity_path]
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

private lemma path_length {A : Type*} [AddGroup A] (e : Fin 4 → A) (x : A)
    (μ : Fin 4) (dirs : List (Fin 4)) :
    (path e x μ dirs).length = 2 * dirs.length + 1 := by
  induction dirs generalizing x with
  | nil => rfl
  | cons ν rest ih => simp [path, ih]; omega

theorem detourPath_length_le {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) : (detourPath seed l h).length ≤ 5 := by
  rw [detourPath, path_length]
  unfold detourDirections
  cases (directionChoice seed l h).2 <;> simp

private lemma dist_sub_step_le {n : ℕ} (x : CurrentSite n) (μ ν κ : Fin 4) :
    dist ((x, μ) : CurrentLink n) (x - step ν, κ) ≤ 1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [position]
  by_cases hi : i = ν
  · simpa [step, hi] using (dist_coordinateCircle_le_one
      (n := doubleIndex n) (x := x i - 1) (a := x i) (b := x i - 1)
      (Or.inr (by simp)) (Or.inl rfl))
  · simp [step, hi]

private lemma dist_sub_add_step_le {n : ℕ} (x : CurrentSite n) (μ ν κ : Fin 4) :
    dist ((x, μ) : CurrentLink n) (x - step ν + step μ, κ) ≤ 1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [position]
  by_cases hν : i = ν <;> by_cases hμ : i = μ
  · simp only [Pi.add_apply, Pi.sub_apply, step, if_pos hν, if_pos hμ, sub_add_cancel,
      dist_self, zero_le_one]
  · simpa only [Pi.add_apply, Pi.sub_apply, step, if_pos hν, if_neg hμ, add_zero] using
      (dist_coordinateCircle_le_one
      (n := doubleIndex n) (x := x i - 1) (a := x i) (b := x i - 1)
      (Or.inr (by simp)) (Or.inl rfl))
  · simpa only [Pi.add_apply, Pi.sub_apply, step, if_neg hν, if_pos hμ, sub_zero] using
      (dist_coordinateCircle_le_one
      (n := doubleIndex n) (x := x i) (a := x i) (b := x i + 1)
      (Or.inl rfl) (Or.inr rfl))
  · simp only [Pi.add_apply, Pi.sub_apply, step, if_neg hν, if_neg hμ, sub_zero,
      add_zero, dist_self, zero_le_one]

private lemma dist_path_le {n : ℕ} (x : CurrentSite n) (μ : Fin 4)
    (dirs : List (Fin 4)) {q : OrientedLink (CurrentSite n)}
    (hq : q ∈ path step x μ dirs) :
    dist ((x, μ) : CurrentLink n) q.1 ≤ (dirs.length : ℝ) := by
  induction dirs generalizing x with
  | nil =>
    simp only [path, List.mem_singleton] at hq
    subst q
    simp
  | cons ν rest ih =>
    simp only [path, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
    have hlen : (1 : ℝ) + rest.length = ((ν :: rest).length : ℝ) := by simp [add_comm]
    rcases hq with rfl | hq | rfl
    · rw [← hlen]
      exact (dist_sub_step_le x μ ν ν).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · calc
        _ ≤ dist ((x, μ) : CurrentLink n) (x - step ν, μ) +
            dist ((x - step ν, μ) : CurrentLink n) q.1 := dist_triangle _ _ _
        _ ≤ 1 + rest.length := add_le_add (dist_sub_step_le x μ ν μ) (ih _ hq)
        _ = _ := hlen
    · rw [← hlen]
      exact (dist_sub_add_step_le x μ ν ν).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem detourPath_radius_le {n : ℕ} (seed : Parity) (l : CurrentLink n)
    (h : seedMask seed l) {q : OrientedLink (CurrentSite n)}
    (hq : q ∈ detourPath seed l h) : dist l q.1 ≤ 2 := by
  refine (dist_path_le l.1 l.2 _ hq).trans ?_
  unfold detourDirections
  cases (directionChoice seed l h).2 <;> simp

/-- All external inputs of a possible detour at `l`. -/
def detourReads {n : ℕ} (seed : Parity) (l : CurrentLink n) : Finset (CurrentLink n) := by
  classical
  exact if h : seedMask seed l then ((detourPath seed l h).map Prod.fst).toFinset else ∅

theorem card_detourReads_le {n : ℕ} (seed : Parity) (l : CurrentLink n) :
    (detourReads seed l).card ≤ 5 := by
  classical
  unfold detourReads
  split_ifs with h
  · exact (List.toFinset_card_le _).trans (by simpa using detourPath_length_le seed l h)
  · simp

theorem dist_detourReads_le {n : ℕ} (seed : Parity) {l k : CurrentLink n}
    (hk : k ∈ detourReads seed l) : dist l k ≤ 2 := by
  classical
  unfold detourReads at hk
  split_ifs at hk with h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact detourPath_radius_le seed l h hq
  · simp at hk

/-- The inputs sufficient to recover the completed field on `S`,
independently of the particular subset of the seed mask used. -/
def readClosure {n : ℕ} (seed : Parity) (S : Finset (CurrentLink n)) :
    Finset (CurrentLink n) := S ∪ S.biUnion (detourReads seed)

theorem card_readClosure_le {n : ℕ} (seed : Parity) (S : Finset (CurrentLink n)) :
    (readClosure seed S).card ≤ 6 * S.card := by
  have h := card_biUnion_le_card_mul S (detourReads seed) 5
    (fun l _ ↦ card_detourReads_le seed l)
  exact (card_union_le _ _).trans (by omega)

theorem exists_mem_dist_le_of_mem_readClosure {n : ℕ} (seed : Parity)
    {S : Finset (CurrentLink n)} {k : CurrentLink n} (hk : k ∈ readClosure seed S) :
    ∃ l ∈ S, dist l k ≤ 2 := by
  rcases mem_union.mp hk with hk | hk
  · exact ⟨k, hk, by simp⟩
  · obtain ⟨l, hl, hk⟩ := mem_biUnion.mp hk
    exact ⟨l, hl, dist_detourReads_le seed hk⟩

private lemma treeLength_union_detourReads_le {n : ℕ} (seed : Parity)
    (S T : Finset (CurrentLink n)) (hTS : T ⊆ S) :
    treeLength (S ∪ T.biUnion (detourReads seed)) ≤ treeLength S + 10 * T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    have hT := ih ((subset_insert l T).trans hTS)
    have h₁ : l ∈ S ∪ T.biUnion (detourReads seed) :=
      mem_union_left _ (hTS (mem_insert_self _ _))
    have h₂ : l ∈ insert l (detourReads seed l) := mem_insert_self _ _
    have hjoin := treeLength_union_le (not_disjoint_iff.mpr ⟨l, h₁, h₂⟩)
    have hsub : S ∪ (insert l T).biUnion (detourReads seed) ⊆
        (S ∪ T.biUnion (detourReads seed)) ∪ insert l (detourReads seed l) := by
      intro q hq
      simp only [biUnion_insert, mem_union, mem_insert] at hq ⊢
      tauto
    have hstar : treeLength (insert l (detourReads seed l)) ≤ 10 := by
      calc
        _ ≤ ∑ q ∈ detourReads seed l, dist l q :=
          treeLength_le_of_network (Subset.rfl) (TreeNetwork.star _ _)
        _ ≤ ∑ _q ∈ detourReads seed l, (2 : ℝ) :=
          sum_le_sum (fun _ hq ↦ dist_detourReads_le seed hq)
        _ ≤ 10 := by
          have hcard : ((detourReads seed l).card : ℝ) ≤ 5 := by
            exact_mod_cast card_detourReads_le seed l
          simpa only [sum_const, nsmul_eq_mul] using (by linarith :
            ((detourReads seed l).card : ℝ) * 2 ≤ 10)
    have hlen := (treeLength_mono hsub).trans hjoin
    rw [card_insert_of_notMem hl, Nat.cast_add, Nat.cast_one]
    linarith

theorem treeLength_readClosure_le {n : ℕ} (seed : Parity) (S : Finset (CurrentLink n)) :
    treeLength (readClosure seed S) ≤ treeLength S + 10 * S.card :=
  treeLength_union_detourReads_le seed S S (Subset.rfl)

private def transport {A E : Type*} [Group E] (U : A × Fin 4 → E)
    (w : List (OrientedLink A)) : E :=
  (w.map fun q ↦ if q.2 then (U q.1)⁻¹ else U q.1).prod

@[simp] private lemma transport_path_cons {n : ℕ} {E : Type*} [Group E]
    (U : CurrentLink n → E) (x : CurrentSite n) (μ ν : Fin 4) (dirs : List (Fin 4)) :
    transport U (path step x μ (ν :: dirs)) =
      (U (x - step ν, ν))⁻¹ * transport U (path step (x - step ν) μ dirs) *
        U (x - step ν + step μ, ν) := by
  simp [path, transport, mul_assoc]

private lemma transport_agree {A E : Type*} [Group E]
    (U V : A × Fin 4 → E) (w : List (OrientedLink A))
    (h : ∀ q ∈ w, U q.1 = V q.1) : transport U w = transport V w := by
  unfold transport
  congr 1
  exact List.map_congr_left (fun q hq ↦ by rw [h q hq])

/-- Replacement on any subset of the parity mask. The other links keep
their actual values. -/
def complete {n : ℕ} {E : Type*} [Group E] (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (U : CurrentLink n → E) (l : CurrentLink n) : E :=
  if hl : l ∈ D then transport U (detourPath seed l (hD l hl)) else U l

theorem complete_agreeOn_readClosure {n : ℕ} {E : Type*} [Group E] (seed : Parity)
    {D D' S : Finset (CurrentLink n)} (hD : ∀ l ∈ D, seedMask seed l)
    (hD' : ∀ l ∈ D', seedMask seed l) {U V : CurrentLink n → E}
    (hMasks : ∀ l ∈ S, l ∈ D ↔ l ∈ D')
    (hFields : ∀ l ∈ readClosure seed S, U l = V l) :
    ∀ l ∈ S, complete seed D hD U l = complete seed D' hD' V l := by
  classical
  intro l hl
  by_cases he : l ∈ D
  · have he' := (hMasks l hl).mp he
    simp only [complete, dite_eq_left he, dite_eq_left he']
    apply transport_agree
    intro q hq
    apply hFields q.1 (mem_union_right _ (mem_biUnion.mpr ⟨l, hl, ?_⟩))
    rw [detourReads, dite_eq_left (hD l he), List.mem_toFinset]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · have he' : l ∉ D' := fun h ↦ he ((hMasks l hl).mpr h)
    simpa only [complete, dite_eq_right he, dite_eq_right he'] using
      hFields l (mem_union_left _ hl)

theorem complete_eq_of_agree_off {n : ℕ} {E : Type*} [Group E] (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    {U V : CurrentLink n → E} (h : ∀ l ∉ D, U l = V l) :
    complete seed D hD U = complete seed D hD V := by
  funext l
  by_cases hl : l ∈ D
  · simp only [complete, dite_eq_left hl]
    apply transport_agree
    exact fun q hq ↦ h q.1 fun hmem ↦ detourPath_avoids_seedMask seed l (hD l hl) hq (hD q.1 hmem)
  · simpa only [complete, dite_eq_right hl] using h l hl

private lemma continuous_transport {A E : Type*} [Group E] [TopologicalSpace E]
    [ContinuousMul E] [ContinuousInv E] (w : List (OrientedLink A)) :
    Continuous (fun U : A × Fin 4 → E ↦ transport U w) := by
  induction w with
  | nil => simpa [transport] using (continuous_const (y := (1 : E)))
  | cons q w ih =>
    have hq : Continuous (fun U : A × Fin 4 → E ↦ if q.2 then (U q.1)⁻¹ else U q.1) := by
      split_ifs
      · exact (continuous_apply q.1).inv
      · exact continuous_apply q.1
    change Continuous (fun U ↦
      (if q.2 then (U q.1)⁻¹ else U q.1) * transport U w)
    exact hq.mul ih

theorem continuous_complete {n : ℕ} {E : Type*} [Group E] [TopologicalSpace E]
    [ContinuousMul E] [ContinuousInv E] (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l) :
    Continuous (complete seed D hD : (CurrentLink n → E) → CurrentLink n → E) := by
  apply continuous_pi
  intro l
  by_cases hl : l ∈ D
  · simp only [complete, dite_eq_left hl]
    exact continuous_transport _
  · simp only [complete, dite_eq_right hl]
    exact continuous_apply l

private lemma transport_path_gaugeAct {n : ℕ} {E : Type*} [Group E]
    (g : CurrentSite n → E) (U : CurrentLink n → E) (x : CurrentSite n)
    (μ : Fin 4) (dirs : List (Fin 4)) :
    transport (WilsonDyadicGeometry.gaugeAct g U) (path step x μ dirs) =
      g x * transport U (path step x μ dirs) * (g (x + step μ))⁻¹ := by
  induction dirs generalizing x with
  | nil => simp [path, transport, WilsonDyadicGeometry.gaugeAct]
  | cons ν rest ih =>
    simp only [transport_path_cons, ih, WilsonDyadicGeometry.gaugeAct]
    rw [sub_add_cancel, show x - step ν + step μ + step ν = x + step μ by abel]
    group

theorem complete_gaugeAct {n : ℕ} {E : Type*} [Group E] (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (g : CurrentSite n → E) (U : CurrentLink n → E) :
    complete seed D hD (WilsonDyadicGeometry.gaugeAct g U) =
      WilsonDyadicGeometry.gaugeAct g (complete seed D hD U) := by
  funext l
  by_cases hl : l ∈ D
  · simp only [complete, WilsonDyadicGeometry.gaugeAct, dite_eq_left hl]
    exact transport_path_gaugeAct g U l.1 l.2 _
  · simp [complete, WilsonDyadicGeometry.gaugeAct, hl]

/-- The chord of a plaquette, expressed as the difference of its two
positively ordered paths with the same endpoints. -/
def faceChord {n : ℕ} (U : CurrentLink n → SU2) (x : CurrentSite n)
    (μ ν : Fin 4) : ℝ :=
  ‖quaternion (U (x, μ) * U (x + step μ, ν)) -
    quaternion (U (x, ν) * U (x + step ν, μ))‖

theorem faceChord_eq_holonomy {n : ℕ} (U : CurrentLink n → SU2)
    (p : Plaquette 4 (doubleIndex n)) :
    faceChord U p.1 p.2.1.1 p.2.1.2 = ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) - 1‖ := by
  exact (norm_square_paths_corner_eq
    (U (p.1, p.2.1.1)) (U (p.1 + step p.2.1.1, p.2.1.2))
    (U (p.1, p.2.1.2)) (U (p.1 + step p.2.1.2, p.2.1.1))).1

private lemma faceChord_comm {n : ℕ} (U : CurrentLink n → SU2) (x : CurrentSite n)
    (μ ν : Fin 4) : faceChord U x μ ν = faceChord U x ν μ :=
  norm_sub_rev _ _

private lemma transport_chord_le {n : ℕ} (U : CurrentLink n → SU2)
    (x : CurrentSite n) (μ : Fin 4) (dirs : List (Fin 4)) :
    ‖quaternion (U (x, μ)) - quaternion (transport U (path step x μ dirs))‖ ≤
      ((faces step x dirs).map fun f ↦ faceChord U f.1 μ f.2).sum := by
  induction dirs generalizing x with
  | nil => simp [path, transport, faces]
  | cons ν rest ih =>
    let y := x - step ν
    let a := (U (y, ν))⁻¹
    let b := U (y + step μ, ν)
    let j := U (y, μ)
    let k := transport U (path step y μ rest)
    have hface : ‖quaternion (U (x, μ)) - quaternion (a * j * b)‖ =
        faceChord U y μ ν := by
      rw [← norm_quaternion_mul_sub_mul (U (y, ν)) _ _ 1]
      simp only [a, j, b, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]
      show ‖quaternion (U (y, ν) * U (x, μ)) -
        quaternion (U (y, μ) * U (y + step μ, ν))‖ = _
      rw [norm_sub_rev]
      unfold faceChord
      rw [show y + step ν = x from sub_add_cancel _ _]
    rw [transport_path_cons]
    change ‖quaternion (U (x, μ)) - quaternion (a * k * b)‖ ≤
      faceChord U y μ ν + ((faces step y rest).map fun f ↦ faceChord U f.1 μ f.2).sum
    apply (norm_sub_le_norm_sub_add_norm_sub _ (quaternion (a * j * b)) _).trans
    rw [hface, norm_quaternion_mul_sub_mul]
    exact add_le_add le_rfl (ih y)

/-- The chord bound only uses the side plaquettes of this link's detour. -/
theorem complete_chord_le_of_side_faces {n : ℕ} (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (U : CurrentLink n → SU2) {θ : ℝ} (hθ : 0 ≤ θ) (l : CurrentLink n)
    (hgood : ∀ hl : l ∈ D, ∀ f ∈ detourSideFaces seed l (hD l hl),
      faceChord U f.1 l.2 f.2 ≤ θ) :
    ‖quaternion (U l) - quaternion (complete seed D hD U l)‖ ≤ 2 * θ := by
  by_cases hl : l ∈ D
  · simp only [complete, dite_eq_left hl, detourPath]
    let side := detourSideFaces seed l (hD l hl)
    have hpath := transport_chord_le U l.1 l.2 (detourDirections (directionChoice seed l (hD l hl)))
    refine hpath.trans ?_
    change (side.map (fun f ↦ faceChord U f.1 l.2 f.2)).sum ≤ 2 * θ
    have hsum := List.sum_le_card_nsmul (side.map (fun f ↦ faceChord U f.1 l.2 f.2)) θ
      (by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact hgood hl f hf)
    rw [List.length_map, nsmul_eq_mul] at hsum
    apply hsum.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast detourSideFaces_length_le seed l (hD l hl)) hθ
  · simp only [complete, dite_eq_right hl, sub_self, norm_zero]
    linarith

theorem complete_chord_le {n : ℕ} (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (U : CurrentLink n → SU2) {θ : ℝ} (hθ : 0 ≤ θ)
    (hgood : ∀ p : Plaquette 4 (doubleIndex n), parityProfile p.1 ≠ seed →
      ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) - 1‖ ≤ θ)
    (l : CurrentLink n) :
    ‖quaternion (U l) - quaternion (complete seed D hD U l)‖ ≤ 2 * θ := by
  apply complete_chord_le_of_side_faces seed D hD U hθ l
  intro hl f hf
  obtain ⟨hp, hdir⟩ := detourSideFaces_spec seed l (hD l hl) f hf
  rcases lt_or_gt_of_ne hdir with hlt | hgt
  · rw [faceChord_comm]
    rw [show faceChord U f.1 f.2 l.2 = _ from faceChord_eq_holonomy U (f.1, ⟨(f.2, l.2), hlt⟩)]
    exact hgood _ hp
  · rw [show faceChord U f.1 l.2 f.2 = _ from faceChord_eq_holonomy U (f.1, ⟨(l.2, f.2), hgt⟩)]
    exact hgood _ hp

/-- Completing a flat field reproduces its original link values. -/
theorem complete_eq_of_flat {n : ℕ} (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (U : CurrentLink n → SU2)
    (hflat : ∀ p : Plaquette 4 (doubleIndex n), holonomy (fun i ↦ U (linkAt p i)) = 1) :
    complete seed D hD U = U := by
  funext l
  symm
  apply quaternion_injective
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := complete_chord_le seed D hD U (θ := 0) le_rfl (fun p _ ↦ by
    simp [hflat p, quaternion_one]) l
  exact le_antisymm (by simpa using h) (norm_nonneg _)

end Mettapedia.QuantumTheory.YangMills.WilsonErasureDetour
