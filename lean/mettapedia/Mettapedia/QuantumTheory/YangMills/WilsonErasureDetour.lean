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

theorem complete_chord_le {n : ℕ} (seed : Parity)
    (D : Finset (CurrentLink n)) (hD : ∀ l ∈ D, seedMask seed l)
    (U : CurrentLink n → SU2) {θ : ℝ} (hθ : 0 ≤ θ)
    (hgood : ∀ p : Plaquette 4 (doubleIndex n), parityProfile p.1 ≠ seed →
      ‖quaternion (holonomy (fun i ↦ U (linkAt p i))) - 1‖ ≤ θ)
    (l : CurrentLink n) :
    ‖quaternion (U l) - quaternion (complete seed D hD U l)‖ ≤ 2 * θ := by
  by_cases hl : l ∈ D
  · simp only [complete, dite_eq_left hl, detourPath]
    let v := directionChoice seed l (hD l hl)
    let dirs := detourDirections v
    have had := Classical.choose_spec (exists_admissible (relativeParity seed l.1) l.2 (hD l hl))
    have hfaces : ∀ f ∈ faces step l.1 dirs, faceChord U f.1 l.2 f.2 ≤ θ := by
      intro f hf
      have hz := had.2 (relativeParity seed f.1, f.2) (by
        change (relativeParity seed f.1, f.2) ∈ faces parityStep (relativeParity seed l.1) dirs
        rw [← parity_faces]
        exact List.mem_map.mpr ⟨f, hf, rfl⟩)
      have hp : parityProfile f.1 ≠ seed := fun he ↦ hz.1 (sub_eq_zero.mpr he)
      rcases lt_or_gt_of_ne hz.2 with hlt | hgt
      · rw [faceChord_comm]
        rw [show faceChord U f.1 f.2 l.2 = _ from faceChord_eq_holonomy U (f.1, ⟨(f.2, l.2), hlt⟩)]
        exact hgood _ hp
      · rw [show faceChord U f.1 l.2 f.2 = _ from faceChord_eq_holonomy U (f.1, ⟨(l.2, f.2), hgt⟩)]
        exact hgood _ hp
    apply (transport_chord_le U l.1 l.2 dirs).trans
    cases hv : v.2 with
    | none =>
      have h₁ := hfaces (l.1 - step v.1, v.1) (by simp [dirs, detourDirections, hv, faces])
      simp [dirs, detourDirections, hv, faces]
      linarith
    | some ρ =>
      have h₁ := hfaces (l.1 - step v.1, v.1) (by simp [dirs, detourDirections, hv, faces])
      have h₂ := hfaces (l.1 - step v.1 - step ρ, ρ) (by simp [dirs, detourDirections, hv, faces])
      simp [dirs, detourDirections, hv, faces]
      linarith
  · simp only [complete, dite_eq_right hl, sub_self, norm_zero]
    linarith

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
