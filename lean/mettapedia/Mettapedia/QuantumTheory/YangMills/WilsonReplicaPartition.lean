/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCollarPartition
import Mettapedia.QuantumTheory.YangMills.WilsonCollarSpatial

/-!
# Boundary increments of the Wilson regional partition

Hold the original pins fixed, insert the additional exterior roots in
a prescribed order, and telescope each increment in its spatial radius.
The factors in the paired partition use those increments exactly.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonReplicaPartition

open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonAveragedRegional (collar touching factorSupport)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open StrongCouplingCrossing (Plaquette exponentialVolumeBound)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open WilsonHistoryLocalConfinement (upperCostFactor upperCostFactor_pos)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonCollarSpatial (affineWeight abs_affineLogPartition_mixed_le)
open WilsonCollarPartition

variable {n j k : ℕ}

def patchedExterior (S : Finset (NoiseIndex n j)) (ξ x : NoiseConfig n j) : NoiseConfig n j :=
  Function.updateFinset ξ S (fun i => x i.val)

theorem patchedExterior_apply (S : Finset (NoiseIndex n j)) (ξ x : NoiseConfig n j)
    (i : NoiseIndex n j) : patchedExterior S ξ x i = if i ∈ S then x i else ξ i := by
  by_cases hi : i ∈ S <;> simp only [patchedExterior, Function.updateFinset, hi,
    dite_true, dite_false, ite_true, ite_false]

@[simp] theorem patchedExterior_empty (ξ x : NoiseConfig n j) :
    patchedExterior ∅ ξ x = ξ := Function.updateFinset_empty

theorem continuous_patchedExterior (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    Continuous (patchedExterior S ξ) := by
  apply continuous_pi
  intro i
  simp_rw [patchedExterior_apply]
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true] using (continuous_apply i : Continuous fun x : NoiseConfig n j => x i)
  · simpa only [hi, ite_false] using (continuous_const : Continuous fun _ : NoiseConfig n j => ξ i)

/-- The roots already inserted before the given place in the order. -/
def exteriorPrefix (e : Fin k ↪ NoiseIndex n j) (a : ℕ) : Finset (NoiseIndex n j) :=
  (univ.filter (fun b : Fin k => b.val < a)).map e

private theorem mem_exteriorPrefix (e : Fin k ↪ NoiseIndex n j) (a : ℕ) (i : NoiseIndex n j) :
    i ∈ exteriorPrefix e a ↔ ∃ b : Fin k, b.val < a ∧ e b = i := by
  simp only [exteriorPrefix, mem_map, mem_filter, mem_univ, true_and]

private theorem exteriorPrefix_succ (e : Fin k ↪ NoiseIndex n j) (a : Fin k) :
    exteriorPrefix e (a.val+1) = insert (e a) (exteriorPrefix e a.val) := by
  ext i
  simp only [mem_exteriorPrefix, mem_insert]
  constructor
  · rintro ⟨b,hb,rfl⟩
    by_cases he : b.val = a.val
    · exact Or.inl (congrArg e (Fin.ext he))
    · exact Or.inr ⟨b, by omega, rfl⟩
  · rintro (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨a, by omega, rfl⟩
    · exact ⟨b, by omega, rfl⟩

def earlierBall (e : Fin k ↪ NoiseIndex n j) (a : Fin k) (s : ℕ) : Finset (NoiseIndex n j) :=
  (exteriorPrefix e a.val).filter (fun i => dist (origin n j (e a)) (origin n j i) ≤ (s : ℝ))

theorem earlierBall_mono (e : Fin k ↪ NoiseIndex n j) (a : Fin k) :
    Monotone (earlierBall e a) := by
  intro s t hst i hi
  obtain ⟨hp,hd⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hp, hd.trans (by exact_mod_cast hst)⟩

def exteriorIncrement (L : NoiseConfig n j → ℝ) (ξ x : NoiseConfig n j)
    (i : NoiseIndex n j) (S : Finset (NoiseIndex n j)) : ℝ :=
  L (patchedExterior (insert i S) ξ x) - L (patchedExterior S ξ x)

def shellIncrement (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ x : NoiseConfig n j) (a : Fin k) : ℕ → ℝ
  | 0 => exteriorIncrement L ξ x (e a) (earlierBall e a 0)
  | s+1 => exteriorIncrement L ξ x (e a) (earlierBall e a (s+1)) -
    exteriorIncrement L ξ x (e a) (earlierBall e a s)

/-- Insert a finite set of coordinates while charging each coordinate its
own bound. Only the intermediate sets in the prescribed union are used. -/
theorem abs_insertions_le_sum {X : Type*} [DecidableEq X] (J : Finset X → ℝ)
    (S W : Finset X) (cost : X → ℝ)
    (hstep : ∀ T ⊆ S ∪ W, ∀ i ∈ W, |J (insert i T) - J T| ≤ cost i) :
    |J (S ∪ W) - J S| ≤ ∑ i ∈ W, cost i := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    have hsub : S ∪ W ⊆ S ∪ insert i W :=
      union_subset_union_right (subset_insert i W)
    have h₁ := hstep (S ∪ W) hsub i (mem_insert_self _ _)
    have h₂ := ih (fun T hT v hv => hstep T (hT.trans hsub) v (mem_insert_of_mem hv))
    rw [union_insert, sum_insert hi]
    calc
      _ = |(J (insert i (S ∪ W)) - J (S ∪ W)) + (J (S ∪ W) - J S)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem abs_insertions_le {X : Type*} [DecidableEq X] (J : Finset X → ℝ)
    (S W : Finset X) (C : ℝ)
    (hstep : ∀ T i, i ∈ W → |J (insert i T) - J T| ≤ C) :
    |J (S ∪ W) - J S| ≤ (W.card : ℝ)*C := by
  simpa only [sum_const, nsmul_eq_mul] using
    abs_insertions_le_sum J S W (fun _ => C) (fun T _ i hi => hstep T i hi)

/-- Mixed exterior increments of the original log partition pay the
exact shells at rate u. The rate v pays the torus row sum. The bound is
needed only on patched exteriors within the earlier part of the order. -/
theorem abs_shellIncrement_succ_le_of_mixed (L : NoiseConfig n j → ℝ)
    (e : Fin k ↪ NoiseIndex n j) (ξ x : NoiseConfig n j) (a : Fin k)
    {B u v : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 < v)
    (hmixed : ∀ T ⊆ exteriorPrefix e a.val, ∀ i ∈ exteriorPrefix e a.val,
      |exteriorIncrement L ξ x (e a) (insert i T) - exteriorIncrement L ξ x (e a) T| ≤
        B * Real.exp (-(u+v)*dist (origin n j (e a)) (origin n j i)))
    (s : ℕ) :
    |shellIncrement L e ξ x a (s+1)| ≤
      B * ((noiseMultiplicity j : ℝ) * exponentialVolumeBound 4 v) *
        Real.exp (-u*(s:ℝ)) := by
  let S := earlierBall e a s
  let U := earlierBall e a (s+1)
  let W := U \ S
  let J := exteriorIncrement L ξ x (e a)
  let d (i : NoiseIndex n j) := dist (origin n j (e a)) (origin n j i)
  have hU : S ∪ W = U := by
    dsimp [W]
    rw [union_comm, sdiff_union_of_subset (earlierBall_mono e a (Nat.le_succ s))]
  have hUp : U ⊆ exteriorPrefix e a.val := filter_subset _ _
  have hstep (T : Finset (NoiseIndex n j)) (hT : T ⊆ S ∪ W) (i : NoiseIndex n j)
      (hi : i ∈ W) : |J (insert i T) - J T| ≤ B * Real.exp (-(u+v)*d i) := by
    rw [hU] at hT
    exact hmixed T (hT.trans hUp) i (hUp (mem_sdiff.mp hi).1)
  have hshell := abs_insertions_le_sum J S W (fun i => B * Real.exp (-(u+v)*d i)) hstep
  rw [hU] at hshell
  change |J U - J S| ≤ _
  refine hshell.trans ?_
  calc
    _ ≤ ∑ i ∈ W, (B * Real.exp (-u*(s:ℝ))) * Real.exp (-v*d i) := by
      apply sum_le_sum
      intro i hi
      have hp := hUp (mem_sdiff.mp hi).1
      have hd : (s:ℝ) < d i :=
        lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hp,h⟩)
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      linarith only [mul_le_mul_of_nonneg_left hd.le hu]
    _ = (B * Real.exp (-u*(s:ℝ))) * ∑ i ∈ W, Real.exp (-v*d i) := by
      rw [mul_sum]
    _ ≤ (B * Real.exp (-u*(s:ℝ))) *
        ((noiseMultiplicity j : ℝ) * exponentialVolumeBound 4 v) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (Real.exp_nonneg _))
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ W)
        (fun _ _ _ => Real.exp_nonneg _)).trans (sum_exp_origins hv n j (origin n j (e a)))
    _ = _ := by ring

private theorem sum_shellIncrement (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ x : NoiseConfig n j) (a : Fin k) (R : ℕ) :
    (∑ s ∈ range (R+1), shellIncrement L e ξ x a s) =
      exteriorIncrement L ξ x (e a) (earlierBall e a R) := by
  induction R with
  | zero => simp [shellIncrement]
  | succ R ih =>
    rw [sum_range_succ, ih]
    simp only [shellIncrement]
    ring

/-- Exact telescoping with the same original pins at every endpoint.
A radius covering the ordered exterior suffices for the terminal sum. -/
theorem exterior_eq_sum_shellIncrement (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ x : NoiseConfig n j) (R : ℕ)
    (hR : ∀ a b, dist (origin n j (e a)) (origin n j (e b)) ≤ (R : ℝ)) :
    L (patchedExterior (univ.map e) ξ x) =
      L ξ + ∑ a : Fin k, ∑ s ∈ range (R+1), shellIncrement L e ξ x a s := by
  let F (m : ℕ) := L (patchedExterior (exteriorPrefix e m) ξ x)
  have hball (a : Fin k) : earlierBall e a R = exteriorPrefix e a.val := by
    apply filter_true_of_mem
    intro i hi
    obtain ⟨b,_,rfl⟩ := (mem_exteriorPrefix e a.val i).mp hi
    exact hR a b
  have hinc (a : Fin k) :
      exteriorIncrement L ξ x (e a) (earlierBall e a R) = F (a.val+1) - F a.val := by
    simp only [exteriorIncrement, hball, F, exteriorPrefix_succ]
  simp_rw [sum_shellIncrement, hinc]
  rw [Fin.sum_univ_eq_sum_range (fun a => F (a+1) - F a), sum_range_sub]
  have hzero : F 0 = L ξ := by simp [F, exteriorPrefix]
  have hk : exteriorPrefix e k = univ.map e := by
    rw [exteriorPrefix, filter_true_of_mem (fun b (_ : b ∈ (univ : Finset (Fin k))) => b.isLt)]
  simp only [hzero, F, hk]
  ring

/-- Multiplicative reconstruction of the paired partition, with the
partition at the original exterior as its exact baseline. -/
theorem pairedExterior_eq_product_shell (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ x y : NoiseConfig n j) (R : ℕ)
    (hR : ∀ a b, dist (origin n j (e a)) (origin n j (e b)) ≤ (R : ℝ)) :
    Real.exp (L (patchedExterior (univ.map e) ξ x)) * Real.exp (L (patchedExterior (univ.map e) ξ y)) =
      Real.exp (2*L ξ) * ∏ a : Fin k, ∏ s ∈ range (R+1),
        Real.exp (shellIncrement L e ξ x a s + shellIncrement L e ξ y a s) := by
  rw [← Real.exp_add, exterior_eq_sum_shellIncrement L e ξ x R hR,
    exterior_eq_sum_shellIncrement L e ξ y R hR]
  have he : L ξ + (∑ a : Fin k, ∑ s ∈ range (R+1), shellIncrement L e ξ x a s) +
      (L ξ + ∑ a : Fin k, ∑ s ∈ range (R+1), shellIncrement L e ξ y a s) =
        2*L ξ + ∑ a : Fin k, ∑ s ∈ range (R+1),
          (shellIncrement L e ξ x a s + shellIncrement L e ξ y a s) := by
    simp only [sum_add_distrib]
    ring
  rw [he, Real.exp_add]
  simp_rw [Real.exp_sum]

theorem shellIncrement_depends (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ : NoiseConfig n j) (a : Fin k) (s : ℕ) :
    DependsOn (fun x => shellIncrement L e ξ x a s)
      (↑(insert (e a) (earlierBall e a s)) : Set (NoiseIndex n j)) := by
  intro x y h
  have hm (T : Finset (NoiseIndex n j)) (hT : T ⊆ insert (e a) (earlierBall e a s)) :
      patchedExterior T ξ x = patchedExterior T ξ y := by
    funext i
    by_cases hi : i ∈ T
    · simpa only [patchedExterior_apply, ite_eq_left hi] using h i (hT hi)
    · simp only [patchedExterior_apply, ite_eq_right hi]
  have hinc (t : ℕ) (ht : t ≤ s) :
      exteriorIncrement L ξ x (e a) (earlierBall e a t) =
        exteriorIncrement L ξ y (e a) (earlierBall e a t) := by
    have hsub := earlierBall_mono e a ht
    rw [exteriorIncrement, exteriorIncrement,
      hm _ (insert_subset_insert (e a) hsub),
      hm _ (hsub.trans (subset_insert _ _))]
  cases s with
  | zero => exact hinc 0 le_rfl
  | succ s => simp only [shellIncrement, hinc s (Nat.le_succ s), hinc (s+1) le_rfl]

theorem continuous_shellIncrement {L : NoiseConfig n j → ℝ} (hL : Continuous L)
    (e : Fin k ↪ NoiseIndex n j) (ξ : NoiseConfig n j) (a : Fin k) (s : ℕ) :
    Continuous (fun x => shellIncrement L e ξ x a s) := by
  have hc (S : Finset (NoiseIndex n j)) :
      Continuous (fun x => exteriorIncrement L ξ x (e a) S) :=
    (hL.comp (continuous_patchedExterior _ ξ)).sub (hL.comp (continuous_patchedExterior _ ξ))
  cases s with
  | zero => exact hc _
  | succ s => exact (hc _).sub (hc _)

/-- The one-root thermal price pays every individual increment and
twice that price pays the difference across a shell. -/
theorem abs_regional_shellIncrement_le {β α P uV : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (hP : 0 ≤ P) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D : Finset (NoiseIndex n j)) (ν : Measure (D → SU2)) [IsProbabilityMeasure ν]
    (e : Fin k ↪ NoiseIndex n j) (ξ x : NoiseConfig n j) (a : Fin k)
    (hξ : ∀ i ∈ collar n j {e a}, i ∉ D → β * potential (ξ i) ≤ P)
    (hx : ∀ i ∈ collar n j {e a}, i ∉ D → β * potential (x i) ≤ P)
    (hν : ∀ᵐ u ∂ν, ∀ i : D, i.val ∈ collar n j {e a} → β * potential (u i) ≤ P) (s : ℕ) :
    |shellIncrement (regionalLogPartition β α V D ν) e ξ x a s| ≤
      (if s = 0 then (2212 : ℝ) else 4424) * (upperCostFactor α * P + 128 * uV) := by
  let L := regionalLogPartition β α V D ν
  have htherm (S : Finset (NoiseIndex n j)) :
      ∀ i ∈ collar n j {e a}, i ∉ D → β * potential (patchedExterior S ξ x i) ≤ P := by
    intro i hi hd
    rw [patchedExterior_apply]
    split_ifs
    · exact hx i hi hd
    · exact hξ i hi hd
  have hinc (S : Finset (NoiseIndex n j)) :
      |exteriorIncrement L ξ x (e a) S| ≤ 2212 * (upperCostFactor α * P + 128 * uV) := by
    have he (i : NoiseIndex n j) (hi : i ∉ ({e a} : Finset (NoiseIndex n j))) :
        patchedExterior (insert (e a) S) ξ x i = patchedExterior S ξ x i := by
      simp only [mem_singleton] at hi
      simp only [patchedExterior_apply, mem_insert, hi, false_or]
    simpa only [exteriorIncrement, L, card_singleton, Nat.cast_one, mul_one] using
      abs_regionalLogPartition_sub_le hβ hα hP huV V hV D {e a} ν
        (patchedExterior (insert (e a) S) ξ x) (patchedExterior S ξ x)
        he (htherm _) (htherm _) hν
  cases s with
  | zero => exact hinc _
  | succ s =>
    simp only [Nat.succ_ne_zero, ite_false, shellIncrement]
    apply (abs_sub _ _).trans
    linarith only [hinc (earlierBall e a (s+1)), hinc (earlierBall e a s)]

def shellActivation (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ : NoiseConfig n j) (a : Fin k) (s : ℕ) (B : ℝ) (z : NoiseConfig n j × NoiseConfig n j) : ℝ :=
  1 - Real.exp (-(shellIncrement L e ξ z.1 a s + shellIncrement L e ξ z.2 a s + 2*B))

theorem measurable_shellActivation {L : NoiseConfig n j → ℝ} (hL : Continuous L)
    (e : Fin k ↪ NoiseIndex n j) (ξ : NoiseConfig n j) (a : Fin k) (s : ℕ) (B : ℝ) :
    Measurable (shellActivation L e ξ a s B) := by
  have hc := continuous_shellIncrement hL e ξ a s
  unfold shellActivation
  exact (continuous_const.sub (((hc.comp continuous_fst).add (hc.comp continuous_snd)).add
    continuous_const).neg.rexp).measurable

/-- A positive split of the exact paired factor with baseline exp(-2B). -/
theorem shellActivation_spec (L : NoiseConfig n j → ℝ) (e : Fin k ↪ NoiseIndex n j)
    (ξ : NoiseConfig n j) (a : Fin k) (s : ℕ) (B : ℝ) (z : NoiseConfig n j × NoiseConfig n j)
    (h₁ : |shellIncrement L e ξ z.1 a s| ≤ B) (h₂ : |shellIncrement L e ξ z.2 a s| ≤ B) :
    let q := shellActivation L e ξ a s B z
    let J := shellIncrement L e ξ z.1 a s + shellIncrement L e ξ z.2 a s
    q ∈ Set.Icc 0 1 ∧ q ≤ 4*B ∧ Real.exp J * q + Real.exp (-(2*B)) = Real.exp J := by
  intro q J
  have hnonneg : 0 ≤ J + 2*B := by dsimp [J]; linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  have hle : J + 2*B ≤ 4*B := by dsimp [J]; linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]
  change 1 - Real.exp (-(J + 2*B)) ∈ Set.Icc 0 1 ∧ _ ∧ _
  refine ⟨⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)),
    sub_le_self _ (Real.exp_nonneg _)⟩, ?_, ?_⟩
  · change 1 - Real.exp (-(J + 2*B)) ≤ _
    linarith only [Real.add_one_le_exp (-(J + 2*B)), hle]
  · change Real.exp J*(1-Real.exp (-(J+2*B)))+Real.exp (-(2*B)) = _
    rw [mul_sub, mul_one, ← Real.exp_add, show J+ -(J+2*B) = -(2*B) by ring]
    ring

theorem disjoint_touching_singletons_of_far (i l : NoiseIndex n j)
    (hfar : 4 < dist (origin n j i) (origin n j l)) :
    Disjoint (touching n j {i}) (touching n j {l}) := by
  have hm (p : NoiseIndex n j) {f : SU2WilsonAveragedRegional.FactorIndex n j}
      (hf : f ∈ touching n j {p}) : p ∈ factorSupport n j f := by
    obtain ⟨q,hq⟩ := (mem_filter.mp hf).2
    simpa only [mem_singleton.mp (mem_inter.mp hq).2] using (mem_inter.mp hq).1
  exact Finset.disjoint_left.mpr (fun f hi hl => hfar.not_ge
    (factorSupport_distance n j f i l (hm i hi) (hm l hl)))

/-- The actual mixed regional log-partition increment is bounded by
the covariance of the two boundary marks in the affine tilted rectangle.
The cost supports and the reference measure stay the same throughout. -/
theorem abs_regionalLogPartition_mixed_le_of_covariance (β α : ℝ) (V : Field n)
    (D A B : Finset (NoiseIndex n j)) (ν : Measure (D → SU2)) [IsProbabilityMeasure ν]
    (x y z w : NoiseConfig n j)
    (hxy : ∀ i ∉ A, x i = y i) (hzw : ∀ i ∉ A, z i = w i)
    (hxz : ∀ i ∉ B, x i = z i) (hyw : ∀ i ∉ B, y i = w i)
    (hAB : Disjoint (touching n j A) (touching n j B)) {C : ℝ}
    (hCov :
      let H := interactingCostMap β α V D x
      let S := interactingCostMap β α V D y - H
      let T := interactingCostMap β α V D z - H
      ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ u ∈ Set.Ioo (0:ℝ) 1,
        |WilsonBlockElimination.covariance ν (affineWeight (H + u • T) S t) T S| ≤ C) :
    |regionalLogPartition β α V D ν w + regionalLogPartition β α V D ν x -
      regionalLogPartition β α V D ν y - regionalLogPartition β α V D ν z| ≤ C := by
  let H := interactingCostMap β α V D x
  let S := interactingCostMap β α V D y - H
  let T := interactingCostMap β α V D z - H
  have hupdate {J : Finset (NoiseIndex n j)} {v v' : NoiseConfig n j}
      (h : ∀ i ∉ J, v i = v' i) (q : D → SU2) :
      ∀ i ∉ J, Function.updateFinset v D q i = Function.updateFinset v' D q i := by
    intro i hi
    by_cases hd : i ∈ D
    · simp only [Function.updateFinset, dite_eq_left hd]
    · simpa only [Function.updateFinset, dite_eq_right hd] using h i hi
  have hrec (q : D → SU2) :
      interactingCostMap β α V D w q + H q =
        interactingCostMap β α V D y q + interactingCostMap β α V D z q :=
    interactingCost_rectangle β α V D A B _ _ _ _
      (hupdate hxy q) (hupdate hzw q) (hupdate hxz q) (hupdate hyw q) hAB
  have hW (t u : ℝ) (ξ : NoiseConfig n j)
      (he : ∀ q : D → SU2, H q + t*S q + u*T q = interactingCostMap β α V D ξ q) :
      affineWeight (H + u • T) S t = interactingWeight β α V D ξ := by
    ext q
    rw [interactingWeight_apply]
    change Real.exp (-((H q + u*T q) + t*S q)) = Real.exp (-interactingCostMap β α V D ξ q)
    rw [add_right_comm, he q]
  have h00 := hW 0 0 x (fun q => by simp only [zero_mul, add_zero, H])
  have h10 := hW 1 0 y (fun q => by simp [S])
  have h01 := hW 0 1 z (fun q => by simp [T])
  have h11 := hW 1 1 w (fun q => by
    simp only [one_mul, S, T, ContinuousMap.sub_apply]
    linarith only [hrec q])
  have hc := abs_affineLogPartition_mixed_le ν H S T hCov
  simpa only [h00,h10,h01,h11,regionalLogPartition] using hc

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaPartition
