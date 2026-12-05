/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCollarWindingSource
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWindingSource
import Mettapedia.QuantumTheory.YangMills.WilsonWindingSupportBudget

/-!
# Guarded Wilson winding interfaces on a fixed cap

Subtracting the energy at a common free profile removes every unchanged or
purely exterior winding pair from a change of boundary data. The surviving
terms carry their full physical supports, including the retained inputs.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.WilsonCapInterface

open Finset
open MeasureTheory
open scoped Classical InnerProductSpace Quaternion
open Mettapedia.Combinatorics.PolymerGas
open Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonAveragedRegional
open SU2WilsonAveragedRooted (RootIndex Tangent rootedChart)
open SU2WilsonAveragedResolvent (origin)
open WilsonConditionalWinding WilsonConditionalWindingSource
open WilsonKineticReference (factorDecayRate)
open WilsonKineticWinding
open WilsonGaussianSourceLocality (frozenSpatialRate)
open WilsonWindingSupportBudget

private theorem abs_pairTerm_le (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (A : Tangent n) :
    |pairTerm n j V p k l A| ≤ pairMajorant j p.2.1.1 p.2.1.2 k l 0 := by
  let x := WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p k)
  let y := WilsonKineticCompletion.chord (integerBased (rootedChart n V A) p l)
  have hxy : |⟪x, y⟫_ℝ| ≤ 4 :=
    (abs_real_inner_le_norm x y).trans <| calc
      ‖x‖ * ‖y‖ ≤ 2 * 2 := mul_le_mul (norm_chord_le_two _) (norm_chord_le_two _)
        (norm_nonneg y) (by norm_num)
      _ = 4 := by norm_num
  unfold pairTerm pairMajorant
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_zero, mul_one]
  calc
    _ ≤ (1 / 2) * (2 * ‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ *
        ‖factorCoefficient j p.2.1.1 p.2.1.2 l‖) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pairCoefficient_abs ..) (by norm_num))
        hxy (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A boundary change with the value at a common free profile subtracted.
The four corners use the same rooted coordinates and retained field. -/
def pairRectangle (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (k l : Offset) (A₁ A₂ B₁ B₂ : Tangent n) : ℝ :=
  (pairTerm n j V p k l A₁ - pairTerm n j V p k l A₂) -
    (pairTerm n j V p k l B₁ - pairTerm n j V p k l B₂)

/-- A word that misses either change cancels on the literal four corners. -/
theorem pairRectangle_eq_zero_of_misses (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) (D B : Finset (RootIndex n))
    (A₁ A₂ B₁ B₂ : Tangent n)
    (hA : ∀ i ∉ D, A₁ i = A₂ i) (hB : ∀ i ∉ D, B₁ i = B₂ i)
    (h₁ : ∀ i ∉ B, A₁ i = B₁ i) (h₂ : ∀ i ∉ B, A₂ i = B₂ i)
    (hmiss : Disjoint (pairRootSupport n p k l) D ∨ Disjoint (pairRootSupport n p k l) B) :
    pairRectangle n j V p k l A₁ A₂ B₁ B₂ = 0 := by
  unfold pairRectangle
  rcases hmiss with hd | hb
  · rw [pairTerm_depends n j V p k l A₁ A₂ (fun i hi => hA i (disjoint_left.mp hd hi)),
      pairTerm_depends n j V p k l B₁ B₂ (fun i hi => hB i (disjoint_left.mp hd hi)),
      sub_self, sub_self, sub_self]
  · rw [pairTerm_depends n j V p k l A₁ B₁ (fun i hi => h₁ i (disjoint_left.mp hb hi)),
      pairTerm_depends n j V p k l A₂ B₂ (fun i hi => h₂ i (disjoint_left.mp hb hi)), sub_self]

/-- Each surviving pair reads both changes. Its pointwise bound applies to
arbitrary held group angles in the rooted chart. -/
theorem abs_pairRectangle_le (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (D B : Finset (RootIndex n)) {R : ℝ}
    (hsep : ∀ i ∈ D, ∀ b ∈ B, R ≤ dist (origin n 0 i) (origin n 0 b))
    (A₁ A₂ B₁ B₂ : Tangent n)
    (hA : ∀ i ∉ D, A₁ i = A₂ i) (hB : ∀ i ∉ D, B₁ i = B₂ i)
    (h₁ : ∀ i ∉ B, A₁ i = B₁ i) (h₂ : ∀ i ∉ B, A₂ i = B₂ i) :
    |pairRectangle n j V p k l A₁ A₂ B₁ B₂| ≤
      if R ≤ (pairCost k l : ℝ) then 4 * pairMajorant j p.2.1.1 p.2.1.2 k l 0 else 0 := by
  split_ifs with hR
  · unfold pairRectangle
    have hA' := (abs_sub _ _).trans
      (add_le_add (abs_pairTerm_le n j V p k l A₁) (abs_pairTerm_le n j V p k l A₂))
    have hB' := (abs_sub _ _).trans
      (add_le_add (abs_pairTerm_le n j V p k l B₁) (abs_pairTerm_le n j V p k l B₂))
    exact (abs_sub _ _).trans ((add_le_add hA' hB').trans_eq (by ring))
  · rw [pairRectangle_eq_zero_of_misses n j V p k l D B A₁ A₂ B₁ B₂ hA hB h₁ h₂, abs_zero]
    by_cases hD : Disjoint (pairRootSupport n p k l) D
    · exact Or.inl hD
    · obtain ⟨i, hi⟩ := not_disjoint_iff_nonempty_inter.mp hD
      exact Or.inr (disjoint_left.mpr fun b hb hbB =>
        hR ((hsep i (mem_inter.mp hi).2 b hbB).trans
          (pairRootSupport_diameter_le n p k l i b (mem_inter.mp hi).1 hb)))

/-- The complete winding-pair row after subtracting the common free profile.
The weight counts current and retained reads before summing the integer
offsets. The same constant works for every mask and incidence link. -/
theorem has_full_pairRectangle_incidence_bound (n j : ℕ) (V : Field n)
    (D B : Finset (RootIndex n)) {R : ℝ}
    (hsep : ∀ i ∈ D, ∀ b ∈ B, R ≤ dist (origin n 0 i) (origin n 0 b))
    (A₁ A₂ B₁ B₂ : Tangent n)
    (hA : ∀ i ∉ D, A₁ i = A₂ i) (hB : ∀ i ∉ D, B₁ i = B₂ i)
    (h₁ : ∀ i ∉ B, A₁ i = B₁ i) (h₂ : ∀ i ∉ B, A₂ i = B₂ i)
    (T : Finset (Plaquette 4 (doubleIndex n))) (v : Link 4 (doubleIndex (doubleIndex n))) :
    let f (q : Offset × Offset) := ∑ p ∈ T,
      if v ∈ physicalPairSupport p q.1 q.2 then
        Real.exp (4 * frozenSpatialRate * ((physicalPairSupport p q.1 q.2).card +
          treeLength (physicalPairSupport p q.1 q.2))) *
          |pairRectangle n j V p q.1 q.2 A₁ A₂ B₁ B₂| else 0
    Summable f ∧
      (∑' q, f q) ≤ (408 * Real.exp (factorDecayRate / 8) * pairBudget 1) *
        Real.exp (-(factorDecayRate / 128) * R) := by
  intro f
  have hpos (q : Offset × Offset) : 0 ≤ f q := by
    apply sum_nonneg
    intro p _
    split_ifs <;> positivity
  have hle (q : Offset × Offset) : f q ≤ 4 * guardedPairIncidence n j v 0 R q.1 q.2 := by
    unfold guardedPairIncidence
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun p _ _ => ?_)).trans ?_
    · split_ifs <;> positivity
    · apply sum_le_sum
      intro p _
      by_cases hv : v ∈ physicalPairSupport p q.1 q.2
      · have h := abs_pairRectangle_le n j V p q.1 q.2 D B hsep A₁ A₂ B₁ B₂ hA hB h₁ h₂
        by_cases hR : R ≤ (pairCost q.1 q.2 : ℝ)
        · simp only [hv, hR, and_self, ite_true] at h ⊢
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        · simp only [hR, ite_false] at h
          simp only [hv, hR, and_false, ite_true, ite_false, mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h
      · simp [hv]
  obtain ⟨hs, hsum⟩ := has_full_guardedPairIncidence_budget n j v 0 R
  have hs₄ := hs.mul_left (4 : ℝ)
  have hf : Summable f := hs₄.of_nonneg_of_le hpos hle
  refine ⟨hf, (hf.tsum_le_tsum hle hs₄).trans ?_⟩
  rw [tsum_mul_left]
  nlinarith only [hsum]

/-- A far edit of the complete winding energy changes a log partition by
its exact value at the common free profile, up to a guard error per edited
link. The base measure may include cap weights and any common reweighting. -/
theorem abs_logPartition_sub_profile_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [NeZero μ] (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D B : Finset (Link 4 (doubleIndex n))) {R : ℝ} (hR : 2 < R)
    (hsep : ∀ b ∈ B, ∀ i ∈ D, R ≤ dist b i)
    (U₁ U₂ : Ω → Field (doubleIndex n)) (b₁ b₂ : Field (doubleIndex n))
    (hU : ∀ x e, e ∉ B → U₁ x e = U₂ x e) (hb : ∀ e ∉ B, b₁ e = b₂ e)
    (h₁ : ∀ x e, e ∉ D → U₁ x e = b₁ e) (h₂ : ∀ x e, e ∉ D → U₂ x e = b₂ e)
    (g : Ω → ℝ) (c : ℝ)
    (hZ₁ : Integrable (fun x => Real.exp (g x + c * integerEnergy j T (U₁ x))) μ)
    (hZ₂ : Integrable (fun x => Real.exp (g x + c * integerEnergy j T (U₂ x))) μ) :
    |(Real.log (∫ x, Real.exp (g x + c * integerEnergy j T (U₁ x)) ∂μ) -
      Real.log (∫ x, Real.exp (g x + c * integerEnergy j T (U₂ x)) ∂μ)) -
        c * (integerEnergy j T b₁ - integerEnergy j T b₂)| ≤
      |c| * (24 * WilsonKineticResponse.pairResponseBudget 1 * B.card *
        Real.exp (-(factorDecayRate / 1024) * R)) := by
  let E := integerEnergy j T
  let F (U : Ω → Field (doubleIndex n)) (x : Ω) := g x + c * E (U x)
  have he (U : Ω → Field (doubleIndex n)) (b : Field (doubleIndex n)) (x : Ω) :
      Real.exp (F U x - c * E b) = Real.exp (-(c * E b)) * Real.exp (F U x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hI₁ : Integrable (fun x => Real.exp (F U₁ x - c * E b₁)) μ := by
    simp only [he]
    exact hZ₁.const_mul _
  have hI₂ : Integrable (fun x => Real.exp (F U₂ x - c * E b₂)) μ := by
    simp only [he]
    exact hZ₂.const_mul _
  have hd := abs_log_integral_exp_sub_le μ (fun x => F U₁ x - c * E b₁)
    (fun x => F U₂ x - c * E b₂) hI₁ hI₂ (ae_of_all μ fun x => by
      have h := WilsonCollarWindingSource.mixed_source_delta_le_of_separated_exterior
        n j T B D hR hsep (U₁ x) (U₂ x) b₁ b₂ (hU x) hb (h₁ x) (h₂ x)
      rw [show (F U₁ x - c * E b₁) - (F U₂ x - c * E b₂) =
        c * ((E (U₁ x) - E (U₂ x)) - (E b₁ - E b₂)) by dsimp [F]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg c))
  simp only [he, integral_const_mul] at hd
  rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hZ₁).ne',
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hZ₂).ne', Real.log_exp, Real.log_exp] at hd
  convert hd using 2
  dsimp only [F, E]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonCapInterface
