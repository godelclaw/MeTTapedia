/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.ActiveConnections
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Sum

/-!
# Replica switching under a reference measure

Switching bounds a weighted integral of two marks by a connection event
in the original weighted law with conditional activation labels. The
reference measure is invariant under the orientations. The physical
weight can depend on the orientation through the exact bond factors.
Summable logarithmic ratios allow an exact expansion over finite active
sets even when the family of factors is infinite.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.ReplicaSwitching

section FiniteActiveSets

open Filter Topology

variable {I : Type*}

/-- For nonnegative summable log ratios, the full product probability
assigns this mass to each finite active set. -/
def finiteActiveWeight (l : I → ℝ) (S : Finset I) : ℝ :=
  Real.exp (-(∑' i, l i)) * ∏ i ∈ S, (Real.exp (l i) - 1)

theorem finiteActiveWeight_nonneg (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) (S : Finset I) :
    0 ≤ finiteActiveWeight l S :=
  mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun i _ => sub_nonneg.mpr (Real.one_le_exp (hl i)))

/-- The finite active sets have the exact finite-label marginals.
In particular the case of an empty required set gives normalization. -/
theorem hasSum_finiteActiveWeight_required (l : I → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hs : Summable l) (R : Finset I) :
    HasSum (fun S : Finset I => if R ⊆ S then finiteActiveWeight l S else 0)
      (∏ i ∈ R, (1 - Real.exp (-l i))) := by
  let X (i : I) := Real.exp (l i) - 1
  let L := ∑' i, l i
  have hX (i : I) : 0 ≤ X i := sub_nonneg.mpr (Real.one_le_exp (hl i))
  have hsumX : Summable (fun i => ‖X i‖) := by
    apply (hs.mul_left (Real.exp L)).of_nonneg_of_le (fun i => norm_nonneg _)
    intro i
    have hle : l i ≤ L := by
      simpa [L] using hs.sum_le_tsum {i} (fun j _ => hl j)
    have he : 1 - Real.exp (-l i) ≤ l i := by linarith [Real.add_one_le_exp (-l i)]
    have hh : X i = Real.exp (l i) * (1 - Real.exp (-l i)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (hX i), hh]
    exact (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (hl i))
  have hp := summable_finsetProd_of_summable_norm hsumX
  have hall : Summable (finiteActiveWeight l) := hp.mul_left (Real.exp (-L))
  let f (S : Finset I) := if R ⊆ S then finiteActiveWeight l S else 0
  have hf : Summable f :=
    hall.of_nonneg_of_le (fun S => by dsimp [f]; split_ifs <;> simp [finiteActiveWeight_nonneg l hl])
      (fun S => by dsimp [f]; split_ifs <;> simp [finiteActiveWeight_nonneg l hl])
  have hfinite (T : Finset I) (hRT : R ⊆ T) :
      (∑ S ∈ T.powerset, f S) =
        (∏ i ∈ R, X i) * Real.exp ((∑ i ∈ T, l i) - (∑ i ∈ R, l i) - L) := by
    have hu : (T.powerset.filter fun S => R ⊆ S) = (T \ R).powerset.image (R ∪ ·) := by
      ext S
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hST,hRS⟩
        exact ⟨S \ R, sdiff_subset_sdiff_left R hST, by
          rw [union_comm, sdiff_union_of_subset hRS]⟩
      · rintro ⟨U,hU,rfl⟩
        exact ⟨union_subset hRT (hU.trans sdiff_subset), subset_union_left⟩
    have hd (S : Finset I) (hS : S ∈ (T \ R).powerset) : Disjoint R S :=
      disjoint_sdiff_self_right.mono_right (mem_powerset.mp hS)
    have hi : Set.InjOn (R ∪ ·) ↑((T \ R).powerset) := by
      intro S hS U hU' he
      have hset (A : Finset I) (hA : A ∈ (T \ R).powerset) :
          (R ∪ A) \ R = A := by
        rw [union_sdiff_distrib, sdiff_self]
        change ∅ ∪ (A \ R) = A
        rw [empty_union, sdiff_eq_left.mpr (hd A hA).symm]
      simpa only [hset S hS, hset U hU'] using congrArg (fun A => A \ R) he
    have hsprod : (∑ S ∈ (T \ R).powerset, ∏ i ∈ S, X i) =
        Real.exp ((∑ i ∈ T, l i) - ∑ i ∈ R, l i) := by
      have hs' : (∑ i ∈ T \ R, l i) = (∑ i ∈ T, l i) - ∑ i ∈ R, l i :=
        eq_sub_iff_add_eq.mpr (sum_sdiff hRT)
      rw [← Finset.prod_one_add, ← hs', Real.exp_sum]
      simp only [X, add_sub_cancel]
    change (∑ S ∈ T.powerset, if R ⊆ S then finiteActiveWeight l S else 0) = _
    rw [← sum_filter, hu, sum_image hi]
    calc
      _ = ∑ S ∈ (T \ R).powerset,
          (Real.exp (-L) * ∏ i ∈ R, X i) * ∏ i ∈ S, X i := by
        apply sum_congr rfl
        intro S hS
        change Real.exp (-L) * (∏ i ∈ R ∪ S, X i) = _
        rw [prod_union (hd S hS), mul_assoc]
      _ = _ := by
        rw [← mul_sum, hsprod, mul_comm (Real.exp (-L)), mul_assoc, ← Real.exp_add]
        ring_nf
  have ht₁ := hf.hasSum.comp tendsto_finset_powerset_atTop_atTop
  have ht₂ : Tendsto (fun T : Finset I => ∑ S ∈ T.powerset, f S) atTop
      (𝓝 ((∏ i ∈ R, X i) * Real.exp (-(∑ i ∈ R, l i)))) := by
    have hsum : Tendsto (fun T : Finset I => (∑ i ∈ T, l i) - (∑ i ∈ R, l i) - L)
        atTop (𝓝 (-(∑ i ∈ R, l i))) := by
      have ht : Tendsto (fun T : Finset I => ∑ i ∈ T, l i) atTop (𝓝 L) := hs.hasSum
      simpa only [sub_right_comm L (∑ i ∈ R, l i) L, sub_self, zero_sub] using
        (ht.sub_const (∑ i ∈ R, l i)).sub_const L
    refine ((Real.continuous_exp.continuousAt.tendsto.comp hsum).const_mul
      (∏ i ∈ R, X i)).congr' ?_
    filter_upwards [eventually_ge_atTop R] with T hRT using (hfinite T hRT).symm
  have he := tendsto_nhds_unique ht₁ ht₂
  have he' : (∏ i ∈ R, X i) * Real.exp (-(∑ i ∈ R, l i)) =
      ∏ i ∈ R, (1 - Real.exp (-l i)) := by
    rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    change (Real.exp (l i) - 1) * Real.exp (-l i) = _
    rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (he.trans he') ▸ hf.hasSum

theorem hasSum_finiteActiveWeight (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) (hs : Summable l) :
    HasSum (finiteActiveWeight l) 1 := by
  simpa only [empty_subset, ite_true, prod_empty] using
    hasSum_finiteActiveWeight_required l hl hs ∅

end FiniteActiveSets

section ThreeReplicas

/-- Mean of a column indexed by three replicas. -/
def replicaMean (F : Fin 3 → ℝ) : ℝ := (∑ i, F i) / 3

def replicaCenter (F : Fin 3 → ℝ) (i : Fin 3) : ℝ := F i - replicaMean F

/-- The usual unbiased sample covariance with three observations. -/
def replicaCovariance (F G : Fin 3 → ℝ) : ℝ :=
  (∑ i, replicaCenter F i * replicaCenter G i) / 2

/-- The unbiased third joint cumulant with three observations. -/
def replicaThirdCumulant (F G H : Fin 3 → ℝ) : ℝ :=
  3 / 2 * ∑ i, replicaCenter F i * replicaCenter G i * replicaCenter H i

/-- For independent conditional replicas, the coincidences of replica
indices split the third response into conditional third cumulants, three
conditional covariance terms, and the centered product of the means.
`T` gives the conditional third cumulants, `C₁₂,C₁₃,C₂₃` the conditional
covariances, and `F,G,H` the conditional means of the three marks. -/
theorem replicaThirdCumulant_decomposition (T C₁₂ C₁₃ C₂₃ F G H : Fin 3 → ℝ) :
    (∑ i, (T i + C₁₂ i * H i + C₁₃ i * G i + C₂₃ i * F i + F i * G i * H i)) / 3 -
    (∑ i, ∑ j, if i = j then 0 else
      (C₁₂ i + F i * G i) * H j + (C₁₃ i + F i * H i) * G j +
        (C₂₃ i + G i * H i) * F j) / 6 +
    (∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i * G j * H k else 0) / 3 =
    replicaMean T + replicaCovariance C₁₂ H + replicaCovariance C₁₃ G +
      replicaCovariance C₂₃ F + replicaThirdCumulant F G H := by
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₂₀ : (2 : Fin 3) ≠ 0 := h₀₂.symm
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have h₂₁ : (2 : Fin 3) ≠ 1 := h₁₂.symm
  norm_num [replicaMean, replicaCovariance, replicaThirdCumulant, replicaCenter,
    Fin.sum_univ_three, h₀₂, h₂₀, h₁₂, h₂₁] <;> ring

private lemma replicaCenter_cyclic (F : Fin 3 → ℝ) (i : Fin 3) :
    replicaCenter (fun j => F (j + 1)) i = replicaCenter F (i + 1) := by
  have h₀ : (0 : Fin 3) + 1 = 1 := by decide
  have h₁ : (1 : Fin 3) + 1 = 2 := by decide
  have h₂ : (2 : Fin 3) + 1 = 0 := by decide
  simp only [replicaCenter, replicaMean, Fin.sum_univ_three, h₀, h₁, h₂]
  ring

private lemma replicaCenter_sum_cyclic (F : Fin 3 → ℝ) (i : Fin 3) :
    replicaCenter F i + replicaCenter F (i + 1) + replicaCenter F (i + 1 + 1) = 0 := by
  have h₀ : (0 : Fin 3) + 1 = 1 := by decide
  have h₁ : (1 : Fin 3) + 1 = 2 := by decide
  have h₂ : (2 : Fin 3) + 1 = 0 := by decide
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
    rcases hi with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hi' with rfl | rfl | rfl <;>
    simp only [replicaCenter, replicaMean, Fin.sum_univ_three, h₀, h₁, h₂] <;> ring

/-- Cycling the three labels of one isolated mark annihilates its
centered pairing against any invariant vector. The vector can include
the other centered columns and the weight of the active factors. -/
theorem integral_sum_mul_replicaCenter_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (switch : Ω → Ω) (hs : MeasurePreserving switch ν ν)
    (F A : Ω → Fin 3 → ℝ) (hF : ∀ x i, F (switch x) i = F x (i + 1))
    (hA : ∀ x i, A (switch x) i = A x i)
    (hI : Integrable (fun x => ∑ i, replicaCenter (F x) i * A x i) ν) :
    (∫ x, ∑ i, replicaCenter (F x) i * A x i ∂ν) = 0 := by
  let p (x : Ω) := ∑ i, replicaCenter (F x) i * A x i
  have hc (x : Ω) (i : Fin 3) : replicaCenter (F (switch x)) i = replicaCenter (F x) (i + 1) := by
    rw [show F (switch x) = (fun j => F x (j + 1)) from funext (hF x)]
    exact replicaCenter_cyclic _ _
  have hsum (x : Ω) : p x + p (switch x) + p (switch (switch x)) = 0 := by
    simp only [p, hc, hA, ← sum_add_distrib, ← add_mul, replicaCenter_sum_cyclic, zero_mul, sum_const_zero]
  have hm (f : Ω → ℝ) (hf : Integrable f ν) : (∫ x, f (switch x) ∂ν) = ∫ x, f x ∂ν := by
    rw [← integral_map hs.aemeasurable (by rw [hs.map_eq]; exact hf.aestronglyMeasurable), hs.map_eq]
  let p₁ (x : Ω) := p (switch x)
  let p₂ (x : Ω) := p₁ (switch x)
  have hp : Integrable p ν := hI
  have h₁ : Integrable p₁ ν := hs.integrable_comp_of_integrable hp
  have h₂ : Integrable p₂ ν := hs.integrable_comp_of_integrable h₁
  have hz : (∫ x, ((p + p₁) + p₂) x ∂ν) = 0 := by
    change (∫ x, (p x + p (switch x)) + p (switch (switch x)) ∂ν) = 0
    simp [hsum]
  have h₁p : (∫ x, p₁ x ∂ν) = ∫ x, p x ∂ν := hm p hp
  have h₂p : (∫ x, p₂ x ∂ν) = ∫ x, p₁ x ∂ν := hm p₁ h₁
  rw [integral_add' (hp.add h₁) h₂, integral_add' hp h₁, h₂p, h₁p] at hz
  change (∫ x, p x ∂ν) = 0
  linarith only [hz]

end ThreeReplicas

section DisconnectedCuts

private def matchingWeight (p r s : ℕ) : ℤ :=
  (-1 : ℤ)^(p+s) * ((p+1).descFactorial r : ℤ) * ((p+s).factorial : ℤ)

private lemma matchingWeight_pascal (p r s : ℕ) :
    matchingWeight p r (s+1) + matchingWeight p (r+1) s =
      -((r+s : ℕ) : ℤ) * matchingWeight p r s := by
  have ha : matchingWeight p r (s+1) = -((p+s+1 : ℕ) : ℤ) * matchingWeight p r s := by
    simp only [matchingWeight, ← Nat.add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    ring
  have hb : matchingWeight p (r+1) s = (((p+1 : ℕ) : ℤ) - (r : ℤ)) * matchingWeight p r s := by
    rw [matchingWeight, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hr : r ≤ p+1
    · rw [Nat.cast_sub hr]
      unfold matchingWeight
      ring
    · have hz := Nat.descFactorial_of_lt (show p+1 < r by omega)
      simp [matchingWeight, hz]
  rw [ha,hb]
  push_cast
  ring

private lemma sum_matchingWeight_recurrence (p q : ℕ) :
    (∑ rs ∈ antidiagonal (q+1), ((q+1).choose rs.1 : ℤ) * matchingWeight p rs.1 rs.2) =
      -(q : ℤ) * ∑ rs ∈ antidiagonal q, (q.choose rs.1 : ℤ) * matchingWeight p rs.1 rs.2 := by
  rw [sum_antidiagonal_choose_succ_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro rs hrs
  have hsum := mem_antidiagonal.mp hrs
  have hs : q-rs.1 = rs.2 := by omega
  have hc : q.choose rs.2 = q.choose rs.1 := by
    rw [← hs, Nat.choose_symm (by omega)]
  rw [hc, ← mul_add, matchingWeight_pascal, hsum]
  ring

/-- Pairing r of the p blocks on one side of a cut with r of the q
blocks on the other induces the displayed matching multiplicity.
The signed cumulant coefficients sum to zero for every nontrivial cut. -/
theorem disconnected_cut_coefficient_zero {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    (∑ r ∈ range (q+1), (-1 : ℤ)^(p+q-r-1) * (p.choose r : ℤ) *
      (q.choose r : ℤ) * (r.factorial : ℤ) * ((p+q-r-1).factorial : ℤ)) = 0 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hz : (∑ rs ∈ antidiagonal q, (q.choose rs.1 : ℤ) * matchingWeight p rs.1 rs.2) = 0 := by
    induction q with
    | zero => omega
    | succ q ih =>
      rw [sum_matchingWeight_recurrence]
      by_cases hq' : q = 0
      · simp [hq']
      · rw [ih (by omega),mul_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hz
  refine Eq.trans (sum_congr rfl (fun r hr => ?_)) hz
  have he : p+1+q-r-1=p+(q-r) := by have := mem_range.mp hr; omega
  simp only [matchingWeight, he, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

/-- Average products of block marks over distinct assignments of replica labels. -/
def replicaPermutationAverage {R I : Type*} [Fintype R] [Fintype I]
    (F : I → R → ℝ) (a : I ↪ R) : ℝ :=
  (∑ σ : Equiv.Perm R, ∏ i, F i (σ (a i))) / Fintype.card (Equiv.Perm R)

theorem replicaPermutationAverage_eq {R I : Type*} [Fintype R] [Fintype I]
    (F : I → R → ℝ) (a b : I ↪ R) :
    replicaPermutationAverage F a = replicaPermutationAverage F b := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
  unfold replicaPermutationAverage
  symm
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ ?_
  intro τ
  change (∏ i, F i (τ (b i))) = ∏ i, F i ((τ * σ) (a i))
  simp only [Equiv.Perm.mul_apply, hσ]

/-- Independent uniform permutations on the two sides of a disconnected cut
annihilate the cumulant sum. Each matching across the cut may use its own
assignment of distinct labels on each side before the permutation averages. -/
theorem disconnected_cut_permutation_sum_zero {R : Type*} [Fintype R] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (F : Fin p → R → ℝ) (G : Fin q → R → ℝ)
    (a₀ : Fin p ↪ R) (b₀ : Fin q ↪ R)
    (a : (r : ℕ) → Fin (p.choose r * q.choose r * r.factorial) → Fin p ↪ R)
    (b : (r : ℕ) → Fin (p.choose r * q.choose r * r.factorial) → Fin q ↪ R) :
    (∑ r ∈ range (q + 1), ∑ j : Fin (p.choose r * q.choose r * r.factorial),
      (-1 : ℝ) ^ (p + q - r - 1) * ((p + q - r - 1).factorial : ℝ) *
        (replicaPermutationAverage F (a r j) * replicaPermutationAverage G (b r j))) = 0 := by
  simp_rw [replicaPermutationAverage_eq F _ a₀, replicaPermutationAverage_eq G _ b₀]
  have hcoeff := congrArg (fun z : ℤ => (z : ℝ)) (disconnected_cut_coefficient_zero hp hq)
  push_cast at hcoeff
  calc
    _ = (∑ r ∈ range (q + 1), (-1 : ℝ) ^ (p + q - r - 1) * (p.choose r : ℝ) *
          (q.choose r : ℝ) * (r.factorial : ℝ) * ((p + q - r - 1).factorial : ℝ)) *
        (replicaPermutationAverage F a₀ * replicaPermutationAverage G b₀) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      ring
    _ = 0 := by rw [hcoeff, zero_mul]

end DisconnectedCuts

end Mettapedia.ProbabilityTheory.ReplicaSwitching

namespace Mettapedia.ProbabilityTheory.FiniteWitnesses

variable {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]

/-- The conditional probability of a joint event at a fixed physical configuration. -/
def activationEventWeight (p : E → Ω → ℝ) (S : Set (Ω × (E → Bool))) (x : Ω) : ℝ :=
  ∑ t : E → Bool, if (x,t) ∈ S then activationWeight (fun e => p e x) t else 0

theorem measurable_activationEventWeight (p : E → Ω → ℝ) (hp : ∀ e, Measurable (p e))
    {S : Set (Ω × (E → Bool))} (hS : MeasurableSet S) : Measurable (activationEventWeight p S) := by
  apply Finset.measurable_sum
  intro t _
  exact (measurable_activationWeight p hp t).indicator
    (hS.preimage (measurable_id.prodMk measurable_const))

omit [MeasurableSpace Ω] in
theorem activationEventWeight_mem_Icc (p : E → Ω → ℝ) (S : Set (Ω × (E → Bool)))
    (x : Ω) (hp0 : ∀ e, 0 ≤ p e x) (hp1 : ∀ e, p e x ≤ 1) :
    activationEventWeight p S x ∈ Set.Icc 0 1 := by
  have ht (t : E → Bool) := activationWeight_nonneg hp0 hp1 t
  constructor
  · exact sum_nonneg (fun t _ => by split_ifs <;> first | exact ht t | exact le_rfl)
  · rw [← sum_activationWeight (fun e => p e x)]
    exact sum_le_sum (fun t _ => by split_ifs <;> first | exact ht t | exact le_rfl)

theorem measureReal_activationLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : E → Ω → ℝ) (hp : ∀ e, Measurable (p e)) (hp0 : ∀ e x, 0 ≤ p e x)
    (hp1 : ∀ e x, p e x ≤ 1) {S : Set (Ω × (E → Bool))} (hS : MeasurableSet S) :
    (activationLaw μ p).real S = ∫ x, activationEventWeight p S x ∂μ :=
  ConditionalMoments.measureReal_finiteWeightedExtension μ _ (measurable_activationWeight p hp)
    (fun x t => activationWeight_nonneg (fun e => hp0 e x) (fun e => hp1 e x) t)
    (fun _ => sum_activationWeight _) S hS

theorem measurableSet_activeWalkConnection {X : Type*} [Fintype X] (G : SimpleGraph X)
    (active : Ω → X → Prop) (P Q : Finset X)
    (hm : ∀ S : Finset X, MeasurableSet {z | ∀ i ∈ S, active z i}) :
    MeasurableSet (activeWalkConnection G active P Q) := by
  let I := Σ x : P, Σ y : Q, G.Path x y
  let A (a : I) := {z | ∀ i ∈ a.2.2.val.support.toFinset, active z i}
  have h : activeWalkConnection G active P Q = ⋃ a : I, A a := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,p,hp⟩
      exact Set.mem_iUnion.mpr ⟨⟨⟨x,hx⟩,⟨y,hy⟩,p.toPath⟩,
        fun i hi => hp i (p.support_toPath_subset_support (List.mem_toFinset.mp hi))⟩
    · intro hz
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
      exact ⟨a.1,a.1.property,a.2.1,a.2.1.property,a.2.2.val,
        fun i hi => ha i (List.mem_toFinset.mpr hi)⟩
  rw [h]
  exact MeasurableSet.iUnion (fun a => hm a.2.2.val.support.toFinset)

end Mettapedia.ProbabilityTheory.FiniteWitnesses

namespace Mettapedia.ProbabilityTheory.ReplicaSwitching

open FiniteWitnesses

variable {Ω C E : Type*} [MeasurableSpace Ω] [Fintype C] [Fintype E]

omit [Fintype C] in
theorem bondWeight_eq_mul_activationWeight {w : E → (C → Bool) → ℝ} {b : E → ℝ}
    (σ : C → Bool) (a : E → Bool) (p : E → ℝ) (hs : ∀ e, w e σ * p e + b e = w e σ) :
    bondWeight w b σ a = (∏ e, w e σ) * activationWeight p a := by
  rw [bondWeight, activationWeight, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  cases he : a e
  · simp only [Bool.false_eq_true, ite_false, mul_sub, mul_one]
    linarith only [hs e]
  · simp only [ite_true]
    linarith only [hs e]

private theorem integral_orientationAverage (ν : Measure Ω) (o : (C → Bool) → Ω → Ω)
    (ho : ∀ σ, MeasurePreserving (o σ) ν ν) (f : Ω → ℝ) (hf : Integrable f ν) :
    (∫ x, (∑ σ, f (o σ x)) / (Fintype.card (C → Bool) : ℝ) ∂ν) = ∫ x, f x ∂ν := by
  have hEq (σ : C → Bool) : (∫ x, f (o σ x) ∂ν) = ∫ x, f x ∂ν := by
    rw [← integral_map (ho σ).aemeasurable (by rw [(ho σ).map_eq]; exact hf.aestronglyMeasurable),
      (ho σ).map_eq]
  rw [integral_div, integral_finsetSum (f := fun σ x => f (o σ x)) _
    (fun σ _ => (ho σ).integrable_comp_of_integrable hf)]
  simp_rw [hEq]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

/-- Integrated switching with an actual mark envelope inside the
connected mass. The pair reference need only be invariant under the
prescribed component orientations. -/
theorem abs_integral_mul_le_connected_of_bound [DecidableEq E] (ν : Measure Ω)
    (o : (C → Bool) → Ω → Ω) (ho : ∀ σ, MeasurePreserving (o σ) ν ν)
    (v F G envelope : Ω → ℝ) (w p : E → Ω → ℝ) (b : E → ℝ)
    (support : E → Finset C) (P Q : Finset C) (hb : ∀ e, 0 ≤ b e)
    (hv : ∀ᵐ x ∂ν, 0 ≤ v x ∧ ∀ σ, v (o σ x) = v x)
    (hw : ∀ᵐ x ∂ν, ∀ e σ, b e ≤ w e (o σ x))
    (hs : ∀ᵐ x ∂ν, ∀ e, w e x * p e x + b e = w e x)
    (hdw : ∀ᵐ x ∂ν, ∀ e, DependsOn (fun σ => w e (o σ x)) (support e : Set C))
    (hew : ∀ e x σ, w e (o (fun i => !(σ i)) x) = w e (o σ x))
    (hdF : ∀ᵐ x ∂ν, DependsOn (fun σ => F (o σ x)) (P : Set C))
    (hdG : ∀ᵐ x ∂ν, DependsOn (fun σ => G (o σ x)) (Q : Set C))
    (hoF : ∀ x σ, F (o (fun i => !(σ i)) x) = -F (o σ x))
    (hmarks : ∀ᵐ x ∂ν, ∀ σ, |F (o σ x) * G (o σ x)| ≤ envelope (o σ x))
    (hf : Integrable (fun x => (v x * ∏ e, w e x) * (F x * G x)) ν)
    (hg : Integrable (fun x => (v x * ∏ e, w e x) *
      (envelope x * activationEventWeight p {z | connects support z.2 P Q} x)) ν) :
    |∫ x, (v x * ∏ e, w e x) * (F x * G x) ∂ν| ≤
      ∫ x, (v x * ∏ e, w e x) *
        (envelope x * activationEventWeight p {z | connects support z.2 P Q} x) ∂ν := by
  have he : activationEventWeight p {z | connects support z.2 P Q} =
      @activationEventWeight Ω E _ (Classical.decEq E) p {z | connects support z.2 P Q} :=
    congrArg (fun d => @activationEventWeight Ω E _ d p {z | connects support z.2 P Q}) (Subsingleton.elim _ _)
  rw [he] at hg ⊢
  let _ : DecidableEq E := Classical.decEq E
  let f (x : Ω) := (v x * ∏ e, w e x) * (F x * G x)
  let g (x : Ω) := (v x * ∏ e, w e x) *
    (envelope x * activationEventWeight p {z | connects support z.2 P Q} x)
  let N : ℝ := Fintype.card (C → Bool)
  let avg (u : Ω → ℝ) (x : Ω) := (∑ σ, u (o σ x)) / N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsa : ∀ᵐ x ∂ν, ∀ σ e, w e (o σ x) * p e (o σ x) + b e = w e (o σ x) :=
    ae_all_iff.mpr (fun σ => (ho σ).quasiMeasurePreserving.ae hs)
  have hpt : ∀ᵐ x ∂ν, |avg f x| ≤ avg g x := by
    filter_upwards [hv, hw, hsa, hdw, hdF, hdG, hmarks] with x hx hwb hsplit hdep hF hG hm
    let W (e : E) (σ : C → Bool) := w e (o σ x)
    have h := abs_sum_mul_le_connected_of_bound support W b hb hwb hdep (fun e σ => hew e x σ)
      P Q (fun σ => F (o σ x)) (fun σ => G (o σ x)) (fun σ => envelope (o σ x))
      hF hG (hoF x) hm
    have hfe (σ : C → Bool) : f (o σ x) = v x * ((∏ e, W e σ) * (F (o σ x) * G (o σ x))) := by
      dsimp only [f, W]
      rw [hx.2 σ, mul_assoc]
    have hweights (σ : C → Bool) :
        (∏ e, W e σ) * activationEventWeight p {z | connects support z.2 P Q} (o σ x) =
          ∑ t : E → Bool, if connects support t P Q then bondWeight W b σ t else 0 := by
      unfold activationEventWeight
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      change (∏ e, W e σ) * (if connects support t P Q then activationWeight (fun e => p e (o σ x)) t else 0) = _
      split_ifs
      · exact (bondWeight_eq_mul_activationWeight σ t _ (hsplit σ)).symm
      · rw [mul_zero]
    have hge (σ : C → Bool) : g (o σ x) =
        v x * ∑ t : E → Bool, if connects support t P Q then
          bondWeight W b σ t * envelope (o σ x) else 0 := by
      calc
        _ = v x * (((∏ e, W e σ) *
            activationEventWeight p {z | connects support z.2 P Q} (o σ x)) * envelope (o σ x)) := by
          dsimp only [g, W]
          rw [hx.2 σ]
          ring
        _ = _ := by
          rw [hweights, sum_mul]
          congr 1
          apply sum_congr rfl
          intro t _
          split_ifs <;> simp
    have hgsum : (∑ σ, g (o σ x)) = v x * ∑ t : E → Bool,
        if connects support t P Q then ∑ σ, bondWeight W b σ t * envelope (o σ x) else 0 := by
      simp_rw [hge, ← mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp
    simp only [avg, abs_div, abs_of_nonneg hN.le, hfe, ← mul_sum, abs_mul,
      abs_of_nonneg hx.1, hgsum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hx.1) hN.le
  have hInt (u : Ω → ℝ) (hu : Integrable u ν) : Integrable (avg u) ν :=
    (integrable_finsetSum _ (fun σ _ => (ho σ).integrable_comp_of_integrable hu)).div_const N
  change |∫ x, f x ∂ν| ≤ ∫ x, g x ∂ν
  rw [← integral_orientationAverage ν o ho f hf, ← integral_orientationAverage ν o ho g hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hInt f hf).abs (hInt g hg) hpt)

/-- Integrated switching with the exact conditional flag probabilities.
The unnormalized physical weight on both sides is `v * ∏ w`. All
support and splitting hypotheses can hold on a full reference event. -/
theorem abs_integral_mul_le_connected [DecidableEq E] (ν : Measure Ω)
    (o : (C → Bool) → Ω → Ω) (ho : ∀ σ, MeasurePreserving (o σ) ν ν)
    (v F G : Ω → ℝ) (w p : E → Ω → ℝ) (b : E → ℝ)
    (support : E → Finset C) (P Q : Finset C) {A B : ℝ} (hA : 0 ≤ A) (hb : ∀ e, 0 ≤ b e)
    (hv : ∀ᵐ x ∂ν, 0 ≤ v x ∧ ∀ σ, v (o σ x) = v x)
    (hw : ∀ᵐ x ∂ν, ∀ e σ, b e ≤ w e (o σ x))
    (hs : ∀ᵐ x ∂ν, ∀ e, w e x * p e x + b e = w e x)
    (hdw : ∀ᵐ x ∂ν, ∀ e, DependsOn (fun σ => w e (o σ x)) (support e : Set C))
    (hew : ∀ e x σ, w e (o (fun i => !(σ i)) x) = w e (o σ x))
    (hdF : ∀ᵐ x ∂ν, DependsOn (fun σ => F (o σ x)) (P : Set C))
    (hdG : ∀ᵐ x ∂ν, DependsOn (fun σ => G (o σ x)) (Q : Set C))
    (hoF : ∀ x σ, F (o (fun i => !(σ i)) x) = -F (o σ x))
    (hmarks : ∀ᵐ x ∂ν, ∀ σ, |F (o σ x)| ≤ A ∧ |G (o σ x)| ≤ B)
    (hf : Integrable (fun x => (v x * ∏ e, w e x) * (F x * G x)) ν)
    (hg : Integrable (fun x => (v x * ∏ e, w e x) *
      activationEventWeight p {z | connects support z.2 P Q} x) ν) :
    |∫ x, (v x * ∏ e, w e x) * (F x * G x) ∂ν| ≤
      (A*B) * ∫ x, (v x * ∏ e, w e x) * activationEventWeight p {z | connects support z.2 P Q} x ∂ν := by
  have he (x : Ω) :
      (v x * ∏ e, w e x) * ((A*B) * activationEventWeight p {z | connects support z.2 P Q} x) =
        (A*B) * ((v x * ∏ e, w e x) * activationEventWeight p {z | connects support z.2 P Q} x) := by
    ring
  have hg' : Integrable (fun x => (v x * ∏ e, w e x) *
      ((A*B) * activationEventWeight p {z | connects support z.2 P Q} x)) ν := by
    simp_rw [he]
    exact hg.const_mul _
  have hmarks' : ∀ᵐ x ∂ν, ∀ σ, |F (o σ x) * G (o σ x)| ≤ A*B := by
    filter_upwards [hmarks] with x hx σ
    rw [abs_mul]
    exact mul_le_mul (hx σ).1 (hx σ).2 (abs_nonneg _) hA
  have h := abs_integral_mul_le_connected_of_bound ν o ho v F G (fun _ => A*B)
    w p b support P Q hb hv hw hs hdw hew hdF hdG hoF hmarks' hf hg'
  simp_rw [he] at h
  rwa [integral_const_mul] at h

/-- If two weights have the same disconnected part, their absolute
difference is bounded by the sum of their connected parts. -/
theorem abs_sub_le_connected_parts {a b p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdisc : a * (1 - p) = b * (1 - q)) :
    |a - b| ≤ a * p + b * q := by
  have h : a - b = a * p - b * q := by linarith only [hdisc]
  rw [h]
  exact abs_le.mpr ⟨by linarith only [mul_nonneg ha hp], by linarith only [mul_nonneg hb hq]⟩

private theorem log_div_mul_le_sub_of_le {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : Real.log (b / a) ≤ K) :
    b * Real.log (b / a) ≤ (1 + K) * (b - a) := by
  have hb : 0 < b := ha.trans_le hab
  have he := Real.add_one_le_exp (Real.log (b / a))
  rw [Real.exp_log (div_pos hb ha)] at he
  have hh := (le_div_iff₀ ha).mp he
  calc
    _ ≤ (1 + Real.log (b / a)) * (b - a) := by linarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hK]) (sub_nonneg.mpr hab)

/-- A crude oscillation bound for a log ratio turns absolute density
control into a log comparison. The loss is linear in the oscillation. -/
theorem max_mul_abs_log_div_le_abs_sub {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : |Real.log (a / b)| ≤ K) :
    max a b * |Real.log (a / b)| ≤ (1 + K) * |a - b| := by
  rcases le_total a b with hab | hba
  · have hratio : |Real.log (a / b)| = Real.log (b / a) := by
      rw [abs_of_nonpos (Real.log_nonpos (div_nonneg ha.le hb.le)
        ((div_le_iff₀ hb).mpr (by simpa only [one_mul] using hab))),
        Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring
    rw [hratio] at hK ⊢
    rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact log_div_mul_le_sub_of_le ha hab hK
  · have hratio := abs_of_nonneg (Real.log_nonneg ((one_le_div₀ hb).mpr hba))
    rw [hratio] at hK ⊢
    rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_div_mul_le_sub_of_le hb hba hK

/-- The log rectangle can be controlled by connection probabilities
even when the common disconnected mass vanishes. -/
theorem abs_log_div_le_max_connection {a b p q K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hK : |Real.log (a / b)| ≤ K) (hdisc : a * (1 - p) = b * (1 - q)) :
    |Real.log (a / b)| ≤ (1 + K) * max p q := by
  have hpa : a * p ≤ max a b * max p q :=
    mul_le_mul (le_max_left a b) (le_max_left p q) hp (ha.le.trans (le_max_left a b))
  have hqb : b * q ≤ max a b * max p q :=
    mul_le_mul (le_max_right a b) (le_max_right p q) hq (hb.le.trans (le_max_right a b))
  have hc : |a - b| ≤ max a b * max p q := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hdisc, hqb, mul_nonneg ha.le hp]
    · linarith only [hdisc, hpa, mul_nonneg hb.le hq]
  have hpos : 0 < max a b := ha.trans_le (le_max_left a b)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = max a b * |Real.log (a / b)| := mul_comm _ _
    _ ≤ (1 + K) * |a - b| := max_mul_abs_log_div_le_abs_sub ha hb hK
    _ ≤ (1 + K) * (max a b * max p q) :=
      mul_le_mul_of_nonneg_left hc (by linarith only [hK, abs_nonneg (Real.log (a / b))])
    _ = _ := by ring

omit [Fintype C] [Fintype E] in
/-- Integrating the relative density error with its actual divisor
charges each connected part under its own original weight. -/
theorem integral_relative_error_le_connected_parts (ν : Measure Ω)
    (a b p q : Ω → ℝ)
    (hpos : ∀ᵐ x ∂ν, 0 < a x ∧ 0 < b x)
    (hprob : ∀ᵐ x ∂ν, 0 ≤ p x ∧ 0 ≤ q x)
    (hdisc : ∀ᵐ x ∂ν, a x * (1 - p x) = b x * (1 - q x))
    (ha : Integrable a ν) (hb : Integrable b ν)
    (hp : Integrable (fun x => a x * p x) ν) (hq : Integrable (fun x => b x * q x) ν) :
    (∫ x, a x * |b x / a x - 1| ∂ν) ≤
      (∫ x, a x * p x ∂ν) + ∫ x, b x * q x ∂ν := by
  have he : (fun x => a x * |b x / a x - 1|) =ᵐ[ν] fun x => |a x - b x| := by
    filter_upwards [hpos] with x hx
    rw [← div_self hx.1.ne', ← sub_div, abs_div, abs_of_pos hx.1,
      mul_div_cancel₀ _ hx.1.ne', abs_sub_comm]
  rw [integral_congr_ae he, ← integral_add hp hq]
  apply integral_mono_ae (ha.sub hb).abs (hp.add hq)
  filter_upwards [hpos, hprob, hdisc] with x hax hpx hdx
  exact abs_sub_le_connected_parts hax.1.le hax.2.le hpx.1 hpx.2 hdx

omit [Fintype C] [Fintype E] in
/-- Averaging the log ratio under the first weight still permits the
second connected part to be integrated under its own weight. -/
theorem integral_log_charge_le_connected_parts (ν : Measure Ω)
    (a b p q : Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hpos : ∀ᵐ x ∂ν, 0 < a x ∧ 0 < b x)
    (hprob : ∀ᵐ x ∂ν, 0 ≤ p x ∧ 0 ≤ q x)
    (hsize : ∀ᵐ x ∂ν, |Real.log (a x / b x)| ≤ K)
    (hdisc : ∀ᵐ x ∂ν, a x * (1 - p x) = b x * (1 - q x))
    (hf : Integrable (fun x => a x * |Real.log (a x / b x)|) ν)
    (hp : Integrable (fun x => a x * p x) ν) (hq : Integrable (fun x => b x * q x) ν) :
    (∫ x, a x * |Real.log (a x / b x)| ∂ν) ≤
      (1 + K) * ((∫ x, a x * p x ∂ν) + ∫ x, b x * q x ∂ν) := by
  rw [← integral_add hp hq, ← integral_const_mul]
  apply integral_mono_ae hf ((hp.add hq).const_mul _)
  filter_upwards [hpos, hprob, hsize, hdisc] with x hax hpx hsize hdx
  calc
    _ ≤ max (a x) (b x) * |Real.log (a x / b x)| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ ≤ (1 + K) * |a x - b x| := max_mul_abs_log_div_le_abs_sub hax.1 hax.2 hsize
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (abs_sub_le_connected_parts hax.1.le hax.2.le hpx.1 hpx.2 hdx) (by linarith)

omit [Fintype C] [Fintype E] in
/-- The first conditional moment cancels the normalizer of the shared
exterior when two conditionally independent replicas are both tilted. -/
theorem squared_intermediate_moment_le (ν : Measure Ω) (w : Ω → ℝ)
    (hw : ∀ᵐ x ∂ν, 0 ≤ w x)
    (hfirst : MemLp (fun x => w x ^ (2/3 : ℝ)) (ENNReal.ofReal (3/2)) ν)
    (hsecond : MemLp (fun x => w x ^ (2/3 : ℝ)) (ENNReal.ofReal 3) ν) :
    (∫ x, w x ^ (4/3 : ℝ) ∂ν) ^ 2 ≤
      (∫ x, w x ∂ν) ^ (4/3 : ℝ) * (∫ x, (w x)^2 ∂ν) ^ (2/3 : ℝ) := by
  have hw' : 0 ≤ᵐ[ν] fun x => w x ^ (2/3 : ℝ) := by
    filter_upwards [hw] with x hx using Real.rpow_nonneg hx _
  have hc : (3/2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc hw' hw' hfirst hsecond
  have hleft : (fun x => w x ^ (2/3 : ℝ) * w x ^ (2/3 : ℝ)) =ᵐ[ν] fun x => w x ^ (4/3 : ℝ) := by
    filter_upwards [hw] with x hx
    rw [← Real.rpow_add_of_nonneg hx (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num)]
    norm_num
  have hright : (fun x => (w x ^ (2/3 : ℝ)) ^ (3/2 : ℝ)) =ᵐ[ν] w := by
    filter_upwards [hw] with x hx
    rw [← Real.rpow_mul hx]
    norm_num
  have hright₂ : (fun x => (w x ^ (2/3 : ℝ)) ^ (3 : ℝ)) =ᵐ[ν] fun x => (w x)^2 := by
    filter_upwards [hw] with x hx
    rw [← Real.rpow_mul hx, show (2/3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two]
  rw [integral_congr_ae hleft, integral_congr_ae hright, integral_congr_ae hright₂] at hh
  have hnonneg : 0 ≤ ∫ x, w x ^ (4/3 : ℝ) ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with x hx using Real.rpow_nonneg hx _
  have hs := pow_le_pow_left₀ hnonneg hh 2
  rw [mul_pow, ← Real.rpow_mul_natCast (integral_nonneg_of_ae hw),
    ← Real.rpow_mul_natCast (integral_nonneg fun _ => sq_nonneg _)] at hs
  norm_num at hs
  exact hs

end Mettapedia.ProbabilityTheory.ReplicaSwitching
