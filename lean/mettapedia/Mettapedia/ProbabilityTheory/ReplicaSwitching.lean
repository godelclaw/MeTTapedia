/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Function.DependsOn
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Switching signs in finite graphical expansions

A pair of replicas can be oriented by one sign per exterior component.
For positive factors of these signs, split off a constant lower bound of
each factor. Given the signs, the resulting activation variables have
product weights. A union of active components can be flipped as a whole,
so two odd marks have zero paired contribution on disconnected supports.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.ReplicaSwitching

variable {V E : Type*}

def flip (D : Finset V) (σ : V → Bool) : V → Bool :=
  fun i => if i ∈ D then !(σ i) else σ i

theorem flip_involutive (D : Finset V) : Function.Involutive (flip D) := by
  intro σ
  funext i
  by_cases hi : i ∈ D <;> simp [flip, hi]

/-- The constant part has an inactive flag. The entire remainder has
an active flag, with its original support. -/
def bondWeight [Fintype E] (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (σ : V → Bool) (t : E → Bool) : ℝ :=
  ∏ e, if t e then w e σ - b e else b e

theorem bondWeight_nonneg [Fintype E] (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hw : ∀ e σ, b e ≤ w e σ) (σ : V → Bool) (t : E → Bool) :
    0 ≤ bondWeight w b σ t := by
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact sub_nonneg.mpr (hw e σ)
  · exact hb e

theorem sum_bondWeight [Fintype E] (w : E → (V → Bool) → ℝ) (b : E → ℝ) (σ : V → Bool) :
    (∑ t : E → Bool, bondWeight w b σ t) = ∏ e, w e σ := by
  let a (e : E) (v : Bool) := if v then w e σ - b e else b e
  change (∑ t : E → Bool, ∏ e, a e (t e)) = _
  rw [← Fintype.prod_sum a]
  exact prod_congr rfl (fun e _ => by simp [a])

/-- Prescribing a set of active flags keeps the product of their exact
remainders and sums all other factors back to their original weights. -/
theorem sum_bondWeight_required [Fintype E] (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (σ : V → Bool) (P : Finset E) :
    (∑ t : E → Bool, if ∀ e ∈ P, t e = true then bondWeight w b σ t else 0) =
      (∏ e ∈ P, (w e σ - b e)) * ∏ e ∈ Pᶜ, w e σ := by
  let a (e : E) (v : Bool) := if v then w e σ - b e else if e ∈ P then 0 else b e
  have hterm (t : E → Bool) :
      (if ∀ e ∈ P, t e = true then bondWeight w b σ t else 0) = ∏ e, a e (t e) := by
    split_ifs with h
    · apply prod_congr rfl
      intro e _
      by_cases he : e ∈ P
      · simp [a, h e he]
      · simp [a, he]
    · push Not at h
      obtain ⟨e, he, ht⟩ := h
      symm
      apply prod_eq_zero (mem_univ e)
      simp [a, he, Bool.eq_false_iff.mpr ht]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hsum (e : E) : (∑ v : Bool, a e v) = if e ∈ P then w e σ - b e else w e σ := by
    by_cases he : e ∈ P <;> simp [a, he]
  simp_rw [hsum]
  rw [Finset.prod_ite]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff,
    ← Finset.compl_eq_univ_sdiff]

/-- The joint weight of a marked flag set is bounded by the product
of its activation bounds times the original sign weight. -/
theorem sum_bondWeight_required_le [Fintype E]
    (w : E → (V → Bool) → ℝ) (b q : E → ℝ)
    (σ : V → Bool) (P : Finset E) (hw : ∀ e, 0 ≤ w e σ)
    (hwb : ∀ e ∈ P, 0 ≤ w e σ - b e)
    (hq : ∀ e ∈ P, w e σ - b e ≤ q e * w e σ) :
    (∑ t : E → Bool, if ∀ e ∈ P, t e = true then bondWeight w b σ t else 0) ≤
      (∏ e ∈ P, q e) * ∏ e, w e σ := by
  rw [sum_bondWeight_required]
  calc
    _ ≤ (∏ e ∈ P, q e * w e σ) * ∏ e ∈ Pᶜ, w e σ :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ hwb hq) (prod_nonneg fun e _ => hw e)
    _ = _ := by rw [prod_mul_distrib, mul_assoc, prod_mul_prod_compl]

/-- A bounded Boltzmann potential yields an explicit baseline and
conditional activation bound. -/
theorem exp_activation_le {x K : ℝ} (hx : |x| ≤ K) :
    0 ≤ Real.exp (-x) - Real.exp (-K) ∧
      Real.exp (-x) - Real.exp (-K) ≤ (2*K)*Real.exp (-x) := by
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hx).2
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h₂))
  have he : Real.exp (-(2*K))*Real.exp (-x) ≤ Real.exp (-K) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h₁])
  have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*K))) (Real.exp_pos (-x)).le
  linarith only [he,hb]

/-- Every active support is a clique. -/
def bondGraph (support : E → Finset V) (t : E → Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ e, t e = true ∧ i ∈ support e ∧ j ∈ support e
  symm := ⟨by
    rintro i j ⟨hne, e, he, hi, hj⟩
    exact ⟨hne.symm, e, he, hj, hi⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

def connects (support : E → Finset V) (t : E → Bool) (P Q : Finset V) : Prop :=
  ∃ i ∈ P, ∃ j ∈ Q, (bondGraph support t).Reachable i j

/-- Flipping a union of active components preserves the full graphical
weight. -/
theorem bondWeight_flip [Fintype E]
    (support : E → Finset V) (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hw : ∀ e, DependsOn (w e) (support e : Set V))
    (heven : ∀ e σ, w e (fun i => !(σ i)) = w e σ)
    (D : Finset V) (t : E → Bool)
    (hD : ∀ e, t e = true → support e ⊆ D ∨ Disjoint (support e) D) (σ : V → Bool) :
    bondWeight w b (flip D σ) t = bondWeight w b σ t := by
  apply prod_congr rfl
  intro e _
  cases ht : t e with
  | false => simp
  | true =>
    have h : w e (flip D σ) = w e σ := by
      rcases hD e ht with he | he
      · rw [← heven e σ]
        exact hw e (fun i hi => ite_eq_left (he hi))
      · exact hw e (fun i hi => ite_eq_right (fun hd => Finset.disjoint_left.mp he hi hd))
    simp [h]

/-- Disconnected supports have zero contribution for two odd marks,
with the actual weight of every assignment of active flags. -/
theorem sum_bondWeight_mul_eq_zero [Fintype V] [Fintype E]
    (support : E → Finset V) (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hw : ∀ e, DependsOn (w e) (support e : Set V))
    (heven : ∀ e σ, w e (fun i => !(σ i)) = w e σ)
    (P Q : Finset V) (F G : (V → Bool) → ℝ)
    (hF : DependsOn F (P : Set V)) (hG : DependsOn G (Q : Set V))
    (hodd : ∀ σ, F (fun i => !(σ i)) = -F σ)
    (t : E → Bool) (ht : ¬ connects support t P Q) :
    (∑ σ : V → Bool, bondWeight w b σ t * (F σ * G σ)) = 0 := by
  let J := bondGraph support t
  let D : Finset V := univ.filter (fun i => ∃ p ∈ P, J.Reachable p i)
  have hPD : P ⊆ D := fun i hi => mem_filter.mpr ⟨mem_univ _, i, hi, .rfl⟩
  have hQD : Disjoint Q D := by
    refine Finset.disjoint_left.mpr fun i hi hd => ?_
    obtain ⟨p, hp, hpi⟩ := (mem_filter.mp hd).2
    exact ht ⟨p, hp, i, hi, hpi⟩
  have hD (e : E) (he : t e = true) : support e ⊆ D ∨ Disjoint (support e) D := by
    by_cases hex : ∃ i ∈ support e, i ∈ D
    · left
      obtain ⟨i, hi, hd⟩ := hex
      obtain ⟨p, hp, hpi⟩ := (mem_filter.mp hd).2
      intro j hj
      by_cases hij : i = j
      · exact hij ▸ hd
      have hadj : J.Adj i j := ⟨hij, e, he, hi, hj⟩
      exact mem_filter.mpr ⟨mem_univ _, p, hp, hpi.trans hadj.reachable⟩
    · exact Or.inr (Finset.disjoint_left.mpr (fun i hi hd => hex ⟨i, hi, hd⟩))
  have hflipF (σ : V → Bool) : F (flip D σ) = - F σ :=
    (hF (fun i hi => ite_eq_left (hPD hi))).trans (hodd σ)
  have hflipG (σ : V → Bool) : G (flip D σ) = G σ :=
    hG (fun i hi => ite_eq_right (fun hd => Finset.disjoint_left.mp hQD hi hd))
  let f (σ : V → Bool) := bondWeight w b σ t * (F σ * G σ)
  have hflip (σ : V → Bool) : f (flip D σ) = - f σ := by
    dsimp only [f]
    rw [bondWeight_flip support w b hw heven D t hD, hflipF, hflipG]
    ring
  have hsum := Equiv.sum_comp (flip_involutive D).toPerm f
  change (∑ σ, f (flip D σ)) = ∑ σ, f σ at hsum
  simp_rw [hflip, sum_neg_distrib] at hsum
  change (∑ σ, f σ) = 0
  linarith only [hsum]

/-- An orientation-dependent mark envelope stays inside the connected
sum, so rare marks are integrated with the actual flagged weight. -/
theorem abs_sum_mul_le_connected_of_bound [Fintype V] [Fintype E]
    (support : E → Finset V) (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hwb : ∀ e σ, b e ≤ w e σ)
    (hw : ∀ e, DependsOn (w e) (support e : Set V))
    (heven : ∀ e σ, w e (fun i => !(σ i)) = w e σ)
    (P Q : Finset V) (F G envelope : (V → Bool) → ℝ)
    (hF : DependsOn F (P : Set V)) (hG : DependsOn G (Q : Set V))
    (hodd : ∀ σ, F (fun i => !(σ i)) = -F σ)
    (hmark : ∀ σ, |F σ * G σ| ≤ envelope σ) :
    |∑ σ : V → Bool, (∏ e, w e σ) * (F σ * G σ)| ≤
      ∑ t : E → Bool, if connects support t P Q then
        ∑ σ, bondWeight w b σ t * envelope σ else 0 := by
  have hex : (∑ σ : V → Bool, (∏ e, w e σ) * (F σ * G σ)) =
      ∑ t : E → Bool, ∑ σ, bondWeight w b σ t * (F σ * G σ) := by
    simp_rw [← sum_bondWeight w b, sum_mul]
    exact sum_comm
  rw [hex]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  by_cases ht : connects support t P Q
  · rw [ite_eq_left ht]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro σ _
    have hweight := bondWeight_nonneg w b hb hwb σ t
    rw [abs_mul, abs_of_nonneg hweight]
    exact mul_le_mul_of_nonneg_left (hmark σ) hweight
  · rw [ite_eq_right ht, sum_bondWeight_mul_eq_zero support w b hw heven P Q F G hF hG hodd t ht,
      abs_zero]

/-- The connected part alone bounds the exact paired expectation.
The weights on the right retain both active and inactive factors. -/
theorem abs_sum_mul_le_connected [Fintype V] [Fintype E]
    (support : E → Finset V) (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hwb : ∀ e σ, b e ≤ w e σ)
    (hw : ∀ e, DependsOn (w e) (support e : Set V))
    (heven : ∀ e σ, w e (fun i => !(σ i)) = w e σ)
    (P Q : Finset V) (F G : (V → Bool) → ℝ)
    (hF : DependsOn F (P : Set V)) (hG : DependsOn G (Q : Set V))
    (hodd : ∀ σ, F (fun i => !(σ i)) = -F σ)
    {A B : ℝ} (hA : 0 ≤ A) (hFb : ∀ σ, |F σ| ≤ A) (hGb : ∀ σ, |G σ| ≤ B) :
    |∑ σ : V → Bool, (∏ e, w e σ) * (F σ * G σ)| ≤
      (A*B) * ∑ t : E → Bool, if connects support t P Q then ∑ σ, bondWeight w b σ t else 0 := by
  apply (abs_sum_mul_le_connected_of_bound support w b hb hwb hw heven P Q F G
      (fun _ => A*B) hF hG hodd (fun σ => by
        rw [abs_mul]
        exact mul_le_mul (hFb σ) (hGb σ) (abs_nonneg _) hA)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs with ht
  · rw [← sum_mul, mul_comm]
  · rw [mul_zero]

/-- A nonnegative localized weight on the second support stays in the
connected sum. This applies to distinct local density factors in the two
replicas, even when their ratio has no uniform bound. -/
theorem abs_sum_mul_le_connected_weighted [Fintype V] [Fintype E]
    (support : E → Finset V) (w : E → (V → Bool) → ℝ) (b : E → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hwb : ∀ e σ, b e ≤ w e σ)
    (hw : ∀ e, DependsOn (w e) (support e : Set V))
    (heven : ∀ e σ, w e (fun i => !(σ i)) = w e σ)
    (P Q : Finset V) (F G : (V → Bool) → ℝ)
    (hF : DependsOn F (P : Set V)) (hG : DependsOn G (Q : Set V))
    (hodd : ∀ σ, F (fun i => !(σ i)) = -F σ)
    {A : ℝ} (hFb : ∀ σ, |F σ| ≤ A) (hG₀ : ∀ σ, 0 ≤ G σ) :
    |∑ σ : V → Bool, (∏ e, w e σ) * (F σ * G σ)| ≤
      A * ∑ t : E → Bool, if connects support t P Q then
        ∑ σ, bondWeight w b σ t * G σ else 0 := by
  apply (abs_sum_mul_le_connected_of_bound support w b hb hwb hw heven P Q F G
      (fun σ => A * G σ) hF hG hodd (fun σ => by
        rw [abs_mul, abs_of_nonneg (hG₀ σ)]
        exact mul_le_mul_of_nonneg_right (hFb σ) (hG₀ σ))).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs with ht
  · rw [mul_sum]
    apply sum_congr rfl
    intro σ _
    ring
  · rw [mul_zero]

section ProductReference

variable {X C : Type*} [MeasurableSpace X] [Fintype V]

/-- Orient a pair of configurations, using one common swap decision
for the coordinates attached to each component. -/
def orient (component : V → C) (σ : C → Bool) (x : V → X × X) : V → X × X :=
  fun i => if σ (component i) then (x i).swap else x i

theorem measurePreserving_orient (μ : V → Measure X) [∀ i, SigmaFinite (μ i)]
    (component : V → C) (σ : C → Bool) :
    MeasurePreserving (orient component σ)
      (Measure.pi (fun i => (μ i).prod (μ i))) (Measure.pi (fun i => (μ i).prod (μ i))) := by
  let f (i : V) (x : X × X) := if σ (component i) then x.swap else x
  change MeasurePreserving (fun (x : V → X × X) i => f i (x i)) _ _
  apply measurePreserving_pi
  intro i
  cases h : σ (component i) with
  | false =>
    rw [show f i = id by funext x; simp [f, h]]
    exact MeasurePreserving.id _
  | true =>
    rw [show f i = Prod.swap by funext x; simp [f, h]]
    exact Measure.measurePreserving_swap

/-- Averaging over exterior signs preserves the literal reference
integral, including any density or pattern indicator in the integrand. -/
theorem integral_orient_average [Fintype C] (μ : V → Measure X) [∀ i, SigmaFinite (μ i)]
    (component : V → C) (F : (V → X × X) → ℝ)
    (hF : Integrable F (Measure.pi (fun i => (μ i).prod (μ i)))) :
    let ν := Measure.pi (fun i => (μ i).prod (μ i))
    (∫ x, ((∑ σ : C → Bool, F (orient component σ x)) / (Fintype.card (C → Bool) : ℝ)) ∂ν) =
      ∫ x, F x ∂ν := by
  intro ν
  have hσ (σ : C → Bool) : MeasurePreserving (orient component σ) ν ν :=
    measurePreserving_orient μ component σ
  have hInt (σ : C → Bool) : Integrable (fun x => F (orient component σ x)) ν :=
    (hσ σ).integrable_comp_of_integrable hF
  have hEq (σ : C → Bool) : (∫ x, F (orient component σ x) ∂ν) = ∫ x, F x ∂ν := by
    rw [← integral_map (hσ σ).aemeasurable (by rw [(hσ σ).map_eq]; exact hF.aestronglyMeasurable),
      (hσ σ).map_eq]
  rw [integral_div, integral_finsetSum _ (fun σ _ => hInt σ)]
  simp_rw [hEq]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

end ProductReference

end Mettapedia.ProbabilityTheory.ReplicaSwitching
