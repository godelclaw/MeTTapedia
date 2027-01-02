import Mettapedia.Combinatorics.PolymerGas.CoverLog

/-!
# Weighted estimates at selected primary objects

Charge a component to a prescribed primary object. Only the sum of
additional terms is charged for its possible attachments. A single
envelope applies to all choices of the signed activities dominated by
the input bounds. The choice can vary independently for each component.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {X R : Type*} (W : Finset X → ℝ) (supp : R → Finset X)
variable (hw : ∀ X, 1 ≤ W X)
  (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)

variable [DecidableEq R]

/-- Pull a spatial weight back to labels and add an exponential allowance
per distinct site. Use a product over the labels for possibly disconnected
sets. No estimate on the cost of joining distant supports is assumed. -/
def footprintWeight (σ : ℝ) (hs : 0 ≤ σ) : UnionWeight R :=
  supportCardinalityCostWeight supp σ hs (fun i => Real.log (W (supp i)))
    (fun _ => Real.log_nonneg (hw _))

private theorem footprintWeight_apply (σ : ℝ) (hs : 0 ≤ σ) (S : Finset R) :
    footprintWeight W supp hw σ hs S =
      (∏ i ∈ S, W (supp i)) * Real.exp ((S.biUnion supp).card * σ) := by
  unfold footprintWeight supportCardinalityCostWeight
  dsimp only
  rw [Real.exp_add, Real.exp_sum, mul_comm, mul_comm σ]
  exact congrArg (· * _) (prod_congr rfl fun i _ =>
    Real.exp_log (lt_of_lt_of_le zero_lt_one (hw _)))

variable [Fintype R]

include hw hu in
theorem connected_footprint_le (S : Finset R) (hS : S ∈ connectedPlaquettes supp) :
    W (S.biUnion supp) ≤ ∏ i ∈ S, W (supp i) := by
  apply connected_finset_induction (plaquetteGraph supp)
    (P := fun U => W (U.biUnion supp) ≤ ∏ i ∈ U, W (supp i)) ?_ ?_ S (mem_filter.mp hS).2
  · intro i
    simp
  · intro U i hi _ hhit ih
    obtain ⟨j, hj, hij⟩ := hhit
    obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp hij.2
    have h : ¬Disjoint (supp i) (U.biUnion supp) :=
      not_disjoint_iff.mpr ⟨x, hxi, mem_biUnion.mpr ⟨j, hj, hxj⟩⟩
    rw [biUnion_insert, prod_insert hi]
    exact (hu _ _ h).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (hw _)))

namespace CoverGas

variable {C A : Type*} (G : CoverGas A X C) (P : C → ℝ) (ρ : R → ℝ)

/-- The regular part uses the full negative-activity logarithm. -/
def mixedBound : Mixed supp G → ℝ :=
  Sum.elim (fun i => P i.1) (fun S => 2 * |regularLog supp (-ρ) S.1|)

/-- An envelope for each signed activity of the regrouped gas. -/
def componentBound (U : Finset (Mixed supp G)) : ℝ :=
  ∏ i ∈ U, mixedBound supp G P ρ i

private theorem mixedBound_nonneg (hp : ∀ i ∈ G.pool, 0 ≤ P i)
    (v : Mixed supp G) : 0 ≤ mixedBound supp G P ρ v := by
  cases v with
  | inl i => exact hp _ i.2
  | inr S => exact mul_nonneg (by norm_num) (abs_nonneg _)

include hu in
private theorem mixed_hit {σ d p : ℝ} (hs : 0 ≤ σ)
    (hh : ∀ x, ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      footprintWeight W supp hw σ hs S * |regularLog supp (-ρ) S| ≤ d)
    (hp : ∀ x, ∑ i ∈ G.pool with x ∈ G.foot i,
      W (G.foot i) * P i * Real.exp ((G.foot i).card * σ) ≤ p)
    (w : R → ℝ) (x : X) :
    let H := withRegular supp w G
    ∑ i : Mixed supp G with x ∈ H.foot i,
      W (H.foot i) * mixedBound supp G P ρ i * Real.exp ((H.foot i).card * σ) ≤ p + 2 * d := by
  dsimp only
  rw [sum_filter, Fintype.sum_sum_type]
  apply add_le_add
  · have h := hp x
    rw [sum_filter, sum_subtype (F := inferInstanceAs (Fintype ↥G.pool)) G.pool
      (p := fun i => i ∈ G.pool) (fun _ => Iff.rfl)] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left (hh x) (by norm_num : (0 : ℝ) ≤ 2)
    rw [sum_filter, sum_subtype (F := inferInstanceAs (Fintype ↥(connectedPlaquettes supp)))
      (connectedPlaquettes supp)
      (p := fun S => S ∈ connectedPlaquettes supp) (fun _ => Iff.rfl), mul_sum] at h
    apply le_trans _ h
    apply sum_le_sum
    intro S _
    simp only [mixedBound, withRegular, Sum.elim_inr, footprintWeight_apply, plaquetteSupport]
    by_cases h : x ∈ S.val.biUnion supp
    · simp only [h, ↓reduceIte]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (connected_footprint_le W supp hw hu _ S.2)
          (mul_nonneg (by norm_num) (abs_nonneg _))) (Real.exp_pos _).le)
      exact le_of_eq (by ring)
    · simp [h]

section
variable {V : Type*} [DecidableEq V] [Fintype V] (H : CoverGas A X V)

include hw hu in
/-- Uniform envelope for attachments. The hit test can distinguish
individual roots even when several roots have identical footprints. -/
theorem local_hit {ε σ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ σ)
    (b : V → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hit : ∀ x, ∑ i : V with x ∈ H.foot i,
      W (H.foot i) * b i * Real.exp ((H.foot i).card * σ) ≤ ε * σ)
    (T : Finset V) (r : Finset V → Prop) [DecidablePred r]
    (hr : ∀ U ∈ H.dress.pool, r U → ∃ i ∈ T, i ∈ U) :
    ∑ U ∈ H.dress.pool with r U ∧ 1 < U.card,
      W (H.dress.foot U) * (∏ i ∈ U, b i) ≤
      ε * ∑ i ∈ T, W (H.foot i) * b i * Real.exp ((H.foot i).card * σ) := by
  have hn (Y) : 0 ≤ W Y := zero_le_one.trans (hw _)
  let price := fun U => W (H.dress.foot U) * (∏ i ∈ U, b i)
  have hh (U) : 0 ≤ price U := mul_nonneg (hn _) (prod_nonneg fun i _ => hb i)
  have heq : ∀ U, |price U| = price U := fun U => abs_of_nonneg (hh U)
  have hw0 (i) : 0 ≤ W (H.foot i) * b i := mul_nonneg (hn _) (hb i)
  have hp' : ∀ U ∈ H.dress.pool, 1 < U.card →
      1 * |price U| ≤ ∏ i ∈ U, W (H.foot i) * b i := by
    intro U hU _
    rw [one_mul, heq, prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (connected_footprint_le W H.foot hw hu U (mem_filter.mp hU).1)
      (prod_nonneg fun i _ => hb i)
  have h := connected_remainder_small H.foot zero_le_one hw0 he he' hs
    (a := fun i => (H.foot i).card * σ) hit (fun _ => le_rfl)
    (fun _ hU => (mem_filter.mp hU).1) hp'
    T r hr
  simp only [one_mul, heq] at h
  exact h

omit [Fintype V] in
/-- Each component may use its own maximizing background. Only
corrections on the component's primary choices must be bounded. -/
theorem correction_bound (a : V → Finset V → ℝ) (b : V → ℝ)
    (hp : ∀ i ∈ H.pool, |H.weight i| ≤ b i) (U : Finset V)
    (ha : ∀ v ∈ U, v ∉ H.pool →
      |a v (H.primary U)| ≤ 1 ∧ 2 * |a v (H.primary U)| ≤ b v) :
    |∏ i ∈ U, H.correctedWeight a i (H.primary U)| ≤ ∏ i ∈ U, b i := by
  rw [abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro v hv
  by_cases h : v ∈ H.pool
  · rw [correctedWeight, ite_eq_left h]
    exact hp v h
  · rw [correctedWeight, ite_eq_right h]
    exact (Real.abs_exp_sub_one_le (ha v hv h).1).trans (ha v hv h).2

end

include hw hu in
private theorem component_hit {ε σ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ σ)
    (hp : ∀ i ∈ G.pool, 0 ≤ P i)
    (w : R → ℝ)
    (hit : ∀ x, ∑ i : Mixed supp G with x ∈ (withRegular supp w G).foot i,
      W ((withRegular supp w G).foot i) * mixedBound supp G P ρ i *
        Real.exp (((withRegular supp w G).foot i).card * σ) ≤ ε * σ)
    (T : Finset ↥G.pool) :
    let H := withRegular supp w G
    ∑ U ∈ H.dress.pool with (∃ i ∈ T, Sum.inl i ∈ U) ∧ 1 < U.card,
      W (H.dress.foot U) * componentBound supp G P ρ U ≤
      ε * ∑ i ∈ T, W (G.foot i.1) * P i.1 * Real.exp ((G.foot i.1).card * σ) := by
  let H := withRegular supp w G
  have hr : ∀ U ∈ H.dress.pool, (∃ i ∈ T, Sum.inl i ∈ U) →
      ∃ v ∈ T.image (Sum.inl : ↥G.pool → Mixed supp G), v ∈ U := by
    rintro U _ ⟨i, hi, hi'⟩
    exact ⟨_, mem_image_of_mem _ hi, hi'⟩
  have h := local_hit W hw hu H he he' hs (mixedBound supp G P ρ)
    (mixedBound_nonneg supp G P ρ hp) hit
    (T.image Sum.inl) (fun U => ∃ i ∈ T, Sum.inl i ∈ U) hr
  rw [sum_image Sum.inl_injective.injOn] at h
  exact h

include hu in
/-- The selected primary objects pay only a fraction ε of their
inflated price for all components with at least one additional object.
The logarithmic reserve per site is σ on the primary labels and σ + d
on the regular labels. The hit bounds are imposed on their envelopes,
before the choice of actual signed activities or of the selected roots.
The pool and footprints are independent of all activities, so the final
sum uses zero regular weights to specify just the indexing sets. -/
theorem attachment_estimate {ε σ p d : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ σ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hsmall : p + 2 * d ≤ ε * σ)
    (hne : ∀ i, (supp i).Nonempty)
    (hp : ∀ i ∈ G.pool, 0 ≤ P i) (hρ : ∀ i, 0 ≤ ρ i)
    (hprim : ∀ x, ∑ i ∈ G.pool with x ∈ G.foot i,
      W (G.foot i) * P i * Real.exp ((G.foot i).card * σ) ≤ p)
    (hreg : ∀ x, ∑ i : R with x ∈ supp i,
      W (supp i) * ρ i * Real.exp ((supp i).card * (σ + d)) ≤ d) :
    (∀ x, ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      footprintWeight W supp hw σ hs S * |regularLog supp (-ρ) S| ≤ d) ∧
    (∀ u : C → ℝ, (∀ i ∈ G.pool, |u i| ≤ P i) →
      ∀ w : R → ℝ, (∀ i, |w i| ≤ ρ i) →
      (∀ L, 0 < partitionFunction (plaquetteGraph supp) w L) ∧
      ∀ U, |(withRegular supp w (G.reweight u)).dress.weight U| ≤ componentBound supp G P ρ U) ∧
    ∀ T : Finset ↥G.pool,
      let H := withRegular supp (fun _ => 0) G
      ∑ U ∈ H.dress.pool with (∃ i ∈ T, Sum.inl i ∈ U) ∧ 1 < U.card,
        W (H.dress.foot U) * componentBound supp G P ρ U ≤
        ε * ∑ i ∈ T, W (G.foot i.1) * P i.1 * Real.exp ((G.foot i.1).card * σ) := by
  have hh : ∀ x, ∑ i : R with x ∈ supp i, footprintWeight W supp hw σ hs {i} * ρ i *
      Real.exp ((supp i).card * d) ≤ d := by
    intro x
    apply le_trans _ (hreg x)
    apply sum_le_sum
    intro i _
    simp only [footprintWeight_apply, prod_singleton, singleton_biUnion, mul_add, Real.exp_add]
    exact le_of_eq (by ring)
  obtain ⟨hl, hm⟩ := regularLog_envelope supp (footprintWeight W supp hw σ hs)
    (a := fun i => (supp i).card * d) hne hρ hd hd' hh (fun _ => le_rfl)
  refine ⟨hl, ?_, ?_⟩
  · intro u hu w hw
    obtain ⟨hpos, _, hc⟩ := hm w hw
    refine ⟨hpos, ?_⟩
    intro U
    change |∏ i ∈ U, (withRegular supp w (G.reweight u)).weight i| ≤
      ∏ i ∈ U, mixedBound supp G P ρ i
    rw [abs_prod]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    cases i with
    | inl i => exact hu _ i.2
    | inr S => exact hc _ S.2
  · exact component_hit W supp hw hu G P ρ he he' hs hp (fun _ => 0)
      (fun x => (mixed_hit W supp hw hu G P ρ hs hl hprim (fun _ => 0) x).trans hsmall)

end CoverGas

end Mettapedia.Combinatorics.PolymerGas
