/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.PolymerGas.ConnectedWeight
import Mettapedia.Combinatorics.PolymerGas.SeedClosure

/-!
# Components attached to a prescribed boundary

Selecting only occupied components that reach the boundary leaves the
other occupied components unrestricted. Their integrated mass can be
bounded using occupation estimates on the selected vertices.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Declare an occupied vertex severe exactly on `B`. The selected
components meet `B`, and the only remaining factors are on their halo
and at unselected vertices of `B`. -/
theorem excursionSectorWeight_boundary_factor (a : V → ℝ) (B C : Finset V) :
    excursionSectorWeight G a (fun i => if i ∈ B then 1 else 0) C =
      if ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty then
        (∏ i ∈ C, a i) * (∏ i ∈ componentHalo G C \ C, (1 - a i)) *
          (∏ i ∈ B \ componentHalo G C, (1 - a i))
      else 0 := by
  classical
  rw [excursionSectorWeight_factor]
  by_cases h : ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty
  · rw [ite_eq_left h]
    have hcore (K : Finset V) (hK : K ∈ componentFamily G C) :
        (∏ i ∈ K, (1 - if i ∈ B then (1 : ℝ) else 0)) = 0 := by
      obtain ⟨i, hi⟩ := h K hK
      exact prod_eq_zero (mem_inter.mp hi).1 (by rw [ite_eq_left (mem_inter.mp hi).2, sub_self])
    have hprod : (∏ K ∈ componentFamily G C,
          (∏ i ∈ K, a i) * (1 - ∏ i ∈ K, (1 - if i ∈ B then (1 : ℝ) else 0))) =
        ∏ i ∈ C, a i := by
      have hfactor := prod_biUnion (f := a) (isComponentFamily_componentFamily G C).2.1
      simp only [biUnion_componentFamily, id_eq] at hfactor
      rw [hfactor]
      exact prod_congr rfl fun K hK => by rw [hcore K hK, sub_zero, mul_one]
    have hfilter : ((componentHalo G C)ᶜ).filter (fun i => i ∈ B) = B \ componentHalo G C := by
      ext i
      simp [and_comm]
    rw [hprod, ← hfilter, prod_filter]
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ B <;> simp [hi]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨K, hK, hmiss⟩ := h
    have hnone (i : V) (hi : i ∈ K) (hiB : i ∈ B) : False := by
      have he := mem_inter.mpr ⟨hi, hiB⟩
      rw [hmiss] at he
      exact notMem_empty i he
    have hcore : (∏ i ∈ K, (1 - if i ∈ B then (1 : ℝ) else 0)) = 1 := by
      exact prod_eq_one fun i hi => by rw [ite_eq_right (hnone i hi), sub_zero]
    have hz : (∏ T ∈ componentFamily G C,
        (∏ i ∈ T, a i) * (1 - ∏ i ∈ T, (1 - if i ∈ B then (1 : ℝ) else 0))) = 0 :=
      prod_eq_zero hK (by rw [hcore, sub_self, mul_zero])
    rw [hz, zero_mul, zero_mul]

private def boundaryCatalogue (B : Finset V) : Finset (Finset V) :=
  B.biUnion (fun p => rootedFamily G univ p)

private theorem componentFamily_subset_boundaryCatalogue {B C : Finset V}
    (h : ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty) :
    componentFamily G C ⊆ boundaryCatalogue G B := by
  intro K hK
  obtain ⟨p, hp⟩ := h K hK
  exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).2, (mem_rootedFamily G).mpr
    ⟨subset_univ _, (mem_inter.mp hp).1, (isComponentFamily_componentFamily G C).1 K hK⟩⟩

private theorem catalogue_sum_le {Δ : ℕ} (hΔ : ∀ p, G.degree p ≤ Δ)
    (B : Finset V) {t : ℝ} (ht : 0 ≤ t) (hsmall : ((Δ : ℝ) + 1)^2 * t ≤ 1/2) :
    (∑ K ∈ boundaryCatalogue G B, t^K.card) ≤ 2 * B.card * (((Δ : ℝ) + 1)^2 * t) := by
  have hoverlap : (∑ K ∈ boundaryCatalogue G B, t^K.card) ≤
      ∑ p ∈ B, ∑ K ∈ rootedFamily G univ p, t^K.card := by
    unfold boundaryCatalogue
    induction B using Finset.induction_on with
    | empty => simp
    | insert p B hp ih =>
      rw [biUnion_insert, sum_insert hp]
      have hu := sum_union_inter (s₁ := rootedFamily G univ p)
        (s₂ := B.biUnion (fun q => rootedFamily G univ q)) (f := fun K => t^K.card)
      have hnon := sum_nonneg (s := rootedFamily G univ p ∩
        B.biUnion (fun q => rootedFamily G univ q)) (fun K _ => pow_nonneg ht K.card)
      linarith only [hu, hnon, ih]
  refine hoverlap.trans ?_
  calc
    _ ≤ ∑ _p ∈ B, 2 * (((Δ : ℝ) + 1)^2 * t) := by
      apply sum_le_sum
      intro p _
      simpa only [rootedFamily, powerset_univ, Nat.cast_add, Nat.cast_one] using
        sum_rootedConnected_pow_le G hΔ p ht (by simpa only [Nat.cast_add, Nat.cast_one] using hsmall)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

private theorem sum_componentFamily_products_le (J : Finset (Finset V))
    (m : Finset V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ C, m C ≤ if componentFamily G C ⊆ J then t^C.card else 0) :
    (∑ C, m C) ≤ ∏ K ∈ J, (1 + t^K.card) := by
  classical
  refine (sum_le_sum (fun C _ => hm C)).trans ?_
  rw [← sum_filter, prod_one_add]
  let allowed := (univ : Finset (Finset V)).filter (fun C => componentFamily G C ⊆ J)
  have hinj : Set.InjOn (componentFamily G) (allowed : Set (Finset V)) := by
    intro C _ D _ hCD
    simpa only [biUnion_componentFamily] using congrArg (fun I => I.biUnion id) hCD
  apply sum_le_sum_of_injOn (componentFamily G) hinj
  · intro F hF
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hF
    exact mem_powerset.mpr (mem_filter.mp hC).2
  · intro C _
    have hprod := Finset.prod_biUnion (f := fun _ : V => t)
      (isComponentFamily_componentFamily G C).2.1
    simpa only [id_eq, biUnion_componentFamily, prod_const] using hprod.le
  · exact fun F _ _ => prod_nonneg fun K _ => pow_nonneg ht K.card

/-- Summing the integrated shape masses charges the boundary size. The
input masses may include a nonnegative derivative majorant and need not
come from independent occupations. -/
theorem sum_boundary_excursion_mass_le {Δ : ℕ} (hΔ : ∀ p, G.degree p ≤ Δ)
    (B : Finset V) (m : Finset V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : ((Δ : ℝ) + 1)^2 * t ≤ 1/2)
    (hm : ∀ C, m C ≤ if ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty then t^C.card else 0) :
    (∑ C, m C) ≤ Real.exp (2 * B.card * (((Δ : ℝ) + 1)^2 * t)) := by
  let J := boundaryCatalogue G B
  have hJ (C : Finset V) : m C ≤ if componentFamily G C ⊆ J then t^C.card else 0 := by
    by_cases h : ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty
    · rw [ite_eq_left (componentFamily_subset_boundaryCatalogue G h)]
      simpa only [ite_eq_left h] using hm C
    · have hzero : m C ≤ 0 := by simpa only [ite_eq_right h] using hm C
      exact hzero.trans (by split_ifs <;> positivity)
  refine (sum_componentFamily_products_le G J m ht hJ).trans ?_
  calc
    _ ≤ ∏ K ∈ J, Real.exp (t^K.card) :=
      prod_le_prod₀ (fun K _ => by positivity) (fun K _ => by linarith [Real.add_one_le_exp (t^K.card)])
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (catalogue_sum_le G hΔ B ht hsmall)

/-- Reaching a distant vertex costs an exponential factor. The rate is
paid by increasing the occupation weight along an entire connected
component, with the same boundary-size sum for the other components. -/
theorem sum_boundary_excursion_mass_at_distance_le {X : Type*} [PseudoMetricSpace X]
    (x : V → X) {Δ : ℕ} (hΔ : ∀ p, G.degree p ≤ Δ)
    {r ν : ℝ} (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hedge : ∀ p q, G.Adj p q → dist (x p) (x q) ≤ r)
    (B : Finset V) (p : V) {R : ℝ} (hsep : ∀ q ∈ B, R ≤ dist (x p) (x q))
    (m : Finset V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : ((Δ : ℝ) + 1)^2 * (t * Real.exp (ν * r)) ≤ 1/2)
    (hm : ∀ C, m C ≤ if ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty then t^C.card else 0) :
    (∑ C, if p ∈ C then m C else 0) ≤
      Real.exp (2 * B.card * (((Δ : ℝ) + 1)^2 * (t * Real.exp (ν * r))) - ν * R) := by
  let t' := t * Real.exp (ν * r)
  have ht' : 0 ≤ t' := mul_nonneg ht (Real.exp_nonneg _)
  let m' (C : Finset V) := Real.exp (ν * R) * (if p ∈ C then m C else 0)
  have hm' (C : Finset V) : m' C ≤
      if ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty then t'^C.card else 0 := by
    by_cases h : ∀ K ∈ componentFamily G C, (K ∩ B).Nonempty
    · rw [ite_eq_left h]
      by_cases hp : p ∈ C
      · have hp' : p ∈ (componentFamily G C).biUnion id := by
          simpa only [biUnion_componentFamily] using hp
        obtain ⟨K, hK, hpK⟩ := mem_biUnion.mp hp'
        obtain ⟨q, hq⟩ := h K hK
        have hKsub : K ⊆ C := fun v hv => by
          rw [← biUnion_componentFamily G C]
          exact mem_biUnion.mpr ⟨K, hK, hv⟩
        have hd := dist_le_card_of_connected G x hr hedge
          ((isComponentFamily_componentFamily G C).1 K hK) hpK (mem_inter.mp hq).1
        have hCR : R ≤ (C.card : ℝ) * r := by
          exact ((hsep q (mem_inter.mp hq).2).trans hd).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hKsub) hr)
        have hb : m C ≤ t^C.card := by simpa only [ite_eq_left h] using hm C
        calc
          _ ≤ Real.exp (ν * R) * t^C.card := by
            dsimp only [m']
            rw [ite_eq_left hp]
            exact mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
          _ ≤ t'^C.card := by
            dsimp only [t']
            rw [mul_pow, ← Real.exp_nat_mul, mul_comm (t^C.card)]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg ht _)
            rw [show (C.card : ℝ) * (ν * r) = ν * ((C.card : ℝ) * r) by ring]
            exact mul_le_mul_of_nonneg_left hCR hν
      · simp only [m', ite_eq_right hp, mul_zero]
        exact pow_nonneg ht' _
    · simp only [m', ite_eq_right h]
      split_ifs with hp
      · apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        simpa only [ite_eq_right h] using hm C
      · rw [mul_zero]
  have hsum := sum_boundary_excursion_mass_le G hΔ B m' ht' hsmall hm'
  simp only [m', ← mul_sum] at hsum
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos (ν * R))).mpr
  rw [mul_comm]
  exact hsum

end Mettapedia.Combinatorics.PolymerGas
