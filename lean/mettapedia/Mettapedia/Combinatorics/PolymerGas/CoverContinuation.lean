import Mettapedia.Combinatorics.PolymerGas.Exclusion

/-!
# Nonvanishing by deletion of one label

Compare the response with and without a single label in a product of
two copies. The free sums after connected removals involve strictly
smaller sets. Real reference values can be used to price those removals
without assuming a lower bound on the deformed partition function.

The result holds pointwise in the deformation, including complex parameters.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverGas

variable {A X C : Type*} {𝕜 : Type} [NormedField 𝕜]

/-- Data for a two-copy comparison. For perturbed sums P and reference
sums Q use p(T) = P(T) / Q(T), common factor Q(S) Q(S − a), and free
factor Q(T)². Only which labels were removed enters the reference price. -/
structure Deletion (X C : Type*) (p : Finset A → 𝕜) (δ : ℝ) (S : Finset A) (a : A) where
  gas : CoverGas A X C 𝕜
  site : X
  updated : C → 𝕜
  common : 𝕜
  free : Finset A → 𝕜
  cost : C → ℝ
  ε : ℝ
  common_ne : common ≠ 0
  before : gas.total S ∅ = common * p (S.erase a)
  after : (gas.reweight updated).total S ∅ = common * p S
  rest : ∀ T ⊆ S.erase a, gas.total T ∅ = free T * p T
  local_change : ∀ c ∈ gas.pool, site ∉ gas.foot c → updated c = gas.weight c
  removes : ∀ c ∈ gas.changes S site updated, a ∈ gas.tags c
  hit : gas.HitBound cost ε
  root : (∑ c ∈ gas.changes S site updated, ‖updated c - gas.weight c‖ *
    Real.exp (-cost c) * Real.exp (ε * (gas.foot c).card)) ≤ 1
  gain : ∀ c ∈ gas.changes S site updated, ∀ T Y t,
    gas.Reached cost (S \ gas.tags c) (gas.foot c) T Y t →
    Real.exp (t + cost c) * ‖free T‖ * 2 ^ ((S.erase a).card - T.card) ≤ ‖common‖ * δ

variable {p : Finset A → 𝕜} {δ : ℝ} {S : Finset A} {a : A}

/-- The one-step comparison uses only previously bounded ratios. -/
theorem Deletion.estimate (D : Deletion X C p δ S a) (hδ : 0 ≤ δ)
    (ih : ∀ T ⊆ S.erase a, ‖p T‖ ≤ 2 ^ ((S.erase a).card - T.card) * ‖p (S.erase a)‖) :
    ‖p S - p (S.erase a)‖ ≤ δ * ‖p (S.erase a)‖ := by
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr D.common_ne)).mp
  rw [← norm_mul, mul_sub, ← D.before, ← D.after]
  apply D.gas.change_bound _ _ _ (by positivity) D.local_change D.hit D.root
  intro c hc T Y t hr
  have ht : T ⊆ S.erase a := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp (hr.subset hx)
    exact mem_erase.mpr ⟨fun he ↦ hn (he.symm ▸ D.removes c hc),hs⟩
  rw [D.rest T ht, norm_mul, ← mul_assoc, ← mul_assoc ‖D.common‖]
  refine (mul_le_mul_of_nonneg_left (ih T ht) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (D.gain c hc T Y t hr) (norm_nonneg _)

/-- Closing the deletion induction. The bound includes all partial
restorations, and so can be used again for other local comparisons. -/
theorem continuation {U : Finset A} (hzero : p ∅ ≠ 0) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (data : ∀ S ⊆ U, ∀ a ∈ S, Nonempty (Deletion X C p δ S a)) :
    ∀ S ⊆ U, p S ≠ 0 ∧
      (∀ a ∈ S, ‖p S / p (S.erase a) - 1‖ ≤ δ) ∧
      (∀ T ⊆ S, ‖p T‖ ≤ 2 ^ (S.card - T.card) * ‖p S‖) := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    have prior (a : A) (ha : a ∈ S) :=
      ih (S.erase a) (erase_ssubset ha) ((erase_subset _ _).trans hS)
    have step (a : A) (ha : a ∈ S) :
        ‖p S - p (S.erase a)‖ ≤ δ * ‖p (S.erase a)‖ :=
      (data S hS a ha).some.estimate hδ (prior a ha).2.2
    have all (T : Finset A) (ht : T ⊆ S) : ‖p T‖ ≤ 2 ^ (S.card - T.card) * ‖p S‖ := by
      by_cases he : T = S
      · simp [he]
      have hts : T ⊂ S := ⟨ht, fun h ↦ he (Subset.antisymm ht h)⟩
      obtain ⟨x,hx,hxt⟩ := exists_of_ssubset hts
      have h := (prior x hx).2.2 T (subset_erase.mpr ⟨ht,hxt⟩)
      have hx' : ‖p (S.erase x)‖ ≤ 2 * ‖p S‖ := by
        have hn := norm_le_norm_sub_add (p (S.erase x)) (p S)
        rw [norm_sub_rev] at hn
        nlinarith [step x hx, norm_nonneg (p (S.erase x))]
      have e : S.card - T.card = (S.erase x).card - T.card + 1 := by
        have := card_lt_card hts
        rw [card_erase_of_mem hx]
        omega
      rw [e, pow_succ, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
    refine ⟨?_, ?_, all⟩
    · intro he
      have := all ∅ (empty_subset _)
      rw [he, norm_zero, mul_zero] at this
      exact (norm_pos_iff.mpr hzero).not_ge this
    · intro x hx
      rw [div_sub_one (prior x hx).1, norm_div, div_le_iff₀ (norm_pos_iff.mpr (prior x hx).1)]
      exact step x hx

end Mettapedia.Combinatorics.PolymerGas.CoverGas
