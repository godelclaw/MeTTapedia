import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceSlab

/-!
# Best uniform approximation on a finite spectrum by Helly's theorem
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
variable {ε : ℝ}

theorem lower (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (h : Fits k s v u ε) : |remainder s v u| ≤ ε := by
  obtain ⟨P,hP,h⟩ := h
  have hn := positive hv (card_pos.mp (by omega))
  rw [remainder,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  rw [← sub_zero (∑ i ∈ s, coef s v i * u i),← annihilate hv hs P hP,← sum_sub_distrib,
    norm,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem criterion (hv : Set.InjOn v s) (hs : k + 2 ≤ s.card) :
    Fits k s v u ε ↔ ∀ t ⊆ s, t.card = k + 2 → |remainder t v u| ≤ ε := by
  constructor
  · rintro ⟨P,hP,h⟩ t ht hc
    exact lower (hv.mono (coe_subset.mpr ht)) hc ⟨P,hP,fun i hi => h i (ht hi)⟩
  intro h
  let e := Polynomial.degreeLTEquiv ℝ (k+1)
  let _ : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (k+1)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  apply feasible.mpr
  refine Convex.helly_theorem (𝕜 := ℝ) (by rwa [dimension])
    (fun _ _ => convex_slab _ _ _ _) ?_
  intro t ht hc
  rw [dimension] at hc
  apply feasible.mp
  obtain ⟨P,hP,h'⟩ := fit (hv.mono (coe_subset.mpr ht)) hc u
  exact ⟨P,hP,fun i hi => (h' i hi).trans (h t ht hc)⟩

theorem optimum (hv : Set.InjOn v s) (hs : k + 2 ≤ s.card) (u : A → ℝ) :
    ∃ t ⊆ s, t.card = k + 2 ∧ ∀ ε : ℝ, Fits k s v u ε ↔ |remainder t v u| ≤ ε := by
  obtain ⟨t,ht,hm⟩ := (s.powersetCard (k+2)).exists_max_image
    (fun t => |remainder t v u|) (powersetCard_nonempty.mpr hs)
  obtain ⟨ht',hc⟩ := mem_powersetCard.mp ht
  refine ⟨t,ht',hc,fun ε => ?_⟩
  rw [criterion hv hs]
  exact ⟨fun h => h t ht' hc,fun h z hz hn =>
    (hm z (mem_powersetCard.mpr ⟨hz,hn⟩)).trans h⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
