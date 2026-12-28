import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverDependence
import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverModel

/-!
# Compressing a nonnegative test while keeping all action scores
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {s : Finset I} {V : I → A → ℝ} {p : I → ℝ}

omit [Nonempty A] in
theorem eliminate (V : I → A → ℝ) (hp : ∀ i, 0 ≤ p i) (h : Fintype.card A < s.card) :
    ∃ (j : I) (q : I → ℝ), j ∈ s ∧ (∀ i, 0 ≤ q i) ∧
      ∀ a, cost (s.erase j) q (fun i => V i a) = cost s p (fun i => V i a) := by
  obtain ⟨c,⟨i,hi,hpos⟩,hc⟩ := dependent V h
  let T := s.filter (fun i => 0 < c i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image T (fun k => p k / c k)
    ⟨i,mem_filter.mpr ⟨hi,hpos⟩⟩
  obtain ⟨hs,hj'⟩ := mem_filter.mp hj
  let r := p j / c j
  have hr : 0 ≤ r := div_nonneg (hp _) hj'.le
  let q (k : I) := if k ∈ s then p k - r*c k else 0
  have hz : q j = 0 := by simp [q,hs,r,div_mul_cancel₀ _ hj'.ne']
  refine ⟨j,q,hs,?_,?_⟩
  · intro k
    unfold q
    split
    next hk =>
      rw [sub_nonneg]
      rcases lt_or_ge 0 (c k) with hc|hc
      · exact (le_div_iff₀ hc).mp (hmin _ (mem_filter.mpr ⟨hk,hc⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hr hc).trans (hp _)
    exact le_rfl
  intro a
  unfold cost
  rw [Finset.sum_erase_eq_sub hs,hz,zero_mul,sub_zero]
  have he (k) (hk : k ∈ s) : q k * V k a = p k * V k a - r * (c k * V k a) := by
    simp [q,hk,sub_mul,mul_assoc]
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,hc,mul_zero,sub_zero]

omit [Nonempty A] in
theorem sparse (V : I → A → ℝ) (s : Finset I) (hp : ∀ i, 0 ≤ p i) :
    ∃ (t : Finset I) (q : I → ℝ), t ⊆ s ∧ t.card ≤ Fintype.card A ∧
      (∀ i, 0 ≤ q i) ∧ ∀ a, cost t q (fun i => V i a) = cost s p (fun i => V i a) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases le_or_gt s.card (Fintype.card A) with h|h
    · exact ⟨s,p,Subset.rfl,h,hp,fun _ => rfl⟩
    obtain ⟨j,q,hj,hq,he⟩ := eliminate V hp h
    obtain ⟨t,u,ht,hu,hn,hh⟩ := ih (s.erase j) (erase_ssubset hj) hq
    exact ⟨t,u,ht.trans (erase_subset _ _),hu,hn,fun a => (hh a).trans (he a)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
