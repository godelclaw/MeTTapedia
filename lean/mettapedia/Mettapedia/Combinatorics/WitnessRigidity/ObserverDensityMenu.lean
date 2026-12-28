import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityTight

/-!
# A missing indicator direction defeats every fixed finite menu
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}
variable {F : Finset (I → ℝ)}

theorem positive_cost (hp : ∀ i, 0 ≤ p i) (hz : p ≠ 0) (hε : ∀ i, 0 < ε i) :
    0 < cost univ p ε := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hh : 0 < p i := (hp i).lt_of_ne (Ne.symm hi)
  exact lt_of_lt_of_le (mul_pos hh (hε i))
    (single_le_sum (fun j _ => mul_nonneg (hp j) (hε j).le) (mem_univ i))

theorem discount (h : Exposes r w s ε) (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i)
    (hn : ∀ p ∈ F, ¬ OnRay s p) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ p ∈ F, damage r w p ≤ c * cost univ p ε := by
  let f (p : I → ℝ) := damage r w p / cost univ p ε
  let T := insert (1/2 : ℝ) (F.image f)
  have ht : T.Nonempty := ⟨_,mem_insert_self _ _⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image T id ht
  change ∀ x ∈ T, x ≤ c at hm
  refine ⟨c,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hm _ (mem_insert_self _ _)),?_,?_⟩
  · rcases mem_insert.mp hc with he|he
    · norm_num [he]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    by_cases hz : p = 0
    · simp [f,hz,cost]
    unfold f
    rw [div_lt_iff₀ (positive_cost (hF p hp) hz h.pos),one_mul]
    exact lt_of_not_ge (fun hh => hn p hp (h.ray (hF p hp) hz hh))
  intro p hp
  by_cases hz : p = 0
  · simp [hz,damage,low,cost]
  exact (div_le_iff₀ (positive_cost (hF p hp) hz h.pos)).mp
    (hm _ (mem_insert_of_mem (mem_image_of_mem f hp)))

theorem missed (h : Exposes r w s ε) (hs : s.Nonempty)
    (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i) (hn : ∀ p ∈ F, ¬ OnRay s p) :
    ∃ δ : I → ℝ, (∀ i, 0 < δ i) ∧ (∀ p ∈ F, damage r w p ≤ cost univ p δ) ∧
      ∑ i ∈ s, δ i < inside r w s := by
  obtain ⟨c,hc,hl,hh⟩ := discount h hF hn
  refine ⟨fun i => c * ε i,fun i => mul_pos hc (h.pos i),?_,?_⟩
  · intro p hp
    simpa [cost,mul_sum,mul_left_comm c] using hh p hp
  rw [← mul_sum,h.tight]
  exact mul_lt_of_lt_one_left (sum_pos (fun i _ => h.pos i) hs) hl

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
