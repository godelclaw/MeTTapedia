import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawAllocate

/-!
# Charging each actual disagreement to one coordinate

The resulting lower bound holds for every plan, without hypotheses
on what the proper subfamilies can see.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]

def error (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (π : X × Y → ℝ) (s : Finset I) :=
  mean π (bit (caught f g (fun _ => s)))

omit [Fintype I] in
theorem weight_mono {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {s t : Finset I} (hst : s ⊆ t) :
    weight u s ≤ weight u t :=
  sum_le_sum_of_subset_of_nonneg hst fun i _ _ => hu i

omit [Fintype I] in
theorem error_nn (h : Joint p q π) (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (s : Finset I) :
    0 ≤ error f g π s := bit_nonneg h.nn _

omit [Fintype X] [Fintype Y] in
theorem caught_univ (x : X) (y : Y) :
    caught f g (fun _ => univ) (x,y) ↔ f x ≠ g y := by
  simp [caught,funext_iff]

theorem error_all (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (π : X × Y → ℝ) :
    error f g π univ = mean π (bit fun z => f z.1 ≠ g z.2) := by
  have he : caught f g (fun _ => univ) = (fun z => f z.1 ≠ g z.2) := by
    ext z
    exact caught_univ _ _
  rw [error,he]

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem assign [Nonempty I] (f : X → ∀ i, A i) (g : Y → ∀ i, A i) :
    ∃ c : X × Y → I, ∀ z, f z.1 ≠ g z.2 → f z.1 (c z) ≠ g z.2 (c z) := by
  have ht (z : X × Y) : ∃ i, f z.1 ≠ g z.2 → f z.1 i ≠ g z.2 i := by
    by_cases h : f z.1 = g z.2
    · exact ⟨Classical.arbitrary I, fun hn => (hn h).elim⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,fun _ => hi⟩
  choose c hc using ht
  exact ⟨c,hc⟩

theorem charges [Nonempty I] (h : Joint p q π) (f : X → ∀ i, A i) (g : Y → ∀ i, A i) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ gap p q f g ≤ ∑ i, v i ∧
      ∀ s, weight v s ≤ error f g π s := by
  obtain ⟨c,hc⟩ := assign f g
  let v (i : I) := mean π (bit fun z => f z.1 ≠ g z.2 ∧ c z = i)
  have he (s : Finset I) : weight v s = mean π (bit fun z => f z.1 ≠ g z.2 ∧ c z ∈ s) := by
    unfold weight v mean
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    by_cases hn : f z.1 = g z.2
    · simp [bit,hn]
    simp [bit,hn,mul_ite]
  refine ⟨v,fun _ => bit_nonneg h.nn _,?_,?_⟩
  · change _ ≤ weight v univ
    rw [he]
    simpa using gap_lower h f g
  · intro s
    rw [he]
    apply bit_mono h.nn
    exact fun z hz => ⟨c z,hz.2,hc z hz.1⟩

theorem normalize {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : 0 < ∑ i, v i) :
    ∃ u : I → ℝ, Law u ∧ ∀ s, (∑ i, v i) * weight u s = weight v s := by
  let c := ∑ i, v i
  refine ⟨fun i => v i / c, ⟨fun i => div_nonneg (hv i) hs.le,?_⟩,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  · intro s
    unfold weight
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hs.ne'

theorem lower_profile [Nonempty I] (hp : Law p) (h : Joint p q π)
    (f : X → ∀ i, A i) (g : Y → ∀ i, A i) :
    ∃ u : I → ℝ, Law u ∧ ∀ s, gap p q f g * weight u s ≤ error f g π s := by
  obtain ⟨v,hv,he,hb⟩ := charges h f g
  rcases (gap_nn hp.nn q f g).eq_or_lt with hz|hz
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨fun j => if i = j then 1 else 0, ⟨?_,by simp⟩,?_⟩
    · intro j; split <;> norm_num
    intro s
    rw [← hz,zero_mul]
    exact error_nn h f g s
  obtain ⟨u,hu,hw⟩ := normalize hv (hz.trans_le he)
  refine ⟨u,hu,fun s => ?_⟩
  have hn : 0 ≤ weight u s := sum_nonneg fun i _ => hu.nn i
  exact (mul_le_mul_of_nonneg_right he hn).trans ((hw s).trans_le (hb s))

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
