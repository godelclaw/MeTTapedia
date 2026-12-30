import Mettapedia.Combinatorics.WitnessRigidity.CostDualMinimum
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderMixture

/-!
# Nonpositive cycle weights are exactly the graphs with a dominating potential
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable [Fintype X]

theorem moved (σ : Equiv.Perm X) :
    Balanced (univ.filter fun i => σ i ≠ i) id σ := by
  intro t
  rw [card_filter,card_filter,sum_filter,sum_filter]
  have he := Equiv.sum_comp σ (fun i => if i = t then 1 else (0 : ℕ))
  simp only [id_eq]
  have h (i) : (if σ i ≠ i then (if i = t then 1 else 0) else 0 : ℕ) +
      (if σ i = t then 1 else 0) =
      (if σ i ≠ i then (if σ i = t then 1 else 0) else 0) + (if i = t then 1 else 0) := by
    by_cases hn : σ i = i
    · simp [hn]
    simp [hn,add_comm]
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib] at hh
  exact Nat.add_right_cancel (hh.trans (congrArg (_ + ·) he.symm))

theorem dominated (hp : Normal p) (h : ∀ C : Cycle R, C.weight p ≤ 0) :
    ∃ f : X → ℝ, ∀ i j, R i j → p i j ≤ f j - f i := by
  have hn : CostDual.Nonnegative R (fun i j => -p i j) := by
    intro σ hσ
    set S := univ.filter (fun i => σ i ≠ i)
    obtain ⟨L,_,hl⟩ := (moved σ).decompose
      (R := R) (fun i hi => hσ i (mem_filter.mp hi).2)
    have hm : ∑ i ∈ S, p i (σ i) ≤ 0 := (hl _ hp).trans_le (Cycle.list_nonpos h L)
    rw [sum_neg_distrib,neg_nonneg]
    apply le_trans _ hm
    apply le_of_eq
    refine (sum_subset (subset_univ S) ?_).symm
    intro i hi hne
    have hh : σ i = i := by simpa [S] using hne
    rw [hh,hp]
  obtain ⟨f,hf⟩ := CostDual.potential hn (fun i => by simp [hp _])
  exact ⟨f,fun i j he => by linarith [hf i j he]⟩

theorem scalar (hc : Normal c) (hp : Normal p) {t : ℝ}
    (h : ∀ C : Cycle R, C.weight p ≤ t*C.weight c) :
    ∃ f : X → ℝ, ∀ i j, R i j → p i j ≤ adjust c t f i j := by
  let d (i j) := p i j - t*c i j
  have hn : Normal d := fun i => by simp [d,hp _,hc _]
  have hh (C : Cycle R) : C.weight d ≤ 0 := by
    simpa only [Cycle.weight,d,sum_sub_distrib,← mul_sum,sub_nonpos] using h C
  obtain ⟨f,hf⟩ := dominated hn hh
  refine ⟨f,fun i j he => ?_⟩
  have h' := hf i j he
  unfold d at h'
  unfold adjust
  linarith

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
