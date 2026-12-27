import Mettapedia.Combinatorics.WitnessRigidity.CostDualMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sharp margin is controlled by excess assignment cost per moved point
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CostDual
open Finset
open scoped Classical

variable {I : Type*} {E : I → I → Prop} {d : I → I → ℝ}
  {i j t : I} {l : List I} {σ : Equiv.Perm I}
variable [Fintype I] {ε : ℝ}

def Margin (E : I → I → Prop) (d : I → I → ℝ) (ε : ℝ) :=
  ∃ q : I → ℝ, ∀ i j, E i j → j ≠ i → ε + q i ≤ d i j + q j

noncomputable def moved (σ : Equiv.Perm I) := (univ.filter fun i => σ i ≠ i).card

theorem moved_pos (ne : σ ≠ 1) : 0 < moved σ := by
  by_contra e
  apply ne
  ext i
  by_contra h
  exact e (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

theorem margin_iff (zero : ∀ i, d i i = 0) :
    Margin E d ε ↔ ∀ σ, Valid E σ → moved σ * ε ≤ ∑ i, d i (σ i) := by
  have count (f : Equiv.Perm I) :
      ∑ i, (if f i ≠ i then ε else 0) = moved f * ε := by
    rw [← sum_filter]
    simp [moved]
  constructor
  · rintro ⟨q,h⟩ f ok
    have le (i : I) : (if f i ≠ i then ε else 0) + q i ≤ d i (f i) + q (f i) := by
      split
      · exact h i _ (ok i ‹_›) ‹_›
      · simp [not_not.mp ‹¬ f i ≠ i›,zero]
    have s := sum_le_sum (s := univ) (fun i _ => le i)
    rw [sum_add_distrib,sum_add_distrib,count,Equiv.sum_comp] at s
    exact le_of_add_le_add_right s
  intro h
  let c := fun i j => d i j - (if j ≠ i then ε else 0)
  have nn : Nonnegative E c := by
    intro f ok
    simp only [c,sum_sub_distrib,count]
    exact sub_nonneg.mpr (h f ok)
  obtain ⟨q,hq⟩ := potential nn (by simp [c,zero])
  refine ⟨q,fun i j e ne => ?_⟩
  have v := hq i j e
  simp [c,ne] at v
  linarith

def Strict (E : I → I → Prop) (d : I → I → ℝ) :=
  ∀ σ, Valid E σ → σ ≠ 1 → 0 < ∑ i, d i (σ i)

theorem strict_iff (zero : ∀ i, d i i = 0) :
    Strict E d ↔ ∃ ε : ℝ, 0 < ε ∧ Margin E d ε := by
  constructor
  · intro h
    let s := univ.filter fun f : Equiv.Perm I => Valid E f ∧ f ≠ 1
    let v := fun f : Equiv.Perm I => (∑ i, d i (f i)) / (moved f : ℝ)
    have pos (f : Equiv.Perm I) (ne : f ≠ 1) : 0 < (moved f : ℝ) := Nat.cast_pos.mpr (moved_pos ne)
    by_cases ok : s.Nonempty
    · obtain ⟨f,hf,low⟩ := exists_min_image _ v ok
      obtain ⟨u,n⟩ := (mem_filter.mp hf).2
      refine ⟨v f,div_pos (h f u n) (pos f n),(margin_iff zero).mpr ?_⟩
      intro g val
      by_cases ne : g = 1
      · simp [ne,moved,zero]
      rw [mul_comm]
      exact (le_div_iff₀ (pos g ne)).mp (low g (mem_filter.mpr ⟨mem_univ _,val,ne⟩))
    refine ⟨1,zero_lt_one,(margin_iff zero).mpr ?_⟩
    intro g val
    have eq : g = 1 := by
      by_contra ne
      exact ok ⟨g,mem_filter.mpr ⟨mem_univ _,val,ne⟩⟩
    simp [eq,moved,zero]
  rintro ⟨_,pos,h⟩ f ok ne
  exact (mul_pos (Nat.cast_pos.mpr (moved_pos ne)) pos).trans_le ((margin_iff zero).mp h _ ok)

end Mettapedia.Combinatorics.WitnessRigidity.CostDual
