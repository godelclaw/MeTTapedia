import Mettapedia.Combinatorics.WitnessRigidity.LabelBalanced

/-!
# Every balanced partition maximizes coverage at every subset size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {f g : Y → L} {a b : L} {u : Y}

variable [Fintype L]

omit [Fintype L] in
theorem counts_permute (π : Perm Y) (h : ∀ y, g (π y) = f y) (S : Finset Y) :
    counts f S = counts g S := by
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  have he : f ∘ σ = g ∘ (π * σ) := funext (fun y => (h (σ y)).symm)
  rw [he]
  rfl

theorem quota (hs : ∃ c, sizeOfClass f c ≠ sizeOfClass g c) :
    ∃ a, sizeOfClass g a < sizeOfClass f a := by
  obtain ⟨c,hc⟩ := hs
  by_contra! h
  have hh := sum_lt_sum (s := univ) (fun i _ => h i)
    ⟨c,mem_univ _,lt_of_le_of_ne (h c) hc⟩
  rw [class_sum,class_sum] at hh
  exact lt_irrefl _ hh

def excess (f g : Y → L) := ∑ a, (sizeOfClass f a - sizeOfClass g a)

theorem maximal (hg : Balanced g) (f : Y → L) (S : Finset Y) :
    counts f S ≤ counts g S := by
  let T := univ.filter (fun z : Y → L => counts f S ≤ counts z S)
  have ht : f ∈ T := by simp [T]
  obtain ⟨z,hz,hm⟩ := exists_min_image T (fun z => excess z g) ⟨f,ht⟩
  have h := (mem_filter.mp hz).2
  by_cases he : ∀ a, sizeOfClass z a = sizeOfClass g a
  · obtain ⟨π,hπ⟩ := class_permutation he
    exact h.trans_eq (counts_permute π hπ S)
  push Not at he
  obtain ⟨a,ha⟩ := quota he
  obtain ⟨c,hc⟩ := he
  obtain ⟨b,hb⟩ := quota ⟨c,hc.symm⟩
  have hn : a ≠ b := by rintro rfl;omega
  have hp : 0 < (classOf z a).card := (Nat.zero_le _).trans_lt ha
  obtain ⟨u,hu⟩ := card_pos.mp hp
  have hz' := mem_classOf.mp hu
  have hs : sizeOfClass z b < sizeOfClass z a := by have := hg b a;omega
  have ht : move z u b ∈ T := mem_filter.mpr ⟨mem_univ _,h.trans (exchange hz' hn hs S)⟩
  apply False.elim
  apply not_lt_of_ge (hm _ ht)
  unfold excess
  apply sum_replace hn
  · intro j hja hjb
    rw [class_other hz' hja hjb]
  · have := class_loss hz' hn
    rw [class_gain hz' hn]
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
