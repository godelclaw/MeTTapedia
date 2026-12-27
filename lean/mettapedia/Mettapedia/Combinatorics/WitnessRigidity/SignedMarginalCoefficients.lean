import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalWidth

/-!
# The coefficients for shrinking a family of marginal observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def supersets (s : Finset V) := univ.filter (fun t => s ⊆ t)

/-- Upward sums of these coefficients are exactly the indicator of F. -/
def coefficient (F : Visible V) (s : Finset V) : ℤ :=
  (if F s then 1 else 0) -
    ∑ t ∈ ((supersets s).erase s).attach, coefficient F t.val
termination_by Fintype.card V - s.card
decreasing_by
  obtain ⟨hne,h⟩ := mem_erase.mp t.property
  have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_filter.mp h).2,Ne.symm hne⟩)
  have := card_le_univ t.val
  omega

theorem upper_sum (F : Visible V) (s : Finset V) :
    ∑ t ∈ supersets s, coefficient F t = if F s then 1 else 0 := by
  have hm : s ∈ supersets s := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
  rw [← add_sum_erase _ _ hm]
  conv => lhs; lhs; rw [coefficient]
  rw [sum_attach _ (coefficient F),sub_add_cancel]

theorem total (F : Visible V) :
    ∑ t, coefficient F t = if F ∅ then 1 else 0 := by
  have he : supersets (∅ : Finset V) = univ := by ext; simp [supersets]
  rw [← he,upper_sum]

theorem zero_off (hf : Lower F) (hs : ¬ F s) : coefficient F s = 0 := by
  induction n : Fintype.card V - s.card using Nat.strongRec generalizing s with
  | ind k ih =>
    rw [coefficient,ite_eq_right hs,sum_attach _ (coefficient F),sum_eq_zero,sub_zero]
    intro t ht
    obtain ⟨hne,h⟩ := mem_erase.mp ht
    have hst := (mem_filter.mp h).2
    have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst,Ne.symm hne⟩)
    have := card_le_univ t
    exact ih (Fintype.card V - t.card) (by omega) (fun he => hs (hf hst he)) rfl

theorem maximal (hs : F s) (hm : ∀ t, s ⊆ t → F t → t = s) (hf : Lower F) :
    coefficient F s = 1 := by
  rw [coefficient,ite_eq_left hs,sum_attach _ (coefficient F),sum_eq_zero,sub_zero]
  intro t ht
  obtain ⟨hne,h⟩ := mem_erase.mp ht
  exact zero_off hf (fun he => hne (hm _ (mem_filter.mp h).2 he))

def principal (s : Finset V) : Visible V := fun t => t ⊆ s

omit [Fintype V] [DecidableEq V] in
theorem lower_principal (s : Finset V) : Lower (principal s) :=
  fun _ _ h ht => Subset.trans h ht

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
