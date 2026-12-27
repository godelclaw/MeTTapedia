import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalModel

/-!
# Unitriangular inversion without division
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}

def larger (d a : V → A) := (univ.filter fun b => Agrees (support d a) b a).erase a

theorem larger_card (h : b ∈ larger d a) : (support d a).card < (support d b).card := by
  obtain ⟨hne,h⟩ := mem_erase.mp h
  exact card_lt_card (proper_subset (mem_filter.mp h).2 hne)

theorem split (w : (V → A) → M) (d a : V → A) :
    observe w (support d a) a = w a + ∑ b ∈ larger d a, w b := by
  unfold observe larger
  rw [add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩)]

/-- Observations fixing only nondefault letters. Padded words give a
single global indexing type for these observations across all scopes. -/
def moments (F : Visible V) (d : V → A) (p : Data V A M) (a : V → A) :=
  if F (support d a) then p (support d a) a else 0

def extend (F : Visible V) (d : V → A) (p : Data V A M) (a : V → A) : M :=
  moments F d p a - ∑ b ∈ (larger d a).attach, extend F d p b.val
termination_by Fintype.card V - (support d a).card
decreasing_by
  have hh := larger_card b.property
  have := card_le_univ (support d b.val)
  omega

theorem realizes_moments (F : Visible V) (d : V → A) (p : Data V A M) (a : V → A) :
    observe (extend F d p) (support d a) a = moments F d p a := by
  rw [split]
  conv => lhs; lhs; rw [extend]
  rw [sum_attach (larger d a) (extend F d p)]
  exact sub_add_cancel _ _

theorem sparse (h : Lower F) (d : V → A) (p : Data V A M) : Sparse d F (extend F d p) := by
  intro a
  induction hs : Fintype.card V - (support d a).card using Nat.strongRec generalizing a with
  | ind n ih =>
    intro ha
    rw [extend,moments,ite_eq_right ha,sum_attach (larger d a) (extend F d p),sum_eq_zero,sub_zero]
    intro b hb
    have hh := larger_card hb
    have := card_le_univ (support d b)
    exact ih (Fintype.card V - (support d b).card) (by omega) b rfl
      (fun he => ha (h (support_mono (mem_filter.mp (mem_erase.mp hb).2).2) he))

theorem moments_injective (d : V → A) {u v : (V → A) → M}
    (h : ∀ a, observe u (support d a) a = observe v (support d a) a) : u = v := by
  funext a
  induction hs : Fintype.card V - (support d a).card using Nat.strongRec generalizing a with
  | ind n ih =>
    have he : ∑ b ∈ larger d a, u b = ∑ b ∈ larger d a, v b := by
      refine sum_congr rfl fun b hb => ?_
      have hh := larger_card hb
      have := card_le_univ (support d b)
      exact ih (Fintype.card V - (support d b).card) (by omega) b rfl
    specialize h a
    rw [split,split,he] at h
    exact add_right_cancel h

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
