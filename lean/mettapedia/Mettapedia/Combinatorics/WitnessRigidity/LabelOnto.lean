import Mettapedia.Combinatorics.WitnessRigidity.LabelExchange

/-!
# An exchange inequality for the number of surjective restrictions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {f g : Y → L} {a b : L} {u : Y}

def Onto (f : Y → L) (S : Finset Y) := ∀ a, ∃ y ∈ S, f y = a

def counts (f : Y → L) (S : Finset Y) :=
  ∑ σ : Perm Y, tick (Onto (f ∘ σ) S)

omit [Fintype Y] in
theorem lost_class {σ : Perm Y} {S : Finset Y}
    (hu : f u = a) (ho : Onto (f ∘ σ) S) (hl : ¬ Onto (move f u b ∘ σ) S) :
    ∀ y ∈ S, f (σ y) ≠ a ∨ σ y = u := by
  intro y hy
  by_contra! h
  apply hl
  intro c
  by_cases hc : c = a
  · exact ⟨y,hy,(stayed h.2).trans (h.1.trans hc.symm)⟩
  obtain ⟨z,hz,he⟩ := ho c
  have hn : σ z ≠ u := fun hh => hc (he.symm.trans ((congrArg f hh).trans hu))
  exact ⟨z,hz,(stayed hn).trans he⟩

theorem exchange (hu : f u = a) (hn : a ≠ b)
    (hs : sizeOfClass f b < sizeOfClass f a) (S : Finset Y) :
    counts f S ≤ counts (move f u b) S := by
  obtain ⟨π,hπ⟩ := redirect hu hn hs
  let old := fun σ : Perm Y => Onto (f ∘ σ) S
  let new := fun σ : Perm Y => Onto (move f u b ∘ σ) S
  have hi (σ : Perm Y) : old σ ∧ ¬ new σ → new (π*σ) ∧ ¬ old (π*σ) := by
    rintro ⟨ho,hl⟩
    have hh := lost_class hu ho hl
    constructor
    · intro c
      obtain ⟨y,hy,he⟩ := ho (swap a b c)
      refine ⟨y,hy,?_⟩
      change move f u b (π (σ y)) = c
      rw [(hπ _ (hh y hy)).1,show f (σ y) = swap a b c from he]
      exact (swap a b).symm_apply_apply _
    · intro ht
      obtain ⟨y,hy,he⟩ := ht b
      exact (hπ _ (hh y hy)).2 he
  have hh := sum_le_sum (s := univ) (fun σ _ => tick_mono (hi σ))
  have he : (∑ σ : Perm Y, tick (new (π*σ) ∧ ¬ old (π*σ))) =
      ∑ σ : Perm Y, tick (new σ ∧ ¬ old σ) :=
    Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)
  rw [he] at hh
  have hi' (σ : Perm Y) : tick (old σ) + tick (new σ ∧ ¬ old σ) =
      tick (new σ) + tick (old σ ∧ ¬ new σ) := by
    by_cases h : old σ <;> by_cases k : new σ <;> simp [h,k]
  have hl := sum_congr (s₁ := univ) rfl (fun σ _ => hi' σ)
  rw [sum_add_distrib,sum_add_distrib] at hl
  change (∑ σ, tick (old σ)) ≤ ∑ σ, tick (new σ)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
