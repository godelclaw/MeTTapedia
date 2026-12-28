import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuChain

/-!
# Assembling an increasing cover from rows and columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    {S : Finset L} {U : Finset M} {x y : Finset (L × M)} {t : M} {i : L} {n : ℕ}

def missing (x : Finset (L × M)) (i : L) := ∀ t, (i,t) ∉ x

def ready (x : Finset (L × M)) (t : M) :=
  (∀ i, ∃ j, (i,j) ∈ x) ∧ ∃ i, (i,t) ∈ x

def active (x : Finset (L × M)) : L ⊕ M → Prop
  | .inl i => missing x i
  | .inr t => ready x t

omit [Fintype L] [Fintype M] [Nonempty L] [Nonempty M] in
theorem missing_down (h : x ⊆ y) (hh : missing y i) : missing x i :=
  fun t ht => hh t (h ht)

omit [Fintype L] [Fintype M] [Nonempty L] [Nonempty M] in
theorem ready_up (h : x ⊆ y) (hh : ready x t) : ready y t := by
  obtain ⟨hl,i,hi⟩ := hh
  exact ⟨fun a => (hl a).imp fun _ he => h he,i,h hi⟩

omit [Fintype L] [Fintype M] [Nonempty M] in
theorem some_active (x : Finset (L × M)) : ∃ w, active x w := by
  by_cases h : ∀ i, ∃ j, (i,j) ∈ x
  · obtain ⟨t,ht⟩ := h (Classical.arbitrary L)
    exact ⟨.inr t,h,_,ht⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨.inl i,hi⟩

omit [Fintype L] [Fintype M] [Nonempty L] [Nonempty M] in
theorem active_convex (w : L ⊕ M) : Between (fun x => active x w) := by
  intro x y z hxy hyz hx hz
  cases w
  · exact missing_down hyz hz
  · exact ready_up hxy hx

omit [Fintype L] [Fintype M] [Nonempty M] in
theorem ready_some (h : ∀ i, ¬ missing x i) : ∃ t, ready x t := by
  obtain ⟨w,hw⟩ := some_active x
  cases w with
  | inl i => exact (h i hw).elim
  | inr t => exact ⟨t,hw⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
