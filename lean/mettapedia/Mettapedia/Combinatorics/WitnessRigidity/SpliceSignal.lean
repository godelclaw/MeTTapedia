import Mettapedia.Combinatorics.WitnessRigidity.SpliceContraction

/-!
# The exact invariant for all separated choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z E : Type*} [Fintype Z] [AddCommGroup E]
variable {D : (I → C) → (I → Z) → E} {i : I} {S : Finset I}


def switchAt (i : I) (c : I → C) (x : I → Z) (a : C) (y : I → Z) :=
  if Function.update y i (x i) = x then Function.update c i a else c

omit [Fintype Z] in
theorem switch_separated (i : I) (c : I → C) (x : I → Z) (a : C) :
    Separated (switchAt i c x a) := by
  intro y z hn
  by_cases h : ∃ j, j ≠ i ∧ y j ≠ z j
  · obtain ⟨j,hj,hne⟩ := h
    exact ⟨j,hne,by unfold switchAt; split_ifs <;> simp [hj]⟩
  push Not at h
  have he : Function.update y i (x i) = Function.update z i (x i) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    simp [hj,h j hj]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  exact ⟨j,hj,by rw [switchAt,switchAt,he]⟩

variable [Fintype I]

theorem switch_cost (i : I) (c : I → C) (x : I → Z) (a : C) :
    (∑ y, D (switchAt i c x a y) y) - (∑ y, D c y) =
      (∑ z, D (Function.update c i a) (Function.update x i z)) -
        (∑ z, D c (Function.update x i z)) := by
  let f (z : Z) := Function.update x i z
  have inj : Function.Injective f := by
    intro b d h
    simpa [f] using congrFun h i
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_subset
    (subset_univ (univ.image f)) ?_,sum_image inj.injOn]
  · simp [switchAt,f]
  intro y _ hy
  have he : Function.update y i (x i) ≠ x := by
    intro he
    apply hy
    refine mem_image.mpr ⟨y i,mem_univ _,?_⟩
    change Function.update x i (y i) = y
    rw [← he,Function.update_idem,Function.update_eq_self]
  simp [switchAt,he]

def Invariant (D : (I → C) → (I → Z) → E) :=
  ∀ M N, Separated M → Separated N → contract M D = contract N D

theorem Invariant.noSignal (h : Invariant D) : NoSignal D := by
  intro i c x a
  apply sub_eq_zero.mp
  rw [← switch_cost]
  exact sub_eq_zero.mpr (h _ _ (switch_separated _ _ _ _) (const_separated _))

variable [Fintype C] [Nonempty C] [Nonempty Z]

theorem invariant_iff : Invariant D ↔ NoSignal D :=
  ⟨Invariant.noSignal,fun h _ _ => h.contract_eq⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
