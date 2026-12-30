import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapThree

/-!
# The number of uncovered observations after a bounded number of labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


def Hits (A : Finset I) (R : I → J → Prop) (T : Finset J) :=
  ∀ i ∈ A, ∃ j ∈ T, R i j

def exposed (A : Finset I) (R : I → J → Prop) (F : Finset J) :=
  A.filter fun i => ∀ j ∈ F, ¬R i j

def optimum (A : Finset I) (R : I → J → Prop) :=
  sInf {t | ∃ T : Finset J, Hits A R T ∧ T.card = t}

def remaining (A : Finset I) (R : I → J → Prop) (t : ℕ) :=
  sInf {s | ∃ F : Finset J, F.card ≤ t ∧ (exposed A R F).card = s}

theorem mem_exposed {i : I} :
    i ∈ exposed A R F ↔ i ∈ A ∧ ∀ j ∈ F, ¬R i j := mem_filter

theorem Hits.le (h : Hits A R T) : optimum A R ≤ T.card :=
  Nat.sInf_le (s := {t | ∃ U : Finset J, Hits A R U ∧ U.card = t}) ⟨_,h,rfl⟩

theorem Hits.best (h : Hits A R T) :
    ∃ B, Hits A R B ∧ B.card = optimum A R :=
  Nat.sInf_mem (s := {t | ∃ U : Finset J, Hits A R U ∧ U.card = t}) ⟨_,T,h,rfl⟩

theorem minimizer (A : Finset I) (R : I → J → Prop) (t : ℕ) :
    ∃ F, F.card ≤ t ∧ (exposed A R F).card = remaining A R t :=
  Nat.sInf_mem (s := {s | ∃ F : Finset J, F.card ≤ t ∧ (exposed A R F).card = s})
    ⟨_,∅,by simp,rfl⟩

theorem remaining_le (A : Finset I) (R : I → J → Prop) (h : F.card ≤ t) :
    remaining A R t ≤ (exposed A R F).card :=
  Nat.sInf_le (s := {s | ∃ F : Finset J, F.card ≤ t ∧ (exposed A R F).card = s})
    ⟨_,h,rfl⟩

theorem Hits.augment (h : Hits A R T) (F : Finset J) :
    optimum A R ≤ F.card + (exposed A R F).card := by
  let B := exposed A R F
  have he (i : ↥B) : ∃ j, R i.val j := by
    obtain ⟨j,_,hj⟩ := h _ (mem_exposed.mp i.property).1
    exact ⟨_,hj⟩
  choose f hf using he
  let C := B.attach.image f
  have hh : Hits A R (F ∪ C) := by
    intro i hi
    by_cases h : i ∈ B
    · exact ⟨_,mem_union_right _ (mem_image_of_mem f (mem_attach _ ⟨i,h⟩)),hf ⟨i,h⟩⟩
    by_contra! h'
    exact h (mem_exposed.mpr ⟨hi,fun j hj => h' j (mem_union_left _ hj)⟩)
  exact hh.le.trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_image_le.trans_eq (card_attach ..)) _))

theorem Hits.lower (h : Hits A R T) (t : ℕ) :
    optimum A R - t ≤ remaining A R t := by
  obtain ⟨F,hF,he⟩ := minimizer A R t
  have := h.augment F
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
