import Mettapedia.Combinatorics.WitnessRigidity.GapSubcube

/-!
# Reconstructing marginal counts from the tests that avoid a base symbol
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A L X R : Type*} [Fintype X] [AddCommGroup R]
variable {J S : Finset A} {d b y z : A → L} {i : A}
variable {f : X → A → L} {u v : X → R}

def agrees (J : Finset A) (y z : A → L) := ∀ j ∈ J, z j = y j

def marginal (f : X → A → L) (u : X → R) (J : Finset A) (y : A → L) :=
  ∑ x, if agrees J y (f x) then u x else 0

theorem agrees_update (hi : i ∈ J) (a : L) :
    agrees J (Function.update y i a) z ↔ agrees (J.erase i) y z ∧ z i = a := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h i hi⟩
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    simpa [hne] using h j hj'
  · rintro ⟨h,he⟩ j hj
    by_cases hji : j = i
    · simp [hji,he]
    · simpa [hji] using h j (mem_erase.mpr ⟨hji,hj⟩)

theorem marginal_eq (f : X → A → L) (u : X → R) (he : agrees J y z) :
    marginal f u J y = marginal f u J z := by
  have hh (x : X) : agrees J y (f x) ↔ agrees J z (f x) := by
    exact ⟨fun h j hj => (h j hj).trans (he j hj).symm,
      fun h j hj => (h j hj).trans (he j hj)⟩
  simp only [marginal,hh]

variable [Fintype L]

theorem erase_sum (f : X → A → L) (u : X → R) (hi : i ∈ J) (y : A → L) :
    marginal f u (J.erase i) y = ∑ a, marginal f u J (Function.update y i a) := by
  unfold marginal
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [agrees_update hi,ite_and]

theorem recover (hi : i ∈ J)
    (he : marginal f u (J.erase i) y = marginal f v (J.erase i) y)
    (h : ∀ a ≠ y i, marginal f u J (Function.update y i a) =
      marginal f v J (Function.update y i a)) :
    marginal f u J y = marginal f v J y := by
  rw [erase_sum _ _ hi,erase_sum _ _ hi,
    ← add_sum_erase _ _ (mem_univ (y i)),← add_sum_erase _ (fun a => marginal f v J (Function.update y i a)) (mem_univ (y i))] at he
  rw [sum_congr rfl (fun a ha => h a (mem_erase.mp ha).1)] at he
  simpa using add_right_cancel he

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
