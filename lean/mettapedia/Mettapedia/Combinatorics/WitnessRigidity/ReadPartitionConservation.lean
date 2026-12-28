import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionRigidity

/-!
# Under additive conservation the optimal outputs are sums with fixed offsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
open Finset
open scoped Classical

variable {I J A B : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable section

variable {P : Finset I} {F : (I → A) → J → B} {f g : I → A}
  {D L : J → Finset I} {i : I} {j : J}

variable [Nonempty J]
variable [AddCommGroup B] {price : I → A → B} {b : B}
  {d : (I → A) → J → Finset I}

def Conserves (P : Finset I) (price : I → A → B) (b : B) (F : (I → A) → J → B) :=
  ∀ x, ∑ j, F x j = b + ∑ a ∈ P, price a (x a)

omit [DecidableEq J] [Nonempty J] in
theorem Conserves.detects (h : Conserves P price b F)
    (hp : ∀ a ∈ P, ∀ x, ∃ y, price a x ≠ price a y) : Detects P F := by
  intro x i hi
  obtain ⟨y,hy⟩ := hp i hi (x i)
  let u := Function.update x i y
  refine ⟨u,fun a ha => (Function.update_of_ne ha _ _).symm,fun he => hy ?_⟩
  have he' : ∑ a ∈ P, price a (x a) = ∑ a ∈ P, price a (u a) := by
    apply add_left_cancel (a := b)
    rw [← h,← h,he]
  rw [← add_sum_erase _ _ hi,← add_sum_erase P (fun a => price a (u a)) hi] at he'
  have hu : ∑ a ∈ P.erase i, price a (u a) = ∑ a ∈ P.erase i, price a (x a) :=
    sum_congr rfl fun a ha => by rw [show u a = _ from Function.update_of_ne (mem_erase.mp ha).1 _ _]
  rw [hu] at he'
  simpa [u] using add_right_cancel he'

theorem Conserves.difference (h : Conserves P price b F) (hf : Detects P F)
    (hd : ∀ x, Tight P F x (d x)) (x y : I → A) (j : J) :
    F x j - F y j = ∑ a ∈ d x j, (price a (x a) - price a (y a)) := by
  let z := (d x j).piecewise x y
  have hy : F z j = F x j := ((hd x).valid j z (by intro a ha; simp [z,ha])).symm
  have hk (k : J) (hn : k ≠ j) : F z k - F y k = 0 := by
    apply sub_eq_zero.mpr
    symm
    apply (hd y).valid
    rw [rigid hf hd y x]
    intro a ha
    have hh : a ∉ d x j := fun hac => hn (((hd x).unique hf ha).2 _ hac)
    simp [z,hh]
  calc
    _ = ∑ k, (F z k - F y k) := by
      rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hn => hk k hn),hy]
    _ = ∑ a ∈ P, (price a (z a) - price a (y a)) := by
      rw [sum_sub_distrib,sum_sub_distrib,h z,h y,add_sub_add_left_eq_sub]
    _ = ∑ a ∈ d x j, (price a (z a) - price a (y a)) := by
      symm
      exact sum_subset (fun a ha => ((hd x).unique hf ha).1)
        (fun a _ ha => by simp [z,ha])
    _ = _ := sum_congr rfl fun a ha => by simp [z,ha]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
