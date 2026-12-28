import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionStability

/-!
# An everywhere optimal adaptive scheme must use fixed disjoint coordinate sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
open Finset
open scoped Classical

variable {I J A B : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable section

variable {P : Finset I} {F : (I → A) → J → B} {f g : I → A}
  {D L : J → Finset I} {i : I} {j : J}

variable [Nonempty J]

variable {d : (I → A) → J → Finset I}

omit [DecidableEq I] in
theorem Tight.restrict (h : Tight P F f D) (hf : Detects P F)
    (hg : Tight P F g L) (he : ∀ a ∈ P, f a = g a) : D = L := by
  funext k
  exact Subset.antisymm
    (h.included hf hg.valid (fun a ha => he a (hg.unique hf ha).1))
    (hg.included hf h.valid (fun a ha => (he a (h.unique hf ha).1).symm))

theorem replace (hf : Detects P F) (hd : ∀ x, Tight P F x (d x))
    (f g : I → A) (s : Finset I) : d (s.piecewise g f) = d f := by
  induction s using Finset.induction_on with
  | empty => rw [piecewise_empty]
  | @insert a s _ ih =>
    rw [piecewise_insert,← ih]
    exact (hd _).step (i := a) hf (hd _) fun i hi => Function.update_of_ne hi _ _

omit [DecidableEq I] in
theorem rigid (hf : Detects P F) (hd : ∀ x, Tight P F x (d x)) (f g : I → A) :
    d f = d g := by
  rw [← replace hf hd f g P]
  exact (hd _).restrict hf (hd _) (by intro a ha; simp [ha])

omit [DecidableEq I] in
/-- The input type can have infinitely many irrelevant coordinates. -/
theorem factor [Nonempty A] (hf : Detects P F) :
    (∀ x, ∃ d, Tight P F x d) ↔
      ∃ c : I → J, ∀ x, Local F x (fun j => P.filter (fun a => c a = j)) := by
  constructor
  · intro h
    choose d hd using h
    let x : I → A := fun _ => Classical.arbitrary A
    obtain ⟨c,hc⟩ := (hd x).partition hf
    refine ⟨c,fun y => ?_⟩
    rw [← show d x = _ from funext hc,rigid hf hd x y]
    exact (hd y).valid
  rintro ⟨c,hc⟩ x
  exact ⟨_,hc x,by simp [sum_card_fiberwise_eq_card_filter]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
