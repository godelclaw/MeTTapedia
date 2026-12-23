import Mettapedia.Combinatorics.WitnessRigidity.ContingentArity

/-!
# The first usable higher-order distinction

One sensor is silent. The other can rule out any one incorrect label.
Even repeated use confers no universal advantage below the exact arity
threshold. At the threshold the silent observer can lose forever.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

open Finset
variable {I A : Type*}

def silent (_ : I) (_ : Unit) : Prop := True

def excludes (i j : I) : Prop := i ≠ j

theorem excludes_total [Nontrivial I] (i : I) : ∃ j, excludes i j := by
  obtain ⟨j,h⟩ := exists_ne i
  exact ⟨j,h.symm⟩

theorem excludes_iff (I : Type*) [Fintype I] [Nonempty I] (b : ℕ) :
    Refines (@silent I) excludes b ↔ b < Fintype.card I := by
  constructor
  · intro refines
    by_contra! h
    obtain ⟨j,hj⟩ := refines univ univ_nonempty (by simpa) ⟨(),fun _ _ => trivial⟩
    exact hj j (mem_univ _) rfl
  · intro small t _ size _
    obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (t := (univ : Finset I)) (size.trans_lt (by simpa))
    exact ⟨i,fun j hj e => out ((show j = i from e) ▸ hj)⟩

variable [Fintype A] [Nonempty A] [DecidableEq A] [Fintype I] [Nontrivial I]

theorem Word.threshold (A I : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype I] [Nontrivial I] (n : ℕ) :
    (∀ k : State A → I, (game A).system.observed k excludes (population A n) n →
      (game A).system.observed k silent (population A n) n) ↔
      Fintype.card A ^ n < Fintype.card I := by
  rw [comparison A (fun _ => ⟨(),trivial⟩) excludes_total,excludes_iff]

/-- At the threshold the separation can persist against an arbitrary
increase in the losing strategy's time budget. -/
theorem Word.permanent {n : ℕ} (size : Fintype.card I ≤ Fintype.card A ^ n) :
    ∃ k : State A → I, (game A).system.observed k excludes (population A n) n ∧
      ∀ m, ¬ (game A).system.observed k silent (population A n) m := by
  have bad := mt (threshold A I n).mp size.not_gt
  push Not at bad
  obtain ⟨k,yes,_⟩ := bad
  refine ⟨k,yes,fun m win => never (A := A) n m ?_⟩
  have ok := (game A).system.erase_sensor k silent (c := ()) (fun _ => trivial) (win ())
  exact (game A).system.wins_down (t := System.cell k silent (population A n) ())
    (fun _ hx => ⟨hx,trivial⟩) ok

end Mettapedia.Combinatorics.WitnessRigidity.Contingent
