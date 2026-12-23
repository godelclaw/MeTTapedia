import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairRepeat

/-!
# Extract monotone histories with every intermediate state inside the box
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def Between (n r : ℕ) (y x : Clock) :=
  Accurate n r x ∧ ∀ j ≤ n, 0 ≤ x j ∧ x j ≤ y j

theorem series (h : Relation.TransGen (Across n r L) 0 y) :
    ∃ (t : ℕ) (p : ℕ → Clock), p 0 = 0 ∧ p t = y ∧
      (∀ i ≤ t, Between n r y (p i)) ∧ (∀ i < t, distance₁ n (p i) (p (i+1)) ≤ L) := by
  induction h with
  | @single y h =>
    refine ⟨1,fun i => if i = 0 then 0 else y,rfl,rfl,?_,?_⟩
    · intro i _
      dsimp only
      split
      · exact ⟨h.left,fun j hj => ⟨le_rfl,h.grows j hj⟩⟩
      exact ⟨h.right,fun j hj => ⟨h.grows j hj,le_rfl⟩⟩
    intro i hi
    have hh : i = 0 := by omega
    subst i
    exact h.size
  | @tail x y _ h ih =>
    obtain ⟨t,p,hs,hx,hb,hm⟩ := ih
    refine ⟨t+1,fun i => if i ≤ t then p i else y,by simpa using hs,by simp,?_,?_⟩
    · intro i _
      dsimp only
      split
      · rename_i hi
        exact ⟨(hb i hi).1,fun j hj => ⟨((hb i hi).2 j hj).1,
          ((hb i hi).2 j hj).2.trans (h.grows j hj)⟩⟩
      refine ⟨h.right,fun j hj => ⟨?_,le_rfl⟩⟩
      have hh := ((hb t le_rfl).2 j hj).1
      rw [hx] at hh
      exact hh.trans (h.grows j hj)
    intro i hi
    dsimp only
    rw [ite_eq_left (Nat.le_of_lt_succ hi)]
    by_cases hh : i = t
    · subst i
      rw [ite_eq_right (by omega),hx]
      exact h.size
    rw [ite_eq_left (by omega)]
    exact hm i (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
