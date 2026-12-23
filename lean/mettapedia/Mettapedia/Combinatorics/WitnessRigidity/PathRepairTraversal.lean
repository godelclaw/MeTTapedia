import Mettapedia.Combinatorics.WitnessRigidity.PathRepairTime

/-!
# An optimal sequence indexed by elapsed time
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


theorem sequence {R : Clock → Clock → Prop} (h : Relation.TransGen R x y)
    (ht : ∀ {u v}, R u v → Tick n u v) :
    ∃ (m : ℕ) (p : ℕ → Clock), p 0 = x ∧ p m = y ∧
      (∀ i < m, R (p i) (p (i+1))) ∧
      elapsed n y = elapsed n x + m := by
  induction h with
  | @single y h =>
    refine ⟨1,fun i => if i = 0 then x else y,rfl,rfl,?_,?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact h
    simpa using (ht h).time
  | @tail y z _ h ih =>
    obtain ⟨m,p,hx,hy,hs,he⟩ := ih
    refine ⟨m+1,fun i => if i ≤ m then p i else z,by simpa using hx,by simp,?_,?_⟩
    · intro i hi
      dsimp only
      rw [ite_eq_left (Nat.le_of_lt_succ hi)]
      by_cases hh : i = m
      · subst i
        rw [ite_eq_right (by omega),hy]
        exact h
      rw [ite_eq_left (by omega)]
      exact hs i (by omega)
    rw [(ht h).time,he,Nat.cast_succ,add_assoc]

theorem path (n : ℕ) :
    ∃ (m : ℕ) (p : ℕ → Clock), m+1 = 2^(n+1) ∧ p 0 = 0 ∧ p m = finish ∧
      (∀ i < m, Advance n (radius n+1) (p i) (p (i+1))) := by
  obtain ⟨m,p,hs,he,ha,ht⟩ := sequence (n := n) (schedule n) (fun h => h.tick)
  refine ⟨m,p,?_,hs,he,ha⟩
  have hh := total n
  rw [ht,show elapsed n 0 = 0 by simp [elapsed],zero_add] at hh
  exact_mod_cast hh

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
