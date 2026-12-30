import MettapediaFourColor.LocalPortTrackPin

/-!
# Closing a directed cycle at a forced position
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen.Track
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C I : Type} {S : I → I} {A : I → C → Prop}
    {i : I} {c : C} {n N : ℕ}

theorem Live.realize (l : Live S A i n c) :
    ∃ r : ℕ → C, r n = c ∧
      (∀ j, j ≤ n → A (S^[j] i) (r j)) ∧ ∀ j, j < n → r j ≠ r (j+1) := by
  induction n generalizing c with
  | zero =>
    rw [Live] at l
    exact ⟨fun _ => c,rfl,fun j h => by rw [Nat.eq_zero_of_le_zero h]; exact l,
      fun j h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    rw [Live] at l
    obtain ⟨a,y,t,d⟩ := l
    obtain ⟨r,h,g,m⟩ := ih t
    refine ⟨fun j => if j ≤ n then r j else c,ite_eq_right (by omega),?_,?_⟩
    · intro j b
      by_cases it : j ≤ n
      · simpa only [ite_eq_left it] using g j it
      simp only [ite_eq_right (show ¬n+1 ≤ n by omega),show j = n+1 by omega,
        Function.iterate_succ_apply']
      exact a
    · intro j b
      simp only [ite_eq_left (show j ≤ n by omega)]
      by_cases it : j+1 ≤ n
      · rw [ite_eq_left it]
        exact m j it
      simp only [ite_eq_right (show ¬n+1 ≤ n by omega),show j = n by omega,h]
      exact d

open Fin.NatCast

abbrev next (i : Fin (n + 1)) := i + 1

theorem advance (i : Fin (n + 1)) (k : ℕ) : next^[k] i = i + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [next,add_assoc]

theorem back (i : Fin (n + 1)) : next (next^[n] i) = i := by
  rw [← Function.iterate_succ_apply' next n i,advance,Fin.natCast_self,add_zero]

variable {B : Fin (n + 1) → C → Prop} {a : Fin (n + 1)}

theorem close {p : ℕ → C}
    (allowed : ∀ j, j ≤ n → B (next^[j] a) (p j))
    (ok : ∀ j, j < n → p j ≠ p (j + 1)) (endpoints : p n ≠ p 0) :
    ∃ r, Solves next B r := by
  refine ⟨fun i => p (i-a).val,fun i => ?_⟩
  have e := allowed (i-a).val (Nat.le_of_lt_succ (i-a).isLt)
  rw [advance,Fin.cast_val_eq_self,add_sub_cancel] at e
  refine ⟨e,?_⟩
  have step : next i - a = i - a + 1 := by unfold next; abel
  simp only [step,Fin.val_add_one]
  split
  · rename_i h
    rw [h,Fin.val_last]
    exact endpoints
  · rename_i h
    exact ok _ (Fin.val_lt_last h)

theorem pinned (nonempty : ∀ i, ∃ x, B i x) (no : ¬Clash (n + 1) next B)
    (start : Only (B a) c) : ∃ r, Solves next B r := by
  obtain ⟨⟨x,h⟩,cert⟩ := viable nonempty no a (show n ≤ n+1 by omega)
  have last : ∃ y, Live next B a n y ∧ y ≠ c := by
    by_contra g
    have eq {y} (l : Live next B a n y) : y = c :=
      of_not_not fun d => g ⟨y,l,d⟩
    obtain ⟨k,b,t⟩ := cert c ⟨eq h ▸ h,fun _ => eq⟩
    exact no ⟨k,by omega,_,c,t,by rw [back];exact start⟩
  obtain ⟨y,l,d⟩ := last
  obtain ⟨r,e,f,u⟩ := l.realize
  have q := start.2 (r 0) (f 0 (Nat.zero_le _))
  apply close f u
  rwa [e,q]

end
end FourColor.Augment.Local.Port.Vertex.Widen.Track
