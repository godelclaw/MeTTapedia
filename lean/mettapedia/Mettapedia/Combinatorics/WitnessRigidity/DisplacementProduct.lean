import Mettapedia.Combinatorics.WitnessRigidity.DisplacementMessage

/-!
# Independent repetitions, with the same timing guarantees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset

variable {X Y Z : Type*} [Add X] [Sub Y] {f : X → Y} {A : Finset Z}

def copies (n : ℕ) (f : X → Y) (x : Fin n → X) := fun j => f (x j)

def words (n : ℕ) (A : Finset Z) := Fintype.piFinset (fun _ : Fin n => A)

theorem word_count (n : ℕ) (A : Finset Z) : #(words n A) = #A ^ n := by
  rw [words,Fintype.card_piFinset]
  simp

theorem Exact.repeat (e : Exact f A) (n : ℕ) : Exact (copies n f) (words n A) := by
  constructor
  · obtain ⟨read,h⟩ := e.upper
    refine ⟨fun a t j => read (a j) (t j), fun x y q => ?_⟩
    choose a ha u using fun j => h (x j) (y j) (congrFun q j)
    exact ⟨a,Fintype.mem_piFinset.mpr ha,fun t => funext (fun j => u j (t j))⟩
  · obtain ⟨c,t,label,h⟩ := e.lower
    refine ⟨fun _ => c, fun _ => t, fun u j => label (u j), fun a ha => ?_⟩
    choose x y p q v using fun j => h (a j) (Fintype.mem_piFinset.mp ha j)
    exact ⟨x,y,funext p,funext q,funext v⟩

theorem Exact.powers [Nonempty Y] (e : Exact f A) (n r : ℕ) :
    (Before (copies n f) r ↔ #A ^ n ≤ r) ∧ (After (copies n f) r ↔ #A ^ n ≤ r) := by
  simpa only [word_count] using (e.repeat n).price r

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
