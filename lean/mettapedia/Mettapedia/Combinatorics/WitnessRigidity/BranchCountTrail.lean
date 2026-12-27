import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasCone
import Mettapedia.Combinatorics.WitnessRigidity.ProfileFull

/-!
# Short nonbacktracking walks and their reversals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

def Trail (G : Net V) (l : List V) :=
  l.IsChain (fun u v => v ∈ G.adj u) ∧ Straight l

variable {G : Net V} {u v w z : V} {l t : List V}

theorem triples : Straight l ↔ ∀ (p : List V) (i j : V) (t : List V),
    l ≠ p ++ i :: j :: i :: t := by
  induction l with
  | nil => simp [Straight]
  | cons u l ih =>
    constructor
    · intro h p i j t eq
      cases p with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact h.1 rfl
      | cons a p =>
        exact ih.mp (straight_tail h) p i j t (List.cons.inj eq).2
    intro h
    match l with
    | [] | [_] => trivial
    | i :: j :: t =>
      exact ⟨fun e => h [] u i t (by simp [e]),
        ih.mpr fun p x y s e => h (u :: p) x y s (by simp [e])⟩

theorem Trail.reverse (h : Trail G l) : Trail G l.reverse := by
  refine ⟨List.isChain_reverse.mpr (h.1.imp fun _ _ e => G.rev e),?_⟩
  apply triples.mpr
  intro p i j t eq
  apply triples.mp h.2 t.reverse i j p.reverse
  simpa [List.append_assoc] using congrArg List.reverse eq

theorem Trail.tail (h : Trail G (v::l)) : Trail G l :=
  ⟨h.1.tail,straight_tail h.2⟩

theorem Trail.suffix (h : Trail G (l++t)) : Trail G t := by
  induction l with
  | nil => exact h
  | cons _ l ih => exact ih h.tail

theorem Trail.prefix (h : Trail G (l++t)) : Trail G l := by
  have back := h.reverse
  rw [List.reverse_append] at back
  simpa using back.suffix.reverse

theorem Trail.take (h : Trail G l) (m : ℕ) : Trail G (l.take m) := by
  apply Trail.prefix (t := l.drop m)
  simpa

theorem Trail.step (h : Trail G (u::v::l)) : v ∈ G.adj u :=
  (List.isChain_cons_cons.mp h.1).1

theorem Trail.enter (h : Trail G (u::v::w::l)) : w ∈ children G u v :=
  mem_erase.mpr ⟨h.2.1.symm,h.tail.step⟩

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
