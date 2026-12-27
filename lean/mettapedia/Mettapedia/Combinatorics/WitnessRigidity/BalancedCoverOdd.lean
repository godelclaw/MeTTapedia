import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverInduction

/-!
# Selectors exist on every odd finite type
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] {A B : Select U}

def move (e : U ≃ V) (A : Select U) : Select V :=
  fun x => A (x ∘ e) ∘ e.symm

omit [Fintype U] [Fintype V] in
theorem moved (e : U ≃ V) (h : Selector A) : Selector (move e A) := by
  constructor
  · intro x j
    simpa [move] using h.inside (x ∘ e) (e.symm j)
  intro x y g
  have a : fits (A (x ∘ e)) (y ∘ e) := by
    intro i
    simpa [move] using g (e i)
  unfold move
  rw [h.stable _ _ a]

theorem gap_move (e : U ≃ V) (A : Select U) (x : V → Bool) :
    gap (move e A x) = gap (A (x ∘ e)) :=
  Equiv.sum_comp e.symm (fun i => grade (A (x ∘ e) i))

theorem transport (e : U ≃ V) (h : Pair A B) : Pair (move e A) (move e B) := by
  refine ⟨moved e h.first,moved e h.second,?_,?_,?_,?_⟩
  · intro x
    rw [gap_move]
    exact h.high _
  · intro x
    rw [gap_move]
    exact h.low _
  · intro x
    rw [gap_move,gap_move,← h.covers]
    exact ⟨fun ⟨i,a⟩ => ⟨e.symm i,by simpa using a⟩,fun ⟨i,a⟩ => ⟨e i,a⟩⟩
  intro x
  rw [gap_move,gap_move]
  exact h.unique _

theorem on_fin (n : ℕ) : ∃ A B : Select (Fin (2*n+1)), Pair A B := by
  induction n with
  | zero =>
    let e : Unit ≃ Fin (2*0+1) := Fintype.equivOfCardEq (by simp)
    exact ⟨_,_,transport e start⟩
  | succ n ih =>
    obtain ⟨A,B,g⟩ := ih
    let e : (Fin (2*n+1) ⊕ Bool) ≃ Fin (2*(n+1)+1) :=
      Fintype.equivOfCardEq (by simp; omega)
    exact ⟨_,_,transport e (next g)⟩

theorem selectors {n : ℕ} (size : Fintype.card U = 2*n+1) :
    ∃ A B : Select U, Pair A B := by
  obtain ⟨a,b,h⟩ := on_fin n
  let e : Fin (2*n+1) ≃ U := Fintype.equivOfCardEq (by simp [size])
  exact ⟨_,_,transport e h⟩

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
