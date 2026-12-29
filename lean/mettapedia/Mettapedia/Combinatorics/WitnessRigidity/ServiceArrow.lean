import Mettapedia.Combinatorics.WitnessRigidity.ServiceDetection
import Mettapedia.Combinatorics.WitnessRigidity.ServiceTie

/-!
# Product allocations and coordinatewise offer steps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}
variable {P : X → Z → ℚ} {k : ℚ}

def independent (n : ℕ) (P : X → Z → ℚ) (x : Fin n → X) (z : Fin n → Z) :=
  ∏ i, P (x i) (z i)

theorem Allocation.all_pos (h : Allocation d s w P) {n : ℕ}
    (x : Fin n → X) (z : Fin n → Z) :
    0 < independent n P x z ↔ ∀ i, 0 < P (x i) (z i) := by
  refine ⟨fun hp i => ?_,fun hp => prod_pos fun i _ => hp i⟩
  apply lt_of_le_of_ne (h.nonneg _ _)
  exact Ne.symm (prod_ne_zero_iff.mp hp.ne' i (mem_univ _))

theorem Allocation.power (h : Allocation d s w P) (n : ℕ) :
    Allocation (repeatMap n d) (repeatMap n s) (weight n w) (independent n P) := by
  refine ⟨fun x z => prod_nonneg (fun _ _ => h.nonneg _ _),
    fun x z hp i => h.support _ _ ((h.all_pos x z).mp hp i),?_,?_⟩
  · intro x
    unfold independent
    rw [← Fintype.prod_sum (fun i z => P (x i) z)]
    simp [h.row]
  intro z
  unfold independent
  rw [← Fintype.prod_sum (fun i x => P x (z i))]
  simp only [h.column,weight]

theorem Allocation.steps (h : Allocation d s w P) {n : ℕ} {a b : Fin n → Z} :
    Arrow (independent n P) (repeatMap n d') (repeatMap n s') a b ↔
      ∀ i, Arrow P d' s' (a i) (b i) := by
  constructor
  · rintro ⟨x,hx,he⟩ i
    exact ⟨x i,(h.all_pos x a).mp hx i,he i⟩
  intro hi
  unfold Arrow at hi
  choose x hp he using hi
  exact ⟨x,(h.all_pos x a).mpr hp,he⟩

theorem Allocation.wait (h : Allocation d s w P) (he : Extends d s d' s') {z : Z}
    (hz : 0 < w z) : Arrow P d' s' z z := by
  obtain ⟨x,hx⟩ := (h.incoming z).mp hz
  exact ⟨x,hx,he _ _ (h.support x z hx)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
