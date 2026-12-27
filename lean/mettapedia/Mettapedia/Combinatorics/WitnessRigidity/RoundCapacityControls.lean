import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityOptimum
import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityPull

/-!
# Boundary examples for rounds and reachable histories

The second read of a bit can be charged zero after learning its value.
The same second read has positive variation in isolation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- A directed two-point space. -/
def bit : Balls Bool where
  near x _ y := y = true → x = true
  refl _ _ := id
  join h k _ := fun e => h (k e)

def repeated : Protocol Bool Bool :=
  .ask 1 id fun _ => .ask 0 (!·) fun v => .stop v

theorem repeated_local : repeated.Local bit (fun _ => True) := by
  rw [repeated, Protocol.Local]
  refine ⟨limited_iff.mpr ⟨Bool.toNat, ?_, ?_⟩, fun r => ?_⟩
  · intro x y _ h ne
    have le : y = true → x = true := h.1
    change y ≠ x at ne
    cases x <;> cases y <;> simp_all
  · intro x
    cases x <;> decide
  · rw [Protocol.Local]
    refine ⟨limited_iff.mpr ⟨fun _ => 0, ?_, fun _ => le_rfl⟩, fun _ => True.intro⟩
    intro x y _ h ne
    have e : x = y := h.2.elim id fun z => z.1.2.trans z.2.2.symm
    exact (ne (e ▸ rfl)).elim

theorem repeated_global : ¬repeated.Valid bit := by
  rw [repeated, Protocol.Valid]
  rintro ⟨_, tail⟩
  have t := tail true
  rw [Protocol.Valid] at t
  obtain ⟨⟨score, drop, bound⟩, _⟩ := t
  have lt := drop (x := true) (y := false) (r := 1) (fun _ => rfl) (by decide)
  have := bound true
  omega

theorem two_rounds (a : Finset W) :
    Solves Increasing a a (fun b => b.length ≤ 2 ∧ b.sum ≤ 5) ↔ a.card ≤ 11 := by
  rw [budget_iff (Subset.refl _) (fun _ h => h) (A := id)
    (fun d _ => ⟨d, rfl⟩) (tests_increase _) (by decide)]
  rw [show optimum 2 5 = 12 by decide]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
