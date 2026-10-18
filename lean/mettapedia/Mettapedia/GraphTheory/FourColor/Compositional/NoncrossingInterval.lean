import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching
import Mettapedia.Combinatorics.Matching.Pairing

/-! # Whole intervals of a physical noncrossing matching

The closed interval cut off by one chord is a union of complete pairs.
If its ports are all active, its size is even. Neither assertion enumerates
matchings or places a bound on the boundary width.
-/

namespace Mettapedia.GraphTheory.FourColor.Compositional.NoncrossingInterval

open CyclicBoundaryMatching

variable {n : Nat} (m : Fin n → Fin n)
  (inv : Function.Involutive m) (nc : IsNoncrossingMatching m)

include inv nc

/-- A chord and every chord enclosed by it can be switched together. -/
theorem closed_interval {a b : Fin n} (ab : a < b) (mate : m a = b) :
    ∀ p, p ∈ Finset.Icc a b ↔ m p ∈ Finset.Icc a b := by
  have ba : m b = a := by rw [← mate,inv]
  have forward (p : Fin n) (hp : p ∈ Finset.Icc a b) : m p ∈ Finset.Icc a b := by
    rcases Finset.mem_Icc.mp hp with ⟨ap,pb⟩
    by_cases pa : p = a
    · subst p; simp [mate,ab.le]
    by_cases pe : p = b
    · subst p; simp [ba,ab.le]
    have inside : a < p ∧ p < b := by constructor <;> omega
    have noCross := nc a p
    simp only [ChordsCross,mate] at noCross
    apply Finset.mem_Icc.mpr
    constructor <;> by_contra outside <;> simp only [Fin.lt_def,Fin.le_def] at * <;>
      omega
  intro p
  constructor
  · exact forward p
  · intro hp
    simpa only [inv p] using forward (m p) hp

/-- Active intervals contain whole distinct pairs, at every boundary width. -/
theorem even_interval {a b : Fin n} (ab : a < b) (mate : m a = b)
    (active : ∀ p ∈ Finset.Icc a b, m p ≠ p) :
    Even (Finset.Icc a b).card :=
  MatchingParity.even_card_of_closed_of_involutive inv _
    (fun p hp => (closed_interval m inv nc ab mate p).mp hp) active

end Mettapedia.GraphTheory.FourColor.Compositional.NoncrossingInterval
