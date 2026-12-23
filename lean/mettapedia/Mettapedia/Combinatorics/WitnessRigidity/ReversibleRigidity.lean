import Mettapedia.Combinatorics.WitnessRigidity.ReversibleCoordinates
import Mettapedia.Combinatorics.WitnessRigidity.ReversiblePrice

/-!
# Classification of optimal selection machines

With a limit on answer variability, even in the presence of the two
upward requirements on admitted worlds, every smallest correct machine
has subset coordinates. Its readout need not be the least member.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction Disclosure

variable {I A M : Type*} [LinearOrder I] [Fintype I] [Finite M] {s : Finset I}
    {letter : A → Perm I} {K : Machine A I M} {b : ℕ}

theorem rigidity {all some : Set (Finset I) → Prop}
    (gen : generates letter) (ok : correct letter s member K) (few : limited letter s K b)
    (up : Monotone all) (more : Monotone some)
    (every : ∀ v, all (support letter s K v)) (once : ∃ v, some (support letter s K v))
    (optimal : ∀ r, meets letter s b r all some → Nat.card M ≤ r) :
    ∃ B : Finset I, B.Nonempty ∧ B.card ≤ s.card ∧ s.card < B.card + b ∧
      (Fintype.card I).choose B.card = Nat.card M ∧
      ∃ e : M ≃ orbit (Perm I) B, coordinates letter s K e := by
  obtain ⟨u,hu⟩ := once
  obtain ⟨B,h,le,hit,pay,sub,each⟩ := dominant gen ok few u
  have tight : Nat.card M ≤ (Fintype.card I).choose B.card := by
    apply optimal
    apply (requirements gen up more).mpr
    refine ⟨B,h,le,hit,le_rfl,more sub hu,fun D e => ?_⟩
    obtain ⟨v,hv,_⟩ := each D e
    exact up hv (every v)
  refine ⟨B,h,le,hit,pay.antisymm tight,identify tight ?_⟩
  intro D e
  obtain ⟨v,_,eq⟩ := each D e
  exact ⟨v,eq⟩

theorem at_price (gen : generates letter) (ok : correct letter s member K)
    (few : limited letter s K b)
    (cost : Nat.card M = price (Fintype.card I) s.card b) :
    ∃ B : Finset I, B.Nonempty ∧ B.card ≤ s.card ∧ s.card < B.card + b ∧
      ∃ e : M ≃ orbit (Perm I) B, coordinates letter s K e := by
  obtain ⟨B,h,le,hit,_,_,each⟩ := dominant gen ok few K.start
  have tight : Nat.card M ≤ (Fintype.card I).choose B.card := by
    rw [cost]
    have := card_pos.mpr h
    exact endpoints (by omega) le (card_le_univ s)
  refine ⟨B,h,le,hit,identify tight ?_⟩
  intro D e
  obtain ⟨v,_,eq⟩ := each D e
  exact ⟨v,eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
