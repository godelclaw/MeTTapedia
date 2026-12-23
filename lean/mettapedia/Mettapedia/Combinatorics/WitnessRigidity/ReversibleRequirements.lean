import Mettapedia.Combinatorics.WitnessRigidity.ReversibleDominance

/-!
# Exact memory with upward requirements on admitted worlds

Fix an upward property required at every memory state and a second one
required at some state. A single orbit construction suffices whenever
any finite machine meets these conditions. The properties need not be
invariant under relabeling.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

universe u

variable {I : Type u} {A : Type*} [LinearOrder I] [Fintype I] {s : Finset I}
    {letter : A → Perm I} {b r : ℕ}

def meets (letter : A → Perm I) (s : Finset I) (b r : ℕ)
    (all some : Set (Finset I) → Prop) :=
  ∃ (M : Type u) (_ : Finite M) (K : Machine A I M), Nat.card M ≤ r ∧
    correct letter s member K ∧ limited letter s K b ∧
    (∀ v, all (support letter s K v)) ∧ ∃ v, some (support letter s K v)

theorem requirements {all some : Set (Finset I) → Prop}
    (gen : generates letter) (up : Monotone all) (more : Monotone some) :
    meets letter s b r all some ↔
      ∃ B : Finset I, B.Nonempty ∧ B.card ≤ s.card ∧ s.card < B.card + b ∧
        (Fintype.card I).choose B.card ≤ r ∧ some (worlds s.card B) ∧
        ∀ D : Finset I, D.card = B.card → all (worlds s.card D) := by
  constructor
  · rintro ⟨M,fin,K,cost,ok,few,every,u,hu⟩
    obtain ⟨B,h,le,hit,pay,sub,each⟩ := dominant gen ok few u
    refine ⟨B,h,le,hit,pay.trans cost,more sub hu,fun D e => ?_⟩
    obtain ⟨v,hv,_⟩ := each D e
    exact up hv (every v)
  rintro ⟨B,h,le,hit,pay,one,each⟩
  obtain ⟨t,sub,e⟩ := exists_subset_card_eq le
  have ne : t.Nonempty := card_pos.mp (e.symm ▸ card_pos.mpr h : 0 < t.card)
  refine ⟨orbit (Perm I) t,inferInstance,minimum letter ne,?_,minimum_ok ne sub letter,
    minimum_limited ne sub (by omega) letter,?_,?_⟩
  · rwa [orbit_size,e]
  · intro u
    rw [full_support gen ne sub]
    apply each
    obtain ⟨_,g,rfl⟩ := u
    exact (size _ _).trans e
  · let u : orbit (Perm I) t := ⟨B,move e⟩
    refine ⟨u,?_⟩
    rw [full_support gen ne sub]
    exact one

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
