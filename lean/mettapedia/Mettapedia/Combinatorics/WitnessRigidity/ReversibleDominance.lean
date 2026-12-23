import Mettapedia.Combinatorics.WitnessRigidity.ReversibleWorlds

/-!
# Replacing a controller by one carrying a subset

Enlarge the support of a chosen state to a maximal one and take the
common intersection B of its worlds. Every translate of B defines a
population containing some support of the original machine. The
population for B itself also contains the chosen support.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction Disclosure

variable {I A M : Type*} [DecidableEq I] [Fintype I] [Finite M]
    {s : Finset I} {letter : A → Perm I} {K : Machine A I M} {b : ℕ}

theorem dominant (gen : generates letter) (ok : correct letter s member K)
    (few : limited letter s K b) (u : M) :
    ∃ B : Finset I, B.Nonempty ∧ B.card ≤ s.card ∧ s.card < B.card + b ∧
      (Fintype.card I).choose B.card ≤ Nat.card M ∧
      support letter s K u ⊆ worlds s.card B ∧
      ∀ D : Finset I, D.card = B.card → ∃ v, support letter s K v ⊆ worlds s.card D ∧
        shared member (support letter s K v) = ↑D := by
  obtain ⟨F,sub,max⟩ := (Set.finite_range (support letter s K)).exists_le_maximal
    (Set.mem_range_self u)
  have ne : F.Nonempty := by
    by_contra no
    have le : F ⊆ support letter s K K.start := fun x hx => (no ⟨x,hx⟩).elim
    exact no ⟨s,max.2 (Set.mem_range_self K.start) le (start_mem ..)⟩
  obtain ⟨t,ht⟩ := ne
  obtain ⟨v,rfl⟩ := max.1
  obtain ⟨B,h,common⟩ := reveals gen ok few v t ht
  have eq : (↑B : Set I) = shared member (support letter s K v) := Set.ext common
  have insideW : support letter s K v ⊆ worlds s.card B := by
    intro z hz
    refine ⟨?_,fun i hi => (common i).mp hi z hz⟩
    obtain ⟨l,_,rfl⟩ := hz
    exact size ..
  have occ : orbit (Perm I) (support letter s K v) ⊆ Set.range (support letter s K) := by
    rintro _ ⟨g,rfl⟩
    exact exact_translate gen max g
  have fixed : stabilizer (Perm I) (support letter s K v) ≤ stabilizer (Perm I) (↑B : Set I) := by
    intro g hg
    rw [mem_stabilizer_iff,eq,← shared_moves equivariant_member,mem_stabilizer_iff.mp hg]
  have pay := Nat.le_of_dvd (index_bound occ).1 (Subgroup.index_dvd_of_le fixed)
  rw [index_set] at pay
  have sz := (insideW ht).1
  refine ⟨B,⟨K.answer v,eq.ge (compatible letter s member K ok v)⟩,
    (card_le_card (insideW ht).2).trans sz.le,by omega,pay.trans (index_bound occ).2,
    Set.Subset.trans sub insideW,?_⟩
  intro D e
  obtain ⟨g,rfl⟩ := move e.symm
  obtain ⟨w,ew⟩ := exact_translate gen max g
  refine ⟨w,?_,?_⟩
  · rw [ew,worlds_move]
    exact Set.smul_set_mono insideW
  rw [ew,shared_moves equivariant_member,coe_smul_finset,eq]

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
