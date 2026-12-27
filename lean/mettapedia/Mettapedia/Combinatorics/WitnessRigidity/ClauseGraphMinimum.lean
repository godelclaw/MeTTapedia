import Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphProof

/-!
# A graph fixed before choosing any split, with the exact cost per independent alphabet
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

def readsNeeded (k : ℕ) := if k ≤ 3 then k else 2*k-2

theorem cost (A : Type) [Fintype A] [Nonempty A] :
    IsLeast {n | ∃ s : List A, universal s ∧ s.length = n}
      (readsNeeded (Fintype.card A)) := by
  unfold readsNeeded
  split
  next h => exact minimum_small h
  next h => exact minimum (by omega)

def reorder (H : Formula V m) (s : ∀ i, List (H.alphabet i)) : Formula V m :=
  { H with word := s }

variable (H : Formula V m) [∀ i, Fintype (H.alphabet i)] [∀ i, Nonempty (H.alphabet i)]

def optimum :=
  ∑ i, (readsNeeded (Fintype.card (H.alphabet i))-1) * 3

theorem exact_size [Fintype V] :
    IsLeast {n | ∃ s, prepared (reorder H s) ∧ Fintype.card (Vertex (reorder H s)) = n}
      (3 + (Fintype.card V * 2 + optimum H)) := by
  constructor
  · have pick (i : Fin m) : ∃ t : List (H.alphabet i), universal t ∧
        t.length = readsNeeded (Fintype.card (H.alphabet i)) := (cost _).1
    choose s ok len using pick
    refine ⟨s,ok,?_⟩
    rw [vertex_count]
    simp [reorder,len,optimum]
  rintro _ ⟨s,h,rfl⟩
  rw [vertex_count]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  have low := (cost (H.alphabet i)).2 (show (s i).length ∈
    {n | ∃ t : List (H.alphabet i), universal t ∧ t.length = n} from ⟨_,h i,rfl⟩)
  change _ ≤ ((s i).length-1)*3
  omega

theorem fixed_graph [Fintype V] (nonempty : 0 < m) :
    ∃ s, prepared (reorder H s) ∧
      Fintype.card (Vertex (reorder H s)) = 3 + (Fintype.card V * 2 + optimum H) ∧
      (Colourable (reorder H s) ↔ ∃ z, satisfies H z) ∧
      ∀ b, (∃ o : V → Bool, ProofPullback.lower (localSource H (combine o)) b) →
        ∀ n D, graphProof (reorder H s) n D → b-m ≤ n := by
  obtain ⟨s,h,e⟩ := (exact_size H).1
  refine ⟨s,h,e,prepared_iff_sat h,?_⟩
  exact fun _ lb _ _ proof => one_hard_split nonempty h lb proof

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
