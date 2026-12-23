import Mettapedia.Combinatorics.WitnessRigidity.ReversibleAnswers
import Mettapedia.Combinatorics.WitnessRigidity.ReversibleInside

/-!
# Memory versus the number of different answers at the same set

A single restriction at the starting set already forces the lower
bound. The memory state itself need not be a function of the current
set, and the answer may depend on the entire history.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

universe u
variable {I : Type u} {A M : Type*} [DecidableEq I] {s : Finset I} {letter : A → Perm I}
    {K : Machine A I M} {b : ℕ}

theorem equivariant_member : equivariant (Perm I) (member (I := I)) :=
  fun g t i => image_mem g t i

def limited (letter : A → Perm I) (s : Finset I) (K : Machine A I M) (b : ℕ) :=
  ∀ t : Finset I, ∃ u : Finset I, u.card ≤ b ∧ choices letter s K t ⊆ ↑u

def attainable (letter : A → Perm I) (s : Finset I) (b r : ℕ) :=
  ∃ (M : Type u) (_ : Finite M) (K : Machine A I M),
    Nat.card M ≤ r ∧ correct letter s member K ∧ limited letter s K b

variable [Fintype I]

theorem index_set (t : Finset I) :
    (stabilizer (Perm I) (↑t : Set I)).index = (Fintype.card I).choose t.card := by
  have eq : stabilizer (Perm I) (↑t : Set I) = stabilizer (Perm I) t := by
    ext g
    simp only [mem_stabilizer_iff,← coe_smul_finset,coe_inj]
  rw [eq,Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer (Perm I) t),
    orbit_size]

theorem necessary [Finite M] (gen : generates letter) (ok : correct letter s member K)
    {u : Finset I} (le : u.card ≤ b) (few : choices letter s K s ⊆ ↑u) :
    ∃ l : ℕ, 0 < l ∧ l ≤ s.card ∧ s.card < l+b ∧
      (Fintype.card I).choose l ≤ Nat.card M := by
  classical
  obtain ⟨B,ne,sub,_,bound,all⟩ := extract_answers gen equivariant_member ok
  let t := B.toFinset
  have eq : (↑t : Set I) = B := Set.coe_toFinset B
  rw [← eq] at ne sub bound all
  have incl : t ⊆ s := fun i h => sub h
  have pay : s.card < t.card + u.card := by
    apply hit_lower incl
    intro g same
    obtain ⟨i,hi,mem⟩ := all g
    rw [same] at mem
    rw [← coe_smul_finset] at hi
    exact ⟨i,hi,few mem⟩
  rw [index_set] at bound
  exact ⟨t.card,card_pos.mpr ne,card_le_card incl,by omega,bound⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
