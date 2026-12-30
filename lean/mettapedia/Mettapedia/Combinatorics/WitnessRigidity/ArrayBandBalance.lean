import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandOpposite

/-!
# A deterministic per-test capacity theorem for combining local test systems
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


theorem balance (G : Finset I) (f : I → Fin r → ℕ)
    (hf : ∀ i ∈ G, ∀ c, f i c ≤ k)
    (ht : (∑ i ∈ G, ∑ c, f i c) + r*k ≤ r*u) :
    ∃ σ : I → Equiv.Perm (Fin r), ∀ c, (∑ i ∈ G, f i (σ i c)) ≤ u := by
  obtain ⟨σ,hσ⟩ := arrange G f (k := k)
    (fun i hi c d => (hf i hi c).trans (Nat.le_add_left k (f i d)))
  let F := fun c => ∑ i ∈ G, f i (σ i c)
  have he : (∑ c, F c) + r*k ≤ r*u := by
    unfold F
    rw [sum_comm]
    have hh (i : I) : ∑ c, f i (σ i c) = ∑ c, f i c := Equiv.sum_comp (σ i) (f i)
    simp_rw [hh]
    exact ht
  refine ⟨σ,fun c => ?_⟩
  have hh : ∑ _d : Fin r, F c ≤ ∑ d, (F d + k) := sum_le_sum fun d _ => hσ c d
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at hh
  exact le_of_mul_le_mul_left (hh.trans he) (Nat.zero_lt_of_lt c.isLt)

def merge (P : Finset J) (A : J → Fin r → Finset I)
    (σ : J → Equiv.Perm (Fin r)) (c : Fin r) :=
  P.biUnion fun i => A i (σ i c)

theorem assemble (P : Finset J) (A : J → Fin r → Finset I)
    (hf : ∀ j ∈ P, ∀ c, (A j c).card ≤ k)
    (ht : (∑ j ∈ P, ∑ c, (A j c).card) + r*k ≤ r*u) :
    ∃ σ, ∀ c, (merge P A σ c).card ≤ u := by
  obtain ⟨σ,hσ⟩ := balance P (fun j c => (A j c).card) hf ht
  exact ⟨σ,fun c => card_biUnion_le.trans (hσ c)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
