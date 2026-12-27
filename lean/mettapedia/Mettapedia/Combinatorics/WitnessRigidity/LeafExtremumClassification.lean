import Mettapedia.Combinatorics.WitnessRigidity.LeafExtremumRoots

/-!
# The equality cases for every field and every nontrivial ordered palette
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness TwoPrice MenuForce
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem scale_eq (u k : ℕ) (small : u ≤ 2) :
    8 * (3^(u+k)*2^k) = H (2*u+3*k) * (3^k * 2^u) := by
  have eq : 8 * 3^u = H (2*u) * 2^u := by interval_cases u <;> decide
  rw [shift,pow_add]
  rw [← mul_assoc,← mul_assoc,eq]
  ring

variable [Fintype V] {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
variable (h : Marking π A)
variable (full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card)

def Shape (X : Type) [Fintype X] (A : Finset V) :=
  Fintype.card V - A.card ≤ 2 ∧ Fintype.card X = Fintype.card V + A.card

include h full

theorem shape_tree (ok : Shape X A) : Rooted E A :=
  few ((maximum sym irr h).mp full).1 ok.1 irr

omit h in
theorem at_capacity (ok : Shape X A) :
    8 * (leafCut π E sym irr).count = H (Fintype.card X + Fintype.card V) * capacity A := by
  obtain ⟨small,size⟩ := ok
  have sub := card_le_univ A
  have e := scale_eq _ A.card small
  rw [Nat.sub_add_cancel sub,
    show 2*(Fintype.card V-A.card)+3*A.card = Fintype.card X+Fintype.card V by omega] at e
  rw [full]
  exact e

theorem iff_capacity {C : ℕ} (lo : best (Fin 2) (leafCut π E sym irr).relation univ ≤ C) :
    8 * (leafCut π E sym irr).count = H (Fintype.card X + Fintype.card V) * C ↔
      Shape X A ∧ C = capacity A := by
  constructor
  · intro eq
    have ok := (comparison sym irr h full lo).2 eq
    exact ⟨ok,Nat.eq_of_mul_eq_mul_left (TwoPrice.positive _)
      (eq.symm.trans (at_capacity sym irr full ok))⟩
  rintro ⟨ok,rfl⟩
  exact at_capacity sym irr full ok

theorem ordered (L : Type*) [LinearOrder L] [Nontrivial L] :
    8 * (leafCut π E sym irr).count = H (Fintype.card X + Fintype.card V) *
      best L (leafCut π E sym irr).relation univ ↔ Shape X A := by
  rw [iff_capacity sym irr h full (TwoPrice.compare _ _)]
  refine and_iff_left_of_imp (fun ok => ?_)
  obtain ⟨p,hp⟩ := achieved L (leafCut π E sym irr).relation univ
  rw [← hp]
  exact (cut_ordered sym irr h p).mpr (shape_tree sym irr h full ok)

theorem fields (K : Type*) [Field K] :
    8 * (leafCut π E sym irr).count = H (Fintype.card X + Fintype.card V) *
      (leafCut π E sym irr).cost K ↔ Shape X A ∧ ((2:K) = 0 ∨ Reaches E A) := by
  rw [iff_capacity sym irr h full (C := (leafCut π E sym irr).cost K) (TwoPrice.rank _ K)]
  refine and_congr_right (fun ok => ?_)
  have root := shape_tree sym irr h full ok
  by_cases two : (2:K) = 0
  · exact iff_of_true ((cut_binary sym irr h two).mpr root) (.inl two)
  rw [cut_cost sym irr h two,or_iff_right two,count_exact sym irr root]

end Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
