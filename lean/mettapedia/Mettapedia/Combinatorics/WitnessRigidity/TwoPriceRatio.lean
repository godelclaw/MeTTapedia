import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceMarked
import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceExact

/-!
# The rank bound already holds for the optimum over two prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

theorem compare {W Y L : Type*} [LinearOrder L] [Nontrivial L]
    (R : W → Y → Prop) (t : Finset W) :
    best (Fin 2) R t ≤ best L R t := by
  obtain ⟨a,b,lt⟩ := exists_pair_lt L
  let e : Fin 2 → L := fun i => if i = 0 then a else b
  have reflect (i j) (le : e i ≤ e j) : i ≤ j := by
    fin_cases i <;> fin_cases j <;> first | decide | exact (lt.not_ge le).elim
  obtain ⟨p,hp⟩ := achieved (Fin 2) R t
  rw [← hp]
  refine le_trans ?_ (le_best _ _ (e ∘ p))
  apply width_le_iff.mpr
  intro u sub privateRows
  apply card_le_width sub
  intro w hw
  obtain ⟨x,hx,only⟩ := privateRows w hw
  exact ⟨x,hx,fun v hv ok le => only v hv ok (reflect _ _ le)⟩

theorem rank {W Y L : Type*} [Fintype W] [Fintype Y] [LinearOrder L] [Nonempty L]
    (R : W → Y → Prop) (K : Type*) [Field K] :
    best L R univ ≤ (table K R).rank := by
  obtain ⟨p,h⟩ := achieved L R univ
  rw [← h]
  exact SpokeFit.ordered_bound (fits_table K _) p

variable [Fintype V] {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
open MenuForce Priced
variable (h : Marking π A)
variable (full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card)
include h full

theorem comparison {C : ℕ} (lo : best (Fin 2) (leafCut π E sym irr).relation univ ≤ C) :
    8 * (leafCut π E sym irr).count ≤ H (Fintype.card X + Fintype.card V) * C ∧
    (8 * (leafCut π E sym irr).count = H (Fintype.card X + Fintype.card V) * C →
      Fintype.card V - A.card ≤ 2 ∧ Fintype.card X = Fintype.card V + A.card) := by
  obtain ⟨safe,sparse,bip⟩ := (maximum sym irr h).mp full
  obtain ⟨m,le⟩ := bound sym irr safe sparse bip univ
  rw [univ_inter,card_sdiff_of_subset (subset_univ _),card_univ] at le
  have lb := leaf_lower h
  have sub := card_le_univ A
  rw [(reduction sym irr h).ordered] at lo
  have cmp := (le.larger (m.realize.trans lo)).price
    (n := Fintype.card X + Fintype.card V) (by omega)
  rw [Nat.sub_add_cancel sub] at cmp
  rw [full]
  refine ⟨cmp.1,fun e => ?_⟩
  have last := cmp.2 e
  exact ⟨last.1,by omega⟩

theorem ratio :
    8 * (leafCut π E sym irr).count ≤ H (Fintype.card X + Fintype.card V) *
      best (Fin 2) (leafCut π E sym irr).relation univ :=
  (comparison sym irr h full le_rfl).1

theorem ordered_ratio (L : Type*) [LinearOrder L] [Nontrivial L] :
    8 * (leafCut π E sym irr).count ≤ H (Fintype.card X + Fintype.card V) *
      best L (leafCut π E sym irr).relation univ :=
  (ratio sym irr h full).trans (Nat.mul_le_mul_left _ (compare _ _))

theorem rank_ratio (K : Type*) [Field K] :
    8 * (leafCut π E sym irr).count ≤
      H (Fintype.card X + Fintype.card V) * (leafCut π E sym irr).cost K :=
  (ratio sym irr h full).trans (Nat.mul_le_mul_left _ (rank _ K))

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
