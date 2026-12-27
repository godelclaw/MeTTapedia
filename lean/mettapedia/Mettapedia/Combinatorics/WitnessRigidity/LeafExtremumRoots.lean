import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceRatio

/-!
# Adding a mark to an untouched tree component strictly raises capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness TwoPrice MenuForce
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable [Fintype V] (sym : Std.Symm E) (irr : ∀ i, ¬E i i)

theorem few (safe : Safe E A) (small : Fintype.card V - A.card ≤ 2)
    (irr : ∀ i, ¬E i i) : Rooted E A := by
  intro t ne
  by_contra! no
  have sub : t ⊆ univ \ A := fun i m => mem_sdiff.mpr ⟨mem_univ _,safe t no i m⟩
  have card := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at card
  obtain ⟨i,hi⟩ := ne
  refine no i hi ⟨?_,fun m => (safe t no i hi m).elim⟩
  intro u hu ei w hw ej
  by_contra e
  have sub' : ({i,u,w} : Finset V) ⊆ t := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have low := card_le_card sub'
  have a : i ≠ u := fun h => irr i (h ▸ ei)
  have b : i ≠ w := fun h => irr i (h ▸ ej)
  simp [a,b,e] at low
  omega

include sym irr

omit [Fintype V] in
theorem plant (tree : Rooted E A) (far : ∀ i ∈ A, ¬Relation.ReflTransGen E i v) :
    Rooted E (insert v A) := by
  obtain ⟨safe,forest⟩ := rooted_iff.mp tree
  refine rooted_iff.mpr ⟨(safe_iff sym irr).mpr ?_,forest⟩
  intro i hi j path
  constructor
  · intro hj
    rcases mem_insert.mp hi with rfl | m <;> rcases mem_insert.mp hj with rfl | n
    · rfl
    · have rev := Relation.reflTransGen_swap.mpr path
      rw [@Std.Symm.swap_eq _ E sym] at rev
      exact (far _ n rev).elim
    · exact (far _ m path).elim
    exact (safe.separated sym i m j path).1 n
  intro t core mem
  obtain ⟨u,hu,leaf⟩ := forest t ⟨j,mem⟩
  exact core_no_leaf core hu Subset.rfl leaf

theorem count_exact (tree : Rooted E A) :
    hits (Proper E) = capacity A ↔ Reaches E A := by
  have low (B) (h : Rooted E B) : capacity B ≤ hits (Proper E) :=
    ((MarkedWidth.binary sym irr (by decide : (2:ZMod 2) = 0)).mpr h).symm.trans_le
      (rank_columns _ _ (fun x y nz => ((fits_table (ZMod 2) _ x y).mp nz).1))
  constructor
  · intro eq v
    by_contra! far
    have fresh : v ∉ A := fun m => far v m .refl
    have le := (low _ (plant sym irr tree far)).trans_eq eq
    have card := card_le_univ (insert v A)
    rw [card_insert_of_notMem fresh] at card
    rw [capacity,card_insert_of_notMem fresh,capacity,pow_succ,
      show Fintype.card V - A.card = Fintype.card V - (A.card+1) + 1 by omega,
      pow_succ (2:ℕ),mul_right_comm] at le
    have pos : 0 < 3^A.card * 2^(Fintype.card V - (A.card+1)) := by positivity
    rw [← mul_assoc] at le
    omega
  intro reach
  exact (rank_all reach (fun _ x => x) (ZMod 2)).symm.trans
    ((MarkedWidth.binary sym irr (by decide)).mpr tree)

end Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
