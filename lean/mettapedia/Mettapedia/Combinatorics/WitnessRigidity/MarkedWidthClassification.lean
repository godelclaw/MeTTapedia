import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthGrowth

/-!
# Full binary rank and every ordered price width have the same threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}
variable [Fintype V] {K : Type*} [Field K]

theorem Minor.matches (m : Minor E A univ) (i j : m.I) :
    test A (Proper E) (read A (m.lists i)) (m.word j) ↔ i = j := by
  rw [test_iff,entry_read (m.valid i),Accept,and_iff_right (m.proper j),m.diag]

theorem Minor.lower (m : Minor E A univ) :
    m.size ≤ freeWidth (test A (Proper E)) univ := by
  let e := (Fintype.equivFin m.I).symm
  apply free_iff.mpr
  refine ⟨fun i => read A (m.lists (e i)),fun j => m.word (e j),?_,
    fun _ => mem_univ _,fun _ => (m.matches _ _).mpr rfl,?_⟩
  · intro i j eq
    apply e.injective
    apply (m.matches _ _).mp
    rw [show read A (m.lists (e i)) = read A (m.lists (e j)) from eq]
    exact (m.matches _ _).mpr rfl
  intro i j _ hit
  exact e.injective ((m.matches _ _).mp hit)

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem lower (h : Rooted E A) : capacity A ≤ freeWidth (test A (Proper E)) univ := by
  obtain ⟨m,eq⟩ := build sym irr h univ
  rw [supply_all] at eq
  exact eq.symm.trans_le m.lower

theorem binary (zero : (2:K) = 0) :
    (table K (test A (Proper E))).rank = capacity A ↔ Rooted E A := by
  refine ⟨rooted_of_rank sym irr zero,fun h => le_antisymm (rank_cap zero _ _) ?_⟩
  exact (lower sym irr h).trans (MenuForce.compare (fits_table K _))

theorem ordered {L : Type*} [LinearOrder L] (p : Menu A → L) :
    width (test A (Proper E)) (fixed p) univ = capacity A ↔ Rooted E A := by
  constructor
  · intro eq
    apply (binary sym irr (by decide : (2:ZMod 2) = 0)).mp
    exact le_antisymm (rank_cap (by decide) _ _)
      (eq.symm.trans_le (SpokeFit.ordered_bound (fits_table _ _) p))
  intro tree
  exact le_antisymm (price_cap _) ((lower sym irr tree).trans (price_mono _))

theorem free : freeWidth (test A (Proper E)) univ = capacity A ↔ Rooted E A :=
  ordered sym irr (fun _ => (0:ℕ))

theorem rooted_max (h : Rooted E A) :
    distinct (test A (Proper E)) = 3^Fintype.card V * 2^A.card := by
  have full := (binary sym irr (by decide : (2:ZMod 2) = 0)).mpr h
  have live := positive_iff.mpr (extend_of_rank (by decide) full)
  have forest := (rooted_iff.mp h).2
  have exact0 := (DistinctGraph.maximum_iff sym irr 0 0).mp
    (ListBranch.maximum_of_rank sym irr 0 0 (by decide : (2:ZMod 2) = 0)
      (forest.binary sym irr 0 0 (by decide)))
  exact full_iff.mpr ((positive_exact irr sym).mpr ⟨live,exact0⟩)

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
