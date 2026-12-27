import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeLeaves
import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeArithmetic
import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsComponents

/-!
# The same comparison applies to arbitrary ordered charges and every field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable [Fintype V] {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
open MenuForce Priced

def Between (π : X → V) (E : V → V → Prop) (sym : Std.Symm E)
    (irr : ∀ i, ¬E i i) (C : ℕ) :=
  freeWidth (leafCut π E sym irr).relation univ ≤ C ∧ C ≤ hits (Proper E)

theorem rank_between (π : X → V) (K : Type*) [Field K] :
    Between π E sym irr ((leafCut π E sym irr).cost K) := by
  refine ⟨compare (fits_table K _),rank_columns _ _ ?_⟩
  intro x y nz
  exact ((fits_table K (leafCut π E sym irr).relation x y).mp nz).2.1

theorem ordered_between {L : Type*} [LinearOrder L] (p : (X → Colour) → L) :
    Between π E sym irr (width (leafCut π E sym irr).relation (fixed p) univ) :=
  ⟨price_mono _,(SpokeFit.ordered_bound (fits_table ℚ _) p).trans (rank_between sym irr π ℚ).2⟩

theorem tied_between (π : X → V) :
    Between π E sym irr (freeWidth (leafCut π E sym irr).relation univ) :=
  ⟨le_rfl,le_trans (rank_between sym irr π ℚ).1 (rank_between sym irr π ℚ).2⟩

variable (h : Marking π A)
include h

theorem many (full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card) :
    81^A.card * 13^(Fintype.card V - A.card) ≤
      (freeWidth (leafCut π E sym irr).relation univ)^4 := by
  obtain ⟨safe,sparse,bip⟩ := (maximum sym irr h).mp full
  obtain ⟨m,le⟩ := plenty sym irr safe sparse bip univ
  rw [univ_inter,card_sdiff_of_subset (subset_univ _),card_univ] at le
  rw [(reduction sym irr h).free]
  exact le.trans (Nat.pow_le_pow_left m.lower 4)

theorem tight {C : ℕ} (full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card)
    (between : Between π E sym irr C) :
    (leafCut π E sym irr).count^3 ≤ 2^(Fintype.card X+Fintype.card V) * C^3 ∧
    ((leafCut π E sym irr).count^3 = 2^(Fintype.card X+Fintype.card V) * C^3 → Stars π E) := by
  have sub := card_le_univ A
  have lb := leaf_lower h
  have size : 3*A.card + 2*(Fintype.card V - A.card) ≤ Fintype.card X + Fintype.card V := by omega
  have vol := (many sym irr h full).trans (Nat.pow_le_pow_left between.1 4)
  have both := upper size vol
  rw [Nat.add_sub_of_le sub] at both
  refine ⟨by rw [full]; exact both.1,?_⟩
  intro eq
  rw [full] at eq
  obtain ⟨none,tot⟩ := both.2 eq
  have all := eq_univ_of_card A (by omega)
  have safe := ((maximum sym irr h).mp full).1
  subst A
  refine ⟨?_,(double h).mp (by simp only [card_univ] at tot; omega)⟩
  intro i j e
  have eq := (safe.separated sym i (mem_univ i) j (.single e)).1 (mem_univ j)
  exact irr i (eq ▸ e)

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
