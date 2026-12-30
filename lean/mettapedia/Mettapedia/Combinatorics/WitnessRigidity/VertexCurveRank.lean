import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveReference

/-!
# The exact centered eluder dimension at each threshold and reference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}


theorem centered_rank (hk : k+1 < S.card) (hz : Z ⊆ S) :
    Eluder.rank (oracles (shift Z (tailFamily S k))) S =
      Z.card + min (S \ Z).card (S.card-k) := by
  obtain ⟨⟨Y,hy,he⟩,hm⟩ := rank_maximum S (shift Z (tailFamily S k))
  obtain ⟨hs,hc⟩ := (centered_tail hk hz).mp hy
  apply le_antisymm
  · have hh : Y.card ≤ Z.card + (Y \ Z).card := by
      have := card_le_card_sdiff_add_card (s := Y) (t := Z)
      omega
    exact he ▸ hh.trans (Nat.add_le_add_left
      (le_min (card_le_card (sdiff_subset_sdiff hs (Subset.refl _))) hc) _)
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq
    (min_le_left (S \ Z).card (S.card-k))
  have hd : Disjoint T Z := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (ht hi)).2
  refine hm ⟨Z ∪ T,(centered_tail hk hz).mpr
    ⟨union_subset hz (ht.trans sdiff_subset),?_⟩,?_⟩
  · have hh : (Z ∪ T) \ Z = T := by
      ext i
      simp only [mem_sdiff,mem_union]
      have := fun h => (mem_sdiff.mp (ht h : i ∈ S \ Z)).2
      tauto
    rw [hh,he]
    exact min_le_right _ _
  rw [card_union_of_disjoint hd.symm,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
