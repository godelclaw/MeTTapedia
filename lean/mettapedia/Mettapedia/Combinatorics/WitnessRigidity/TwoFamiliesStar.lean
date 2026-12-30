import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesBinary

/-!
# Optimal binary arrays from a star of middle-sized sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Circle

variable [Fintype J] {Z : I → Finset J}


variable [Fintype I]

theorem star_columns (y : J) (hk : 0 < k)
    (hc : Fintype.card I ≤ (Fintype.card J-1).choose (k-1)) :
    ∃ Z : I → Finset J, Function.Injective Z ∧ (∀ i, (Z i).card = k) ∧ ∀ i, y ∈ Z i := by
  let W := (univ.erase y).powersetCard (k-1)
  have he : Fintype.card I ≤ Fintype.card (↥W) := by
    rw [Fintype.card_coe]
    simpa [W,card_erase_of_mem] using hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  have ha (i : I) := mem_powersetCard.mp (f i).property
  have hy (i : I) : y ∉ (f i).val := fun h => notMem_erase _ _ ((ha i).1 h)
  refine ⟨fun i => insert y (f i).val,?_,?_,fun _ => mem_insert_self ..⟩
  · intro i j hh
    apply f.injective
    apply Subtype.ext
    have := congrArg (fun S : Finset J => S.erase y) hh
    simpa [erase_insert (hy _)] using this
  intro i
  rw [card_insert_of_notMem (hy _),(ha i).2]
  omega

theorem star_patterns {y : J} (hz : Function.Injective Z) (hw : ∀ i, (Z i).card = k)
    (hy : ∀ i, y ∈ Z i) (hk : 2*k ≤ Fintype.card J) : Patterns (binaryRows Z) := by
  refine ⟨fun i j _ => ⟨_,mem_image_of_mem _ (mem_univ y),binary_entry.mpr (hy i),
    binary_entry.mpr (hy j)⟩,fun _ _ hn => binary_diff hz hw hn,?_⟩
  intro i j _
  have hh : (Z i ∪ Z j).card < (univ : Finset J).card := by
    have ht := card_union_add_card_inter (Z i) (Z j)
    have hp := card_pos.mpr (show (Z i ∩ Z j).Nonempty from ⟨y,mem_inter.mpr ⟨hy i,hy j⟩⟩)
    rw [hw,hw] at ht
    rw [card_univ]
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨_,mem_image_of_mem _ hz,fun h => hz' (mem_union_left _ (binary_entry.mp h)),
    fun h => hz' (mem_union_right _ (binary_entry.mp h))⟩

theorem strength_two (hi : 2 ≤ Fintype.card I) (m : ℕ) :
    (∃ G : Finset (Finset I), ArrayCovers G 2 ∧ G.card ≤ m) ↔
      Fintype.card I ≤ capacityTwo m := by
  constructor
  · rintro ⟨G,hg,hc⟩
    exact hg.two_bound.trans (capacityTwo_mono hc)
  intro hc
  have hm : 4 ≤ m := by
    by_contra! h
    have hh := (hi.trans hc).trans (capacityTwo_mono (show m ≤ 3 by omega))
    exact (by decide : ¬2 ≤ capacityTwo 3) hh
  obtain ⟨Z,hz,hw,hy⟩ := star_columns (I := I) (⟨0,by omega⟩ : Fin m)
    (show 0 < m/2 by omega) (by rwa [Fintype.card_fin])
  exact ⟨_,(star_patterns hz hw hy (by rw [Fintype.card_fin]; omega)).covers hi,
    (binary_le Z).trans (Fintype.card_fin _).le⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
