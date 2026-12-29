import Mettapedia.Combinatorics.WitnessRigidity.IsolationSmallSets

/-!
# Parity observations distinguish small sets under exact-one validity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

def parity (T : Finset Y) (F : K → Finset Y) (j : K) : Fin 2 :=
  ⟨(T ∩ F j).card % 2, Nat.mod_lt _ (by decide)⟩

theorem single_diff {U : Finset Y}
    (h : (((S \ T) ∪ (T \ S)) ∩ U).card = 1) :
    (S ∩ U).card % 2 ≠ (T ∩ U).card % 2 := by
  let A := S ∩ U
  let B := T ∩ U
  have he : (S \ T ∪ T \ S) ∩ U = (A \ (A ∩ B)) ∪ (B \ (A ∩ B)) := by
    ext x; simp only [A,B,mem_inter,mem_union,mem_sdiff];tauto
  have hd : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2
      (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩)
  rw [he,card_union_of_disjoint hd,card_sdiff_of_subset inter_subset_left,
    card_sdiff_of_subset inter_subset_right] at h
  have ha := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have hb := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  change A.card % 2 ≠ B.card % 2
  omega

theorem IsolatesSmall.parity (h : IsolatesSmall F a)
    (hs : S.card + T.card ≤ a) (he : parity S F = parity T F) : S = T := by
  by_contra hn
  have hn' : (S \ T ∪ T \ S).Nonempty := by
    by_contra! h
    apply hn
    ext y
    have hu : y ∉ S \ T ∪ T \ S := by rw [h];simp
    simp only [mem_union,mem_sdiff] at hu
    tauto
  have hl := (card_union_le (S \ T) (T \ S)).trans
    ((Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)).trans hs)
  obtain ⟨j,hj⟩ := h _ hn' hl
  exact single_diff hj (congrArg Fin.val (congrFun he j))

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
