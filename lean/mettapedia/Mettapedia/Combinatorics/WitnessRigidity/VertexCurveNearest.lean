import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveLoss

/-!
# Computing distance to an anchored cube for a complemented downset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


theorem difference (F G : Finset (Finset I)) :
    distance F G + G.card = F.card + 2 * (G \ F).card := by
  have hh := card_sdiff_add_card_inter G F
  have ha := card_sdiff_add_card_inter F G
  rw [inter_comm] at ha
  unfold distance
  omega

theorem Down.cost (h : Down S G) (hr : R ⊆ S) :
    distance (upper S G) R.powerset + 2^R.card + 2 =
      (upper S G).card + 2 * (G ∩ R.powerset).card := by
  have he : G ∩ R.powerset = insert ∅ (R.powerset \ upper S G) := by
    ext E
    rw [mem_inter,mem_insert,mem_sdiff,upper,mem_insert,mem_sdiff,mem_powerset,mem_powerset]
    by_cases hz : E = ∅
    · simp [hz,h.zero]
    exact ⟨fun ⟨hg,hs⟩ => .inr ⟨hs,by tauto⟩,fun ht =>
      ⟨by have := (ht.resolve_left hz).1.trans hr; tauto,(ht.resolve_left hz).1⟩⟩
  have hn : ∅ ∉ R.powerset \ upper S G := fun ht =>
    (mem_sdiff.mp ht).2 (mem_insert_self _ _)
  have hc := difference (upper S G) R.powerset
  rw [card_powerset] at hc
  rw [he,card_insert_of_notMem hn]
  omega

theorem Down.empty_cost (h : Down S G) :
    distance (upper S G) (∅ : Finset I).powerset + 1 = (upper S G).card := by
  have hh := h.cost (empty_subset S)
  simp [h.zero] at hh
  rw [powerset_empty]
  omega

theorem Down.full_cost (h : Down S G) :
    distance (upper S G) S.powerset + 1 = G.card := by
  have hh := h.cost (Subset.refl _)
  rw [inter_eq_left.mpr h.sub] at hh
  have := upper_size h
  omega

theorem Down.density (h : Down S G) (hr : R ⊆ S) :
    G.card ≤ 2^(S \ R).card * (G ∩ R.powerset).card := by
  rw [← cylinder_size hr inter_subset_right]
  exact card_le_card (fun D hd =>
    mem_cylinder.mpr ⟨mem_powerset.mp (h.sub hd),mem_inter.mpr
      ⟨h.mono hd inter_subset_left,mem_powerset.mpr inter_subset_right⟩⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
