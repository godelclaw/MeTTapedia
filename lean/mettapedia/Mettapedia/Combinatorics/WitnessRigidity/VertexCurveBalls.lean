import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveGate

/-!
# Interior and boundary between consecutive Hamming balls
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {x y a b : ℝ}


variable {k : ℕ} {t : ℝ}

theorem boundary (hf : F ⊆ S.powerset) (hc : F.card < 2^S.card)
    (hy : On S.card F.card y) :
    (F.card : ℝ) - y ≤ (rim S F).card := by
  have he : ((interior S F).card : ℝ) + (rim S F).card = F.card :=
    by exact_mod_cast interior_split F S
  linarith only [he,valid S F hf hc y hy]

theorem interpolate_bound (hf : F ⊆ S.powerset) (hc : F.card < 2^S.card)
    (hk : k ≤ S.card) (ht : 0 ≤ t) (hu : t ≤ 1) (hm : (F.card : ℝ) = mass S.card k t) :
    mass S.card k t - core S.card k t ≤ (rim S F).card := by
  have hh : On S.card F.card (core S.card k t) := ⟨k,hk,t,ht,hu,hm,rfl⟩
  exact hm ▸ boundary hf hc hh

theorem interior_ball (hk : k < S.card) :
    interior S (initial S (k+1)) = initial S k := by
  ext E
  rw [mem_interior,mem_initial,mem_initial]
  constructor
  · rintro ⟨⟨he,hc⟩,h⟩
    have hu : ¬ S ⊆ E := fun hs => by have := card_le_card hs; omega
    obtain ⟨i,hi,hn⟩ := not_subset.mp hu
    have hh := (mem_initial.mp (h i hi).1).2
    rw [card_insert_of_notMem hn] at hh
    exact ⟨he,by omega⟩
  rintro ⟨he,hc⟩
  refine ⟨⟨he,by omega⟩,fun i hi => ⟨mem_initial.mpr ⟨insert_subset hi he,?_⟩,
    mem_initial.mpr ⟨(erase_subset _ _).trans he,?_⟩⟩⟩
  · exact lt_of_le_of_lt (card_insert_le _ _) (Nat.succ_lt_succ hc)
  exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (by omega)

theorem boundary_ball (hk : k < S.card) :
    (rim S (initial S (k+1))).card = S.card.choose k := by
  have he := interior_split (initial S (k+1)) S
  rw [interior_ball hk,initial_size,initial_size,binomialSum,binomialSum,sum_range_succ] at he
  exact Nat.add_left_cancel he

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
