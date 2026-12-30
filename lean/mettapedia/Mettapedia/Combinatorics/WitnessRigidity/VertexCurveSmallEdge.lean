import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveIsoperimetry

/-!
# A short forbidden set forces a large inner boundary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}


theorem reaches_rim (he : E ⊆ S) (hy : Y ∈ G) (h : ∀ B ∈ G, ¬ E ⊆ B) :
    ∃ B ∈ rim S G, Y \ E = B \ E := by
  let V := G.filter fun B => Y \ E = B \ E
  obtain ⟨B,hb,hm⟩ := exists_max_image V card ⟨Y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨hb,hh⟩ := mem_filter.mp hb
  obtain ⟨i,hi,hn⟩ := not_subset.mp (h B hb)
  refine ⟨B,mem_rim.mpr ⟨hb,i,he hi,.inl fun hu => ?_⟩,hh⟩
  have heq : Y \ E = (insert i B) \ E := by
    rw [hh]
    ext j
    simp only [mem_sdiff,mem_insert]
    grind
  have hc := hm _ (mem_filter.mpr ⟨hu,heq⟩)
  rw [card_insert_of_notMem hn] at hc
  omega

theorem boundary_slices (he : E ⊆ S) (h : ∀ B ∈ G, ¬ E ⊆ B) :
    G.card ≤ (rim S G).card * 2^E.card := by
  choose! f hf heq using fun Y hy => reaches_rim he (Y := Y) hy h
  rw [← card_powerset,← card_product]
  refine card_le_card_of_injOn (fun Y => (f Y,Y ∩ E))
    (fun Y hy => mem_product.mpr ⟨hf _ hy,mem_powerset.mpr inter_subset_right⟩) ?_
  intro X hx Y hy hu
  have hh : X \ E = Y \ E := (heq X hx).trans
    ((congrArg (· \ E) (congrArg Prod.fst hu)).trans (heq Y hy).symm)
  have hc : X ∩ E = Y ∩ E := congrArg Prod.snd hu
  ext j
  have := Finset.ext_iff.mp hh j
  have := Finset.ext_iff.mp hc j
  simp only [mem_sdiff,mem_inter] at *
  tauto

theorem short_edge (hf : F ⊆ S.powerset) (hu : Uses F S)
    (he : E ∈ stopped S F) (hk : E.card ≤ k) :
    (peelable S F).card ≤ 2^(k+1) * slackAt F S := by
  have ha := boundary_slices (G := peelable S F) (mem_stopped.mp he).2.1
    (fun _ hb => (mem_inside.mp hb).2 E he)
  have hh := rim_weighted hf (k := 2) fun _ hx => hu.no_singleton hx
  rw [show 2-1 = (1:ℕ) by decide,one_mul] at hh
  refine ha.trans ((Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
